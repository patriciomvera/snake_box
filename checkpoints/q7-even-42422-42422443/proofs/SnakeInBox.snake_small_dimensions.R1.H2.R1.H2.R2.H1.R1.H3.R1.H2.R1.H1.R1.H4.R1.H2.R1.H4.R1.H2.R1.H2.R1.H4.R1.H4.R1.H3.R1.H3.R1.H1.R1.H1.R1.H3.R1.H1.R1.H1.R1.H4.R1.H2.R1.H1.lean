import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s32128 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 90117) (lf 90117)) (node (lf 3154468899) (lf 126452763508832) (lf 3154468899) (lf 3154468899)) (node (lf 7047094345) (lf 927840485727911988) (lf 7047094345) (lf 7047094345)) (node (lf 909411) (lf 1022418282294476848) (lf 909411) (lf 909411))) (node (node (lf 1384593) (lf 3441009) (lf 1384593) (lf 1384593)) (node (lf 7583703087) (lf 125356405981236) (lf 7583703087) (lf 7583703087)) (node (lf 13893197967) (lf 954865381624414266) (lf 13893197967) (lf 13893197967)) (node (lf 974931) (lf 6051198665889813790732) (lf 974931) (lf 974931))) (node (node (lf 5570224147) (lf 1089632) (lf 5570224147) (lf 5570224147)) (node (lf 8120639543) (lf 126458199326806) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 1035944470581657684) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 7674593214670058078230) (lf 2056379) (lf 2056379))) (node (node (lf 105014032031887) (lf 102263507337270) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228325425) (lf 1035944473131794516) (lf 4228325425) (lf 4228325425)) (node (lf 827491) (lf 1022425976594284558) (lf 827491) (lf 827491)) (node (lf 3178773) (lf 1153029268558086192) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 12684976293) (lf 126451891093509) (lf 12684976293) (lf 12684976293)) (node (lf 6107521091) (lf 1026919679140855860) (lf 6107521091) (lf 6107521091)) (node (lf 1958059) (lf 120958627897400) (lf 1958059) (lf 1958059))) (node (node (lf 10403045515) (lf 3506553) (lf 10403045515) (lf 10403045515)) (node (lf 12550824099) (lf 983094) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461164236816) (lf 8412643151291691417676) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1859795) (lf 7305586271203111387150) (lf 1859795) (lf 1859795))) (node (node (lf 10182981059645284720644) (lf 16912523388) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638576050203) (lf 16912449632) (lf 34638576050203) (lf 34638576050203)) (node (lf 118211661586583) (lf 1035953265466703962) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345000124) (lf 1153018271965249562) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8338730055520019054755) (lf 963872583764852794) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 1135032461027147876) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 1022425976996937748) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178785) (lf 1153025970560024632) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1220741) (lf 3342681) (lf 1220741) (lf 1220741)) (node (lf 1062952877562298508) (lf 14362591318) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 121510062301387) (lf 116555749425206) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484301) (lf 140750105829436) (lf 16980484301) (lf 16980484301))) (node (node (lf 96217938911371) (lf 3539327) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915996995749) (lf 116561923440716) (lf 103915996995749) (lf 103915996995749)) (node (lf 14295916739) (lf 1144026463994773580) (lf 14295916739) (lf 14295916739)) (node (lf 16980549845) (lf 1153035863346249742) (lf 16980549845) (lf 16980549845))) (node (node (lf 963857191877664902) (lf 138549069389948) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1548349) (lf 1135002774213197870) (lf 1548349) (lf 1548349)) (node (lf 103971162662587912732344344) (lf 1135032458745413732) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783935) (lf 8560118002699601379364) (lf 17114783935) (lf 17114783935))) (node (node (lf 56628540203047) (lf 113258623926350) (lf 56628540203047) (lf 56628540203047)) (node (lf 7822338331541218279556) (lf 95665565122606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266394310) (lf 140752723296278) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457327) (lf 1153040264479834172) (lf 3457327) (lf 3457327)))) (node (node (node (lf 204817) (lf 3424613) (lf 204817) (lf 204817)) (node (lf 97318524477583) (lf 11677679662) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 138546787385398) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 1044959922079203408) (lf 16040911023) (lf 16040911023))) (node (node (lf 663569) (lf 442375) (lf 663569) (lf 663569)) (node (lf 31339772796967) (lf 13825343566) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785941) (lf 1135020364117442638) (lf 121510330785941) (lf 121510330785941)) (node (lf 17114783975) (lf 990893083023835156) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877013) (lf 1144009971790233646) (lf 14563877013) (lf 14563877013)) (node (lf 8523341871) (lf 1135009371282964538) (lf 8523341871) (lf 8523341871)) (node (lf 139103053717709) (lf 1022420478901846028) (lf 139103053717709) (lf 139103053717709)) (node (lf 3178761) (lf 7674701309857208188966) (lf 3178761) (lf 3178761))) (node (node (lf 3825541157) (lf 1144030862511161428) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 9298122879135705120814) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738633) (lf 1022420480512458788) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522875) (lf 1153049061109858372) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 90119) (lf 3375437) (lf 90119) (lf 90119)) (node (lf 3959775243) (lf 138547391594592) (lf 3959775243) (lf 3959775243)) (node (lf 14564270279) (lf 8486457135990288580660) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 1044959919931719728) (lf 811051) (lf 811051))) (node (node (lf 1646761) (lf 3359091) (lf 1646761) (lf 1646761)) (node (lf 11879702697) (lf 138550545711156) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 963872582355566650) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 1153018271025725452) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 15301640199) (lf 14161191059) (lf 14161191059)) (node (lf 8120639529) (lf 139652339056726) (lf 8120639529) (lf 8120639529)) (node (lf 12618104419557713788998) (lf 1135023662652391508) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1711436586065756220) (lf 7674674279463350894614) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10671546511) (lf 116557158711350) (lf 10671546511) (lf 10671546511)) (node (lf 499769) (lf 117658348290134) (lf 499769) (lf 499769)) (node (lf 1876195) (lf 124809334865934) (lf 1876195) (lf 1876195)) (node (lf 3293461) (lf 1153040263674527792) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 11879620749) (lf 138547391594608) (lf 11879620749) (lf 11879620749)) (node (lf 13758980235) (lf 1144016568389681206) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 140752723574840) (lf 1663147) (lf 1663147))) (node (node (lf 13624369291) (lf 3391869) (lf 13624369291) (lf 13624369291)) (node (lf 33538661834773) (lf 113262180548666) (lf 33538661834773) (lf 33538661834773)) (node (lf 941365585509941392) (lf 954875277229064268) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007157) (lf 1153011674090078222) (lf 2007157) (lf 2007157))) (node (node (lf 954846693886673028) (lf 17046741118) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178124558541550600218) (lf 15301804132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076770979996205891734) (lf 139646433362010) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884832141422) (lf 7674692296060883664922) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10773348921001831055364) (lf 1135009369605242938) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 55531042021443) (lf 138549069316208) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074083391570215076) (lf 1044959918052671508) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178789) (lf 1153035866164822072) (lf 3178789) (lf 3178789)))) (node (node (node (lf 122887) (lf 3473755) (lf 122887) (lf 122887)) (node (lf 34637904994347) (lf 15436333158) (lf 34637904994347) (lf 34637904994347)) (node (lf 121509793849485) (lf 1026938369496236086) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211047) (lf 124809335259198) (lf 7584211047) (lf 7584211047))) (node (node (lf 7600842263877932630150) (lf 1294341) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702859493557) (lf 125358016593996) (lf 134702859493557) (lf 134702859493557)) (node (lf 963886882651390098) (lf 8412679181188222074958) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16443416757) (lf 6789077440436839301140) (lf 16443416757) (lf 16443416757))) (node (node (lf 3825410071) (lf 837765197128482862) (lf 3825410071) (lf 3825410071)) (node (lf 8389107765) (lf 112160789856310) (lf 8389107765) (lf 8389107765)) (node (lf 119311441764553) (lf 138546787582064) (lf 119311441764553) (lf 119311441764553)) (node (lf 17249059068) (lf 1153029267752779812) (lf 17249059068) (lf 17249059068))) (node (node (lf 88859811120685952419553286) (lf 113258758275150) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670172896167501956) (lf 9371783754641110941742) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9076870067985174806694) (lf 1022413882771505178) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424565) (lf 7969930293024530235454) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598041) (lf 3408231) (lf 598041) (lf 598041)) (node (lf 96218744414351) (lf 11677859886) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523139599) (lf 138546787516470) (lf 44535523139599) (lf 44535523139599)) (node (lf 1144045712428351662) (lf 140754334384208) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14026940559) (lf 12483354682) (lf 14026940559) (lf 14026940559)) (node (lf 31339772698647) (lf 117661971955796) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771141) (lf 963886876006727764) (lf 134704738771141) (lf 134704738771141)) (node (lf 66527500640313) (lf 7674701299961603538964) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50031738707979) (lf 927840488345157684) (lf 50031738707979) (lf 50031738707979)) (node (lf 69823216672815) (lf 112160789971020) (lf 69823216672815) (lf 69823216672815)) (node (lf 16913244364) (lf 1022435872064864268) (lf 16913244364) (lf 16913244364)) (node (lf 3293449) (lf 7674674293757002055728) (lf 3293449) (lf 3293449))) (node (node (lf 7046897705) (lf 117656670568534) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 8486529190285791756334) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 124809335046180) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440961) (lf 140752253927494) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286731) (lf 3359055) (lf 286731) (lf 286731)) (node (lf 1400971) (lf 125352379449349) (lf 1400971) (lf 1400971)) (node (lf 15638012101) (lf 98962489688116) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 140754334122032) (lf 1958125) (lf 1958125))) (node (node (lf 1812045835) (lf 3506547) (lf 1812045835) (lf 1812045835)) (node (lf 3691421747) (lf 13825065014) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434569) (lf 102262098362426) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007267) (lf 1153024868095590412) (lf 2007267) (lf 2007267))) (node (node (lf 12013756563) (lf 917509) (lf 12013756563) (lf 12013756563)) (node (lf 12416614552) (lf 917594) (lf 12416614552) (lf 12416614552)) (node (lf 119311441748119) (lf 1135024762163953750) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224719037) (lf 7674701301061115166742) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 794649) (lf 126452763508790) (lf 794649) (lf 794649)) (node (lf 1597507) (lf 10604183642) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1022401787740766228) (lf 1876069) (lf 1876069)) (node (lf 3227927) (lf 7010609525898806263864) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 12684927117) (lf 1144052852743716988) (lf 12684927117) (lf 12684927117)) (node (lf 1679437) (lf 1144026463994478646) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 882808887701962812) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887797105876965343236) (lf 3506557) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339638464533) (lf 12483035194) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912656949392) (lf 963882476483821644) (lf 114912656949392) (lf 114912656949392)) (node (lf 8121131061) (lf 7674638246268285353998) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237015) (lf 102265185673274) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 15436021862) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287348809) (lf 126451354222688) (lf 53332287348809) (lf 53332287348809)) (node (lf 14093884496544902529086) (lf 990906277566218266) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12148088997) (lf 1026932874152804428) (lf 12148088997) (lf 12148088997)) (node (lf 97926681079912863791333380) (lf 1144052854421438588) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 1022408384944848918) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309861) (lf 140752253812792) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1171591) (lf 3375457) (lf 1171591) (lf 1171591)) (node (lf 34637904994319) (lf 17046945918) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301325) (lf 1144031961552699446) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735143) (lf 140754334285892) (lf 8523735143) (lf 8523735143))) (node (node (lf 1140973581) (lf 11678031918) (lf 1140973581) (lf 1140973581)) (node (lf 103915996881045) (lf 138552156323916) (lf 103915996881045) (lf 103915996881045)) (node (lf 46734814781461) (lf 1135020364117262414) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 7231862348601457147924) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893717) (lf 954858787440328750) (lf 5972893717) (lf 5972893717)) (node (lf 16980091061) (lf 125354929586230) (lf 16980091061) (lf 16980091061)) (node (lf 119311374647448) (lf 1022398488668962828) (lf 119311374647448) (lf 119311374647448)) (node (lf 2105596) (lf 6789194543922755797030) (lf 2105596) (lf 2105596))) (node (node (lf 1035923583082487942) (lf 116557158809684) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 56630687948871) (lf 9371864819434403758126) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498665) (lf 1022431474957811738) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424567) (lf 1153040264614051902) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253511) (lf 3309929) (lf 1253511) (lf 1253511)) (node (lf 131404458745999) (lf 12080037940) (lf 131404458745999) (lf 131404458745999)) (node (lf 12322920481182758551566) (lf 7600977394952135344186) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312605488510795824) (lf 127558584336488) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 936845489248256140) (lf 13825064967) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93696104730989123407855638) (lf 126458065109076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206549) (lf 1026937269984690260) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872496543862660726840) (lf 1153035863748902932) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 102815008776331) (lf 1035926879402246196) (lf 102815008776331) (lf 102815008776331)) (node (lf 140200551768223) (lf 1144026466142371916) (lf 140200551768223) (lf 140200551768223)) (node (lf 17114521759) (lf 1022398488803180558) (lf 17114521759) (lf 17114521759)) (node (lf 3244301) (lf 1153022671488221232) (lf 3244301) (lf 3244301))) (node (node (lf 15637749927) (lf 1135024762768031830) (lf 15637749927) (lf 15637749927)) (node (lf 4899528773) (lf 1144009971320422446) (lf 4899528773) (lf 4899528773)) (node (lf 1049465172316979368) (lf 1022418281623388198) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3178821) (lf 140752254009424) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758563) (lf 1135032459349426276) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 1026919677798645812) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 1022425979412856888) (lf 1941675) (lf 1941675))) (node (node (lf 9597722763) (lf 3408249) (lf 9597722763) (lf 9597722763)) (node (lf 3959840803) (lf 786486) (lf 3959840803) (lf 3959840803)) (node (lf 62128917192721) (lf 1144016568390189114) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023635) (lf 140752253452300) (lf 2023635) (lf 2023635))) (node (node (lf 46732801155093) (lf 1089656) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 15301640288) (lf 1531963) (lf 1531963)) (node (lf 135804250415303) (lf 7516979290) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664395965) (lf 990906277297782806) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2885984291) (lf 139646903238710) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 138549069316192) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 1022418280415428628) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162395) (lf 7674701319752812838968) (lf 3162395) (lf 3162395)))) (node (node (node (lf 172037) (lf 3211609) (lf 172037) (lf 172037)) (node (lf 846773498378748044) (lf 12483543098) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 12249124497688531386436) (lf 1144027563506122806) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389501005) (lf 972880880249536572) (lf 8389501005) (lf 8389501005))) (node (node (lf 918813498284261508) (lf 3408255) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337364) (lf 12483231802) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107619411) (lf 8486529206778466173004) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 1153024868229808142) (lf 7852564565) (lf 7852564565))) (node (node (lf 10256777044238889312262) (lf 10604290144) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9224227824150620029082) (lf 17046683760) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526426865737) (lf 1035953266674679908) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249067247) (lf 7674593222366639472676) (lf 17249067247) (lf 17249067247))) (node (node (lf 1368103) (lf 1144026464464650316) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 837765192095285294) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288167) (lf 1022431474689376278) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260711) (lf 1153029269363392572) (lf 3260711) (lf 3260711)))) (node (node (node (lf 139271) (lf 3490145) (lf 139271) (lf 139271)) (node (lf 91277957943850287122169870) (lf 112161863598126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629901) (lf 138546787336246) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735087) (lf 1044959921408114758) (lf 8523735087) (lf 8523735087))) (node (node (lf 139277) (lf 12080021511) (lf 139277) (lf 139277)) (node (lf 9002857885867424759956) (lf 13825163342) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308434414017740820) (lf 8486529207877977800782) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523800631) (lf 7674638249566820237332) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893333) (lf 1035923580733145134) (lf 10268893333) (lf 10268893333)) (node (lf 4228341807) (lf 139648580960310) (lf 4228341807) (lf 4228341807)) (node (lf 1558312547387064394) (lf 1022408384273760268) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3416479) (lf 990893084231794726) (lf 3416479) (lf 3416479))) (node (node (lf 3288670247) (lf 116557158940756) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821735768226848774) (lf 9298086850338686091310) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500754985) (lf 1022408385884373028) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391803) (lf 1153030369411907652) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253509) (lf 3457387) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715651726) (lf 116560312827956) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448519) (lf 9371864826031473524794) (lf 14027448519) (lf 14027448519)) (node (lf 958563) (lf 140754334580840) (lf 958563) (lf 958563))) (node (node (lf 3422724115) (lf 14362001415) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813353) (lf 139652204838996) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834406036) (lf 1144030862041153620) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007707) (lf 1153006177068728342) (lf 1007707) (lf 1007707))) (node (node (lf 102264984453258) (lf 98964099989511) (lf 102264984453258) (lf 102264984453258)) (node (lf 139650795946142) (lf 113260301844558) (lf 139650795946142) (lf 139650795946142)) (node (lf 17047404702) (lf 1022408384407977998) (lf 17047404702) (lf 17047404702)) (node (lf 3244303) (lf 7969849220534656024624) (lf 3244303) (lf 3244303))) (node (node (lf 12416589993) (lf 8926462042) (lf 12416589993) (lf 12416589993)) (node (lf 5436416069) (lf 837768493180338228) (lf 5436416069) (lf 5436416069)) (node (lf 893027) (lf 1022431475763118118) (lf 893027) (lf 893027)) (node (lf 3293509) (lf 140753059414120) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 155653) (lf 155653)) (node (lf 3959808043) (lf 8926396512) (lf 3959808043) (lf 3959808043)) (node (lf 7047159881) (lf 927840486801653812) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 846773493613166640) (lf 909387) (lf 909387))) (node (node (lf 1646737) (lf 3457393) (lf 1646737) (lf 1646737)) (node (lf 7583703081) (lf 126455917625396) (lf 7583703081) (lf 7583703081)) (node (lf 13893165199) (lf 954865382027067450) (lf 13893165199) (lf 13893165199)) (node (lf 974899) (lf 1153002877862707212) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 786439) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 14362214486) (lf 66524279136281) (lf 66524279136281)) (node (lf 48934106587159) (lf 116556286525524) (lf 48934106587159) (lf 48934106587159)) (node (lf 2072701) (lf 990883187553255446) (lf 2072701) (lf 2072701))) (node (node (lf 10671579279) (lf 112159112134710) (lf 10671579279) (lf 10671579279)) (node (lf 516153) (lf 116558836662356) (lf 516153) (lf 516153)) (node (lf 843875) (lf 936826794463068174) (lf 843875) (lf 843875)) (node (lf 3195157) (lf 1153030368069730352) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 11476967565) (lf 126452763656294) (lf 11476967565) (lf 11476967565)) (node (lf 6107521035) (lf 954865381221548086) (lf 6107521035) (lf 6107521035)) (node (lf 1859787) (lf 124809335210040) (lf 1859787) (lf 1859787))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 16912449590) (lf 12550824083) (lf 12550824083)) (node (lf 114912858317001) (lf 927853681478058060) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859763) (lf 1153003977508569102) (lf 1859763) (lf 1859763))) (node (node (lf 117110136283283) (lf 16912449543) (lf 117110136283283) (lf 117110136283283)) (node (lf 32439015923739) (lf 17046683744) (lf 32439015923739) (lf 32439015923739)) (node (lf 14430036119) (lf 125351842578522) (lf 14430036119) (lf 14430036119)) (node (lf 9445872513899808129212) (lf 7010591495007622332442) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1351717) (lf 1026922978548154426) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 126454441312358) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229092) (lf 1022431474555158548) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211553) (lf 990899682509619256) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1351813) (lf 3359067) (lf 1351813) (lf 1351813)) (node (lf 1062952877964951692) (lf 1294426) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 114912724082829) (lf 116556286296118) (lf 114912724082829) (lf 114912724082829)) (node (lf 2072813) (lf 140754334220348) (lf 2072813) (lf 2072813))) (node (node (lf 113811198828687) (lf 125353386082309) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915996995733) (lf 117661435084876) (lf 103915996995733) (lf 103915996995733)) (node (lf 14295916691) (lf 1135019264605880396) (lf 14295916691) (lf 14295916691)) (node (lf 16980549813) (lf 1153040261392826382) (lf 16980549813) (lf 16980549813))) (node (node (lf 1253401) (lf 139648580960263) (lf 1253401) (lf 1253401)) (node (lf 4094124085) (lf 98966650142772) (lf 4094124085) (lf 4094124085)) (node (lf 103972048106303450790821912) (lf 1135033558256975974) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114718399) (lf 1153022670682914852) (lf 17114718399) (lf 17114718399))) (node (node (lf 88858040197222780681601030) (lf 1026933971449659397) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 1135002771930923054) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394278) (lf 140754333909014) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260721) (lf 140752253845564) (lf 3260721) (lf 3260721)))) (node (node (node (lf 335889) (lf 3457381) (lf 335889) (lf 335889)) (node (lf 105015240155279) (lf 11677728814) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854107422429315212) (lf 1035953265466703926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718415) (lf 140751447810128) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219409) (lf 1105974) (lf 5436219409) (lf 5436219409)) (node (lf 31339772796951) (lf 13825409102) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510599237829) (lf 1144027563506401358) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783959) (lf 8560117993903508357140) (lf 17114783959) (lf 17114783959))) (node (node (lf 14564139161) (lf 98964972421172) (lf 14564139161) (lf 14564139161)) (node (lf 34638576148527) (lf 927853684028194892) (lf 34638576148527) (lf 34638576148527)) (node (lf 138553297895628) (lf 1022421578413490188) (lf 138553297895628) (lf 138553297895628)) (node (lf 3211529) (lf 990896382766727206) (lf 3211529) (lf 3211529))) (node (node (lf 7046766629) (lf 117656670437462) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 95665565417518) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 936838889090973732) (lf 66527500738601) (lf 66527500738601)) (node (lf 3350935) (lf 8560226107782356140102) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3391821) (lf 155655) (lf 155655)) (node (lf 1433771) (lf 1035953267547095140) (lf 1433771) (lf 1433771)) (node (lf 15638012103) (lf 954862084565925940) (lf 15638012103) (lf 15638012103)) (node (lf 1007659) (lf 140749300326448) (lf 1007659) (lf 1007659))) (node (node (lf 7379454317793767374980) (lf 3391859) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702673) (lf 139650057355316) (lf 11879702673) (lf 11879702673)) (node (lf 53331750412365) (lf 102261024571450) (lf 53331750412365) (lf 53331750412365)) (node (lf 111830139851395718072385586) (lf 7674674273965792755724) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 15301927012) (lf 10403111059) (lf 10403111059)) (node (lf 94300641405253634983526424) (lf 786522) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12618104419557713788950) (lf 1135024762163773526) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1711436586065690684) (lf 990893083158052886) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12819095703) (lf 117656670355510) (lf 12819095703) (lf 12819095703)) (node (lf 499761) (lf 117658348355670) (lf 499761) (lf 499761)) (node (lf 1892579) (lf 1044959917650018318) (lf 1892579) (lf 1892579)) (node (lf 3326229) (lf 1044956071641022512) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3539285) (lf 1335435) (lf 1335435)) (node (lf 12685025421) (lf 139646903238768) (lf 12685025421) (lf 12685025421)) (node (lf 13893198019) (lf 954875276826345526) (lf 13893198019) (lf 13893198019)) (node (lf 9224444023323630321834) (lf 140749837393976) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 116560715481146) (lf 29140480991253) (lf 29140480991253)) (node (lf 941365585509941392) (lf 954875278705459276) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389599349) (lf 7305658328797149446158) (lf 8389599349) (lf 8389599349))) (node (node (lf 7822230218758660702340) (lf 17046683655) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94905178124557991190806554) (lf 138553766936676) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777753) (lf 138546787582042) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 1153024869035114522) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88255274414891845003001860) (lf 1144016568860000314) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042054213) (lf 139648580960368) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 140752723279892) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 990910677626060856) (lf 3195173) (lf 3195173)))) (node (node (node (lf 188423) (lf 3490139) (lf 188423) (lf 188423)) (node (lf 26941189349391) (lf 1294448) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510062301381) (lf 117655261069366) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523751535) (lf 1044959920871243838) (lf 8523751535) (lf 8523751535))) (node (node (lf 7600842271574581174406) (lf 1294469) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 101716973625493) (lf 126457528238156) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 963883577471844430) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1153003977911222292) (lf 2023543) (lf 2023543))) (node (node (lf 5972893719) (lf 918829990421299246) (lf 5972893719) (lf 5972893719)) (node (lf 12685107381) (lf 116558836432950) (lf 12685107381) (lf 12685107381)) (node (lf 119311441764505) (lf 1144052852273938544) (lf 119311441764505) (lf 119311441764505)) (node (lf 17249059068) (lf 1153035864822644772) (lf 17249059068) (lf 17249059068))) (node (node (lf 783718705347707014) (lf 113258624122958) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1630279) (lf 7600977388355065577518) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1022418280818081818) (lf 1908841) (lf 1908841)) (node (lf 3522869) (lf 990906279982137406) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598057) (lf 3424615) (lf 598057) (lf 598057)) (node (lf 105015105904783) (lf 11677925422) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523106831) (lf 139646433361974) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 120960775381080) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 13690830853) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 14227816532) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 9298122900026426048596) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872496543863466164312) (lf 1153029266679037972) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1270046982567772170) (lf 954862085975212084) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105015911243935) (lf 112160790020172) (lf 105015911243935) (lf 105015911243935)) (node (lf 138553297895628) (lf 124809334849548) (lf 138553297895628) (lf 138553297895628)) (node (lf 3326217) (lf 7969822198936891752496) (lf 3326217) (lf 3326217))) (node (node (lf 11342766245) (lf 117655797940229) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 1135002771931398190) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108541542600) (lf 1044959919126413348) (lf 128108541542600) (lf 128108541542600)) (node (lf 3473729) (lf 1153049061244076102) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548875) (lf 3408207) (lf 548875) (lf 548875)) (node (lf 11745452195) (lf 125353252028516) (lf 11745452195) (lf 11745452195)) (node (lf 14564335817) (lf 1035926877187555380) (lf 14564335817) (lf 14564335817)) (node (lf 1941731) (lf 846777891659677752) (lf 1941731) (lf 1941731))) (node (node (lf 1812062219) (lf 3539315) (lf 1812062219) (lf 1812062219)) (node (lf 3959857203) (lf 14227767350) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192783) (lf 1135009369001033786) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007251) (lf 1153029266142167052) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 1089648) (lf 14161240211) (lf 14161240211)) (node (lf 101716906541208) (lf 983130) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384967) (lf 1144031961552912470) (lf 14564384967) (lf 14564384967)) (node (lf 141304224653533) (lf 990896381692985366) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 794641) (lf 8926396470) (lf 794641) (lf 794641)) (node (lf 4765294659) (lf 138549069316186) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1022407285298987028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277079) (lf 7674692312553558081592) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3473751) (lf 1597603) (lf 1597603)) (node (lf 15906349221) (lf 11678236718) (lf 15906349221) (lf 15906349221)) (node (lf 44535388921925) (lf 954876376337989686) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194637) (lf 891816086956720188) (lf 7584194637) (lf 7584194637))) (node (node (lf 1207006482650996740) (lf 3539325) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 33538661720085) (lf 125356808634426) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 1026932871938179148) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 1153018271159943182) (lf 8389566565) (lf 8389566565))) (node (node (lf 10256632912558071889926) (lf 113260301951054) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103916399583387) (lf 138553901154406) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769431) (lf 1135033558256894048) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304358953199) (lf 8560226083593100328986) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15369314469) (lf 112159112429644) (lf 15369314469) (lf 15369314469)) (node (lf 97926681115941660810297348) (lf 7822230230848925761582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798886) (lf 1022418280549646358) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162407) (lf 1153049060304551992) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1237127) (lf 3408225) (lf 1237127) (lf 1237127)) (node (lf 34637770743823) (lf 98967723868206) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306155323533) (lf 6443188278) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927759) (lf 1022431477910601798) (lf 7449927759) (lf 7449927759))) (node (node (lf 139279) (lf 11678048302) (lf 139279) (lf 139279)) (node (lf 134702322458773) (lf 139651667968076) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 1026933971449806926) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 990882087907393556) (lf 8121147447) (lf 8121147447))) (node (node (lf 466969) (lf 954858784151683079) (lf 466969) (lf 466969)) (node (lf 138551150198964) (lf 10604118070) (lf 138551150198964) (lf 138551150198964)) (node (lf 977398781112287384) (lf 1022399588180606988) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3162371) (lf 8560081975002093977638) (lf 3162371) (lf 3162371))) (node (node (lf 1035923583015338118) (lf 1026937272199315540) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98530627489893313900199942) (lf 927837187193028654) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 1022435873004388378) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473719) (lf 140752253861950) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384583) (lf 3342697) (lf 1384583) (lf 1384583)) (node (lf 7010555477762724118670) (lf 102266661453876) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920480632667160590) (lf 918836584605384762) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13577312605488242360368) (lf 17181671523) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1204243) (lf 13825531982) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 14227996756) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704470204565) (lf 1035944469373648980) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872496542763149099064) (lf 140752253517844) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 86871821664394) (lf 98963563118597) (lf 86871821664394) (lf 86871821664394)) (node (lf 105015844126878) (lf 954876381304094798) (lf 105015844126878) (lf 105015844126878)) (node (lf 17114456223) (lf 1022399588314824718) (lf 17114456223) (lf 17114456223)) (node (lf 3260685) (lf 7674692308155511570480) (lf 3260685) (lf 3260685))) (node (node (lf 11879653541) (lf 8926265434) (lf 11879653541) (lf 11879653541)) (node (lf 5436416071) (lf 9372080992216517935150) (lf 5436416071) (lf 5436416071)) (node (lf 128108541313192) (lf 846767996055027750) (lf 128108541313192) (lf 128108541313192)) (node (lf 3195205) (lf 1153049061915164752) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 1144039658604183652) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 98963563479092) (lf 5302231115) (lf 5302231115)) (node (lf 1958115) (lf 1022431476971077688) (lf 1958115) (lf 1958115))) (node (node (lf 10403029131) (lf 3424633) (lf 10403029131) (lf 10403029131)) (node (lf 12550840499) (lf 15301640246) (lf 12550840499) (lf 12550840499)) (node (lf 101553310987325458780586000) (lf 9372080998813587701818) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 1153049057351761932) (lf 2023603) (lf 2023603))) (node (node (lf 10182836929063844724740) (lf 983047) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638710399003) (lf 15435874400) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311441649815) (lf 8053850202) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104127525053) (lf 1153035863883120662) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11208532131) (lf 139646432886791) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 139648580960352) (lf 13624713411) (lf 13624713411)) (node (lf 134705812644005) (lf 846758100450377748) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195163) (lf 7969849224932702535736) (lf 3195163) (lf 3195163)))) (node (node (node (lf 303109) (lf 3227993) (lf 303109) (lf 303109)) (node (lf 1062952877965000868) (lf 13691502668) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 12249124497688531386380) (lf 963886874261880886) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484325) (lf 120958896332860) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 103916265447603) (lf 138550948364346) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107586627) (lf 1035940071998275660) (lf 6107586627) (lf 6107586627)) (node (lf 7852564533) (lf 1153025967741452302) (lf 7852564533) (lf 7852564533))) (node (node (lf 711652314142883974) (lf 125354929856612) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9224227824150619963546) (lf 16912449656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526426865689) (lf 9298194966416557129828) (lf 66526426865689) (lf 66526426865689)) (node (lf 141304358887615) (lf 7674638258362913259556) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 30239724216359) (lf 954876379626373198) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377182403) (lf 954858784151748654) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608413863) (lf 1022435872735952918) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309863) (lf 1153030368875036732) (lf 3309863) (lf 3309863)))) (node (node (node (lf 204807) (lf 3514795) (lf 204807) (lf 204807)) (node (lf 105015240155307) (lf 113261375242286) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707854109071898132676) (lf 139646433181750) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449731119) (lf 1022435876628267088) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473613) (lf 12080701492) (lf 3288473613) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 13825212494) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510599237843) (lf 1026933972792016974) (lf 121510599237843) (lf 121510599237843)) (node (lf 7986798679) (lf 1153018271562596372) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393367) (lf 95666438012974) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 918836589168787514) (lf 8523341883) (lf 8523341883)) (node (lf 1558312547387064346) (lf 1022413881831981068) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3514795) (lf 8560118003799113007142) (lf 3514795) (lf 3514795))) (node (node (lf 3825541159) (lf 116557159006292) (lf 3825541159) (lf 3825541159)) (node (lf 127008023060679) (lf 954858786567913518) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 1022413883442593828) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440955) (lf 8560226106682844512324) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384581) (lf 3285391) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715618958) (lf 117659824472116) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858267791) (lf 927843784262795322) (lf 114912858267791) (lf 114912858267791)) (node (lf 958547) (lf 6493893502061884063756) (lf 958547) (lf 958547))) (node (node (lf 5570207763) (lf 14362402902) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136309) (lf 14362034262) (lf 66524279136309) (lf 66524279136309)) (node (lf 9002984002601856041108) (lf 8486529211176512684116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007675) (lf 1153011674626949142) (lf 1007675) (lf 1007675))) (node (node (lf 87421577519247) (lf 1135006070465789957) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228358201) (lf 1135020366399242318) (lf 4228358201) (lf 4228358201)) (node (lf 17047339166) (lf 1022413881966198798) (lf 17047339166) (lf 17047339166)) (node (lf 3260687) (lf 990896383437815856) (lf 3260687) (lf 3260687))) (node (node (lf 15637815465) (lf 138547391594586) (lf 15637815465) (lf 15637815465)) (node (lf 5973286981) (lf 837768494790950964) (lf 5973286981) (lf 5973286981)) (node (lf 1007725) (lf 1022435873809694758) (lf 1007725) (lf 1007725)) (lf 3342661))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 286725) (lf 286725)) (node (lf 3154468875) (lf 8926462048) (lf 3154468875) (lf 3154468875)) (node (lf 13490512069) (lf 927840487338524724) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 1022431476434206768) (lf 909355) (lf 909355))) (node (node (lf 1384601) (lf 3482023) (lf 1384601) (lf 1384601)) (node (lf 7583703057) (lf 12080513076) (lf 7583703057) (lf 7583703057)) (node (lf 131405532684431) (lf 9298113878533520130106) (lf 131405532684431) (lf 131405532684431)) (node (lf 811091) (lf 1153003977374351372) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 1106016) (lf 10403094675) (lf 10403094675)) (node (lf 3825639465) (lf 14362280022) (lf 3825639465) (lf 3825639465)) (node (lf 65426915254343) (lf 1135023662652325972) (lf 65426915254343) (lf 65426915254343)) (node (lf 1711436586065756268) (lf 1153012774138593302) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12819095707) (lf 113258623778870) (lf 12819095707) (lf 12819095707)) (node (lf 516145) (lf 116558836727892) (lf 516145) (lf 516145)) (node (lf 811075) (lf 1022431474152505358) (lf 811075) (lf 811075)) (node (lf 3227925) (lf 8560226095687728234544) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 12684976269) (lf 126451891093511) (lf 12684976269) (lf 12684976269)) (node (lf 13893214411) (lf 102261024309302) (lf 13893214411) (lf 13893214411)) (node (lf 1859755) (lf 1044959920468590648) (lf 1859755) (lf 1859755))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 837768498751226002) (lf 17046683702) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912858316945) (lf 9371873843126332932172) (lf 114912858316945) (lf 114912858316945)) (node (lf 1728691) (lf 1153006176531857422) (lf 1728691) (lf 1728691))) (node (node (lf 117110136316053) (lf 16912539772) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178124558541550665770) (lf 126459138850916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16577650839) (lf 8053981274) (lf 16577650839) (lf 16577650839)) (node (lf 9335178535360133824700) (lf 8560117997202043240474) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 55528894308389) (lf 102263507779642) (lf 55528894308389) (lf 55528894308389)) (node (lf 8338874188302428700867) (lf 126454441377894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8707908163813707907236) (lf 1022435872601735188) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244321) (lf 1153029269094957112) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1613957) (lf 3391835) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 1294432) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 1135023662652096566) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941709) (lf 1022431477373730878) (lf 1941709) (lf 1941709))) (node (node (lf 6420178585566483398790) (lf 126452897726469) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103916265447589) (lf 13690945612) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134467) (lf 7896161339924160348238) (lf 14430134467) (lf 14430134467)) (node (lf 16443547861) (lf 140752253468686) (lf 16443547861) (lf 16443547861))) (node (node (lf 1677910037) (lf 810743599364210734) (lf 1677910037) (lf 1677910037)) (node (lf 8389107771) (lf 98966650486836) (lf 8389107771) (lf 8389107771)) (node (lf 103972048137830297584074776) (lf 1144040757645934694) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9445881521099734106302) (lf 1153024869706203172) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88859811084653856798556166) (lf 1026933973664432206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 1144009971319881774) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8781695141208057757862) (lf 1022407285701640218) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309873) (lf 1153049060572987452) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598033) (lf 3506533) (lf 598033) (lf 598033)) (node (lf 131404458762415) (lf 125356003328046) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898083468) (lf 125351842578486) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718383) (lf 140752723771472) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956877) (lf 12482723845) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930791) (lf 138552290541646) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007239381) (lf 1135020364117508174) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577781975) (lf 1153022669609173012) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 837768495663366196) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 954875281792467020) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832795852) (lf 1022425976460066828) (lf 14832795852) (lf 14832795852)) (node (lf 3227913) (lf 1153025969352065062) (lf 3227913) (lf 3227913))) (node (node (lf 3825606697) (lf 1026938371710943318) (lf 3825606697) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 95665028595758) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642313) (lf 1022431475628900388) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375425) (lf 1153035867104346182) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548871) (lf 3457357) (lf 548871) (lf 548871)) (node (lf 1400995) (lf 1035953267681312868) (lf 1400995) (lf 1400995)) (node (lf 14027399365) (lf 963869282344288308) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 140752723509296) (lf 614443) (lf 614443))) (node (node (lf 1138699) (lf 3424627) (lf 1138699) (lf 1138699)) (node (lf 97318457376912) (lf 12482723894) (lf 97318457376912) (lf 97318457376912)) (node (lf 62127843434573) (lf 102262098313274) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023669) (lf 8560117989505461846028) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 15435874309) (lf 12013723795) (lf 12013723795)) (node (lf 101716906541208) (lf 15301640282) (lf 101716906541208) (lf 101716906541208)) (node (lf 103367511405016791359471638) (lf 8486529212276024311894) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14020088513050675347516) (lf 1153022669743390742) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12819095695) (lf 8926265398) (lf 12819095695) (lf 12819095695)) (node (lf 466993) (lf 1135024764445753430) (lf 466993) (lf 466993)) (node (lf 1859779) (lf 140752723230734) (lf 1859779) (lf 1859779)) (node (lf 3162391) (lf 140752253747248) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 15906349233) (lf 138547391594616) (lf 15906349233) (lf 15906349233)) (node (lf 13893197963) (lf 112156226453558) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 140754334187576) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 117660227125306) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912791199888) (lf 9298113888429124780108) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121131109) (lf 7674593210272011567118) (lf 8121131109) (lf 8121131109))) (node (node (lf 954862087049461892) (lf 17046757502) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105016045559987) (lf 139653278580836) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332287348821) (lf 1035953265466703968) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884832141374) (lf 7674701303260138422298) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12148056227) (lf 927853682350473292) (lf 12148056227) (lf 12148056227)) (node (lf 55531042086981) (lf 138549069316216) (lf 55531042086981) (lf 55531042086981)) (node (lf 65427989127239) (lf 1022401787874983958) (lf 65427989127239) (lf 65427989127239)) (node (lf 3227941) (lf 1153040264211398712) (lf 3227941) (lf 3227941)))) (node (node (node (lf 319495) (lf 3539291) (lf 319495) (lf 319495)) (node (lf 34637904994343) (lf 1294456) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724033677) (lf 117655797940278) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211023) (lf 140754334236734) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842271574514024582) (lf 1294343) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134702591025317) (lf 13691125836) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972369477) (lf 963883578008715342) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523817079) (lf 6493947549655459119124) (lf 8523817079) (lf 8523817079))) (node (node (lf 204821) (lf 927837189676056622) (lf 204821) (lf 204821)) (node (lf 139100906021045) (lf 10603937846) (lf 139100906021045) (lf 139100906021045)) (node (lf 119311374647496) (lf 138001326563388) (lf 119311374647496) (lf 119311374647496)) (node (lf 17249059068) (lf 1153040262869221412) (lf 17249059068) (lf 17249059068))) (node (node (lf 8486285992611741450374) (lf 1135020364721520718) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834058006599) (lf 7822338317239982850094) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243941) (lf 846761398985261082) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359031) (lf 1153035866567475262) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605869320014184452) (lf 3457383) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015105872015) (lf 138550143057966) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920481182758551622) (lf 139646433427510) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13577312605488510992464) (lf 1044959922616074328) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940557) (lf 13690830855) (lf 14026940557) (lf 14026940557)) (node (lf 65424633159703) (lf 14227865684) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771093) (lf 116554675732564) (lf 134704738771093) (lf 134704738771093)) (node (lf 13872496543863466164280) (lf 990906277163565076) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1270064574753816586) (lf 1026919680013271092) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 140200551866543) (lf 112160790151244) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114521807) (lf 1044959917515800588) (lf 17114521807) (lf 17114521807)) (node (lf 3178765) (lf 990893084902883376) (lf 3178765) (lf 3178765))) (node (node (lf 11879653543) (lf 117656670634070) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 1144009971320356910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108541542568) (lf 140754334023716) (lf 128108541542568) (lf 128108541542568)) (node (lf 3522881) (lf 990910679236673616) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3440975) (lf 286739) (lf 286739)) (node (lf 12550791339) (lf 125352379449351) (lf 12550791339) (lf 12550791339)) (node (lf 15638077641) (lf 98963563429940) (lf 15638077641) (lf 15638077641)) (node (lf 2056429) (lf 1022420481854636088) (lf 2056429) (lf 2056429))) (node (node (lf 2885902347) (lf 3252619) (lf 2885902347) (lf 2885902347)) (node (lf 3959873587) (lf 14362001462) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192781) (lf 1135009369001164858) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007219) (lf 1153030365653811212) (lf 2007219) (lf 2007219))) (node (node (lf 7748434236364146507923) (lf 917511) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416516248) (lf 16912449626) (lf 12416516248) (lf 12416516248)) (node (lf 16577667287) (lf 1135024762164019286) (lf 16577667287) (lf 16577667287)) (node (lf 141304224653501) (lf 1153029266813255702) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 158336117047312) (lf 8926462006) (lf 158336117047312) (lf 158336117047312)) (node (lf 5033730115) (lf 10604118112) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280644) (lf 1022408384810631188) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293463) (lf 8560136028093227171896) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906152589) (lf 12080889908) (lf 15906152589) (lf 15906152589)) (node (lf 42336231399437) (lf 1026933971449659446) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 936852083230507068) (lf 8389501029) (lf 8389501029))) (node (node (lf 13758472331) (lf 3359103) (lf 13758472331) (lf 13758472331)) (node (lf 64325524299797) (lf 126456320278586) (lf 64325524299797) (lf 64325524299797)) (node (lf 5839167571) (lf 1135019264605683788) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 7674674275065304383502) (lf 8389566549) (lf 8389566549))) (node (node (lf 10256777027746147745798) (lf 116558836432901) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015911276699) (lf 983152) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287332425) (lf 138546787582048) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249067255) (lf 1153035864151556122) (lf 17249067255) (lf 17249067255))) (node (node (lf 15369412773) (lf 112159112495180) (lf 15369412773) (lf 15369412773)) (node (lf 97926681115943860034904068) (lf 810743596478529582) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563297027211302) (lf 846759199962005526) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211559) (lf 7674701321951836094524) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1368199) (lf 3440993) (lf 1368199) (lf 1368199)) (node (lf 34637770711055) (lf 11677384750) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 125351037190198) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 1022435875957178438) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 12080021509) (lf 3288473615) (lf 3288473615)) (node (lf 6936804533563976614036) (lf 116562057658446) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308436063486623812) (lf 113257751511118) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800679) (lf 6789194534027151147028) (lf 8523800679) (lf 8523800679))) (node (node (lf 729113) (lf 95666437881902) (lf 729113) (lf 729113)) (node (lf 1564735) (lf 10604183606) (lf 1564735) (lf 1564735)) (node (lf 119311374549144) (lf 1022401787203895308) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195139) (lf 1153018272770555942) (lf 3195139) (lf 3195139))) (node (node (lf 1384489) (lf 1026937269984591879) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 8486430111093989425198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 124809334964250) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309881) (lf 1153049060707205182) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646727) (lf 3359083) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715651750) (lf 112162266251316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448523) (lf 918836585008037946) (lf 14027448523) (lf 14027448523)) (node (lf 13577312604388730732592) (lf 17181925596) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1543675923) (lf 14228185172) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 14228062292) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406084) (lf 116556286394452) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1024123) (lf 1153049057888632852) (lf 1024123) (lf 1024123))) (node (node (lf 102265185853586) (lf 98964972896308) (lf 102265185853586) (lf 102265185853586)) (node (lf 139650796044462) (lf 113260301647950) (lf 139650796044462) (lf 139650796044462)) (node (lf 17047404750) (lf 1022401787338113038) (lf 17047404750) (lf 17047404750)) (node (lf 3162383) (lf 1153024870511509552) (lf 3162383) (lf 3162383))) (node (node (lf 12416524453) (lf 125353251864666) (lf 12416524453) (lf 12416524453)) (node (lf 5973286983) (lf 963869282075590708) (lf 5973286983) (lf 5973286983)) (node (lf 128108407095464) (lf 1022425978204897318) (lf 128108407095464) (lf 128108407095464)) (node (lf 3227973) (lf 1044956074325377112) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 12685025451) (lf 1144039658738401380) (lf 12685025451) (lf 12685025451)) (node (lf 6107537483) (lf 1135006070466150452) (lf 6107537483) (lf 6107537483)) (node (lf 2056431) (lf 972878681226281016) (lf 2056431) (lf 2056431))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 12148170915) (lf 15435874358) (lf 12148170915) (lf 12148170915)) (node (lf 101553901283135817486237712) (lf 7822347340931912024140) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056403) (lf 1153002877996924942) (lf 2056403) (lf 2056403))) (node (node (lf 10182981044251920580612) (lf 1106040) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33539064487963) (lf 917600) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804250415255) (lf 138546787385434) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345131228) (lf 140752253534230) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013838499) (lf 918836587491065914) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1035953269224816740) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 1022420479438716948) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244315) (lf 990896383974686776) (lf 3244315) (lf 3244315)))) (node (node (node (lf 565253) (lf 3277145) (lf 565253) (lf 565253)) (node (lf 1062946280492531852) (lf 13825720398) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 12249124496039062568972) (lf 116554273030198) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676941) (lf 1044938474623098940) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961448974183116652550) (lf 3473791) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740197) (lf 139650460008506) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107586579) (lf 1035940072535146572) (lf 6107586579) (lf 6107586579)) (node (lf 7852433461) (lf 1153029266276384782) (lf 7852433461) (lf 7852433461))) (node (node (lf 7895918115861830975622) (lf 10604290160) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224218816401005428890) (lf 17046683768) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526963769417) (lf 9371981942711529554020) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249067199) (lf 1153018272636338212) (lf 17249067199) (lf 17249067199))) (node (node (lf 30239724199971) (lf 963883578881130574) (lf 30239724199971) (lf 30239724199971)) (node (lf 117111747322053) (lf 95663551856686) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143297191) (lf 124809334931478) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359023) (lf 7969930291925018607676) (lf 3359023) (lf 3359023)))) (node (node (node (lf 335879) (lf 3375461) (lf 335879) (lf 335879)) (node (lf 97318524510351) (lf 116559910174766) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 125351037239350) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 120960238510160) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 442373) (lf 5435957261) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 125358150811726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307530437) (lf 1035941172046774350) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798647) (lf 7010591491709087449108) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877015) (lf 95666438078510) (lf 14563877015) (lf 14563877015)) (node (lf 4228309039) (lf 954865386187817018) (lf 4228309039) (lf 4228309039)) (node (lf 1558312547386998810) (lf 1022418279878557708) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3547567) (lf 1153022670817132582) (lf 3547567) (lf 3547567))) (node (node (lf 7046766631) (lf 116556286296071) (lf 7046766631) (lf 7046766631)) (node (lf 118211393151171) (lf 9298113871936450363438) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454227529) (lf 1022418281489170468) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473723) (lf 1153035866970128452) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646725) (lf 3375473) (lf 1646725) (lf 1646725)) (node (lf 8781505959233624260750) (lf 12080332852) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448463) (lf 927843785336537146) (lf 14027448463) (lf 14027448463)) (node (lf 958515) (lf 7674485122781442850828) (lf 958515) (lf 958515))) (node (node (lf 1812127763) (lf 1089626) (lf 1812127763) (lf 1812127763)) (node (lf 3825655849) (lf 14362083414) (lf 3825655849) (lf 3825655849)) (node (lf 9003002017000365523092) (lf 1026937271326900308) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072827) (lf 6494001593950499291158) (lf 2072827) (lf 2072827))) (node (node (lf 105014032031895) (lf 1135006071070359604) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228358193) (lf 963886879093735508) (lf 4228358193) (lf 4228358193)) (node (lf 6510288977) (lf 1022418280012775438) (lf 6510288977) (lf 6510288977)) (node (lf 3293455) (lf 8560145030894435418160) (lf 3293455) (lf 3293455))) (node (node (lf 15637881001) (lf 125351037239301) (lf 15637881001) (lf 15637881001)) (node (lf 7047028805) (lf 7600977391653600460852) (lf 7047028805) (lf 7047028805)) (node (lf 893003) (lf 124809335062566) (lf 893003) (lf 893003)) (lf 3162439))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 548869) (lf 548869)) (node (lf 3959775267) (lf 8053850119) (lf 3959775267) (lf 3959775267)) (node (lf 14027399367) (lf 7896161325630509187124) (lf 14027399367) (lf 14027399367)) (node (lf 811083) (lf 124809335144496) (lf 811083) (lf 811083))) (node (node (lf 1646745) (lf 3506545) (lf 1646745) (lf 1646745)) (node (lf 11216124826914795094032) (lf 12080578612) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8781587041621250719886) (lf 8412679170193105797178) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811059) (lf 1153006176397639692) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 15301640197) (lf 12013707411) (lf 12013707411)) (node (lf 8120639541) (lf 138552827412566) (lf 8120639541) (lf 8120639541)) (node (lf 48934106488855) (lf 1144030862041284692) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347516) (lf 1153018271696814102) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 105014031999119) (lf 116553870131205) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094107697) (lf 1135023664934125652) (lf 4094107697) (lf 4094107697)) (node (lf 811043) (lf 1022435872199081998) (lf 811043) (lf 811043)) (node (lf 3277077) (lf 1153035865627951152) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 12685025445) (lf 1135033558861054054) (lf 12685025445) (lf 12685025445)) (node (lf 13758980291) (lf 102262634922038) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 140749837197368) (lf 2056395) (lf 2056395))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 112162668904506) (lf 1482805) (lf 1482805)) (node (lf 114912791199944) (lf 7896161338824648720460) (lf 114912791199944) (lf 114912791199944)) (node (lf 9224480056518695862450) (lf 7674584203072756809742) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 810731505810817156) (lf 17046683653) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550665754) (lf 15301738596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804116066455) (lf 138546787516506) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 1153022670011826202) (lf 2089087) (lf 2089087))) (node (node (lf 10773132748219717271556) (lf 102263507845178) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1613893) (lf 1144040759793533030) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 124809334915092) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277089) (lf 7969930289725995352120) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (node (lf 26941189349415) (lf 15302115428) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 117654187327542) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 972881979761164350) (lf 1957999) (lf 1957999))) (node (node (lf 7600770206283894702214) (lf 8926461959) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103916265447573) (lf 13690994764) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 954876378753957966) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 1153049057485979662) (lf 16443547829) (lf 16443547829))) (node (node (lf 204823) (lf 95666437537838) (lf 204823) (lf 204823)) (node (lf 68723570860085) (lf 98966650683444) (lf 68723570860085) (lf 68723570860085)) (node (lf 103972048137830297449857048) (lf 1135033558257041510) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17249059068) (lf 7674701308757696561188) (lf 17249059068) (lf 17249059068))) (node (node (lf 88859811120682653817520134) (lf 113258624057422) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 837765196256067630) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076843046387410583718) (lf 1022408385213284378) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391797) (lf 7674728344649111994430) (lf 3391797) (lf 3391797)))) (node (node (node (lf 335897) (lf 3359079) (lf 335897) (lf 335897)) (node (lf 131403519221903) (lf 126455514972206) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 8053981238) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 140751448006736) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879456911) (lf 12483338298) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930775) (lf 139651802185806) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510599237781) (lf 963886874530332756) (lf 121510599237781) (lf 121510599237781)) (node (lf 66528306077785) (lf 1153024868632461332) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 50031738707987) (lf 918833288956182580) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705583) (lf 963882481047224396) (lf 69823216705583) (lf 69823216705583)) (node (lf 16913244372) (lf 1022431474018287628) (lf 16913244372) (lf 16913244372)) (node (lf 3260681) (lf 1153035864956862502) (lf 3260681) (lf 3260681))) (node (node (lf 7046832169) (lf 1026938369496236039) (lf 7046832169) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 1135002771931267118) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 936838890701586468) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408193) (lf 1153040265150922822) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3490125) (lf 155659) (lf 155659)) (node (lf 1532075) (lf 125353251962980) (lf 1532075) (lf 1532075)) (node (lf 14564270277) (lf 963869282746941492) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 140749300523056) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1006739467) (lf 3473779) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 13690830902) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 1026922976333529146) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056437) (lf 1153022669072302092) (lf 2056437) (lf 2056437))) (node (node (lf 14161207443) (lf 15436144742) (lf 14161207443) (lf 14161207443)) (node (lf 12416614568) (lf 15435874394) (lf 12416614568) (lf 12416614568)) (node (lf 14564384979) (lf 1035945570093285462) (lf 14564384979) (lf 14564384979)) (node (lf 141304224719069) (lf 1153024868766679062) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 855771350710796430) (lf 125353251864630) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441185969646010416) (lf 10604118106) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859747) (lf 140754333843470) (lf 1859747) (lf 1859747)) (node (lf 3211543) (lf 1153049059767681072) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 15906250893) (lf 139646903238776) (lf 15906250893) (lf 15906250893)) (node (lf 927853687049044106) (lf 1135019264605519926) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194661) (lf 855787289937690684) (lf 7584194661) (lf 7584194661))) (node (node (lf 1206973497100812292) (lf 3473789) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 33538930286613) (lf 12482986042) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912791167120) (lf 9371900864724097204300) (lf 114912791167120) (lf 114912791167120)) (node (lf 8121131093) (lf 1153012773601722382) (lf 8121131093) (lf 8121131093))) (node (node (lf 954862087250813060) (lf 10604290102) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105016045559963) (lf 15435956326) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426882133) (lf 125351842578528) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884832075838) (lf 1153030366593335322) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 15369281699) (lf 112159112298572) (lf 15369281699) (lf 15369281699)) (node (lf 97926090784102505085681668) (lf 139648580960376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 1022407285433204758) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260709) (lf 1044956072177893432) (lf 3260709) (lf 3260709)))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 26941189316623) (lf 16912728188) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960662733) (lf 1135024762163740726) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584210991) (lf 140752723673156) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 1294471) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 13691191372) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972369429) (lf 113257751461966) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 1153006176934510612) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825410069) (lf 954858784151683077) (lf 3825410069) (lf 3825410069)) (node (lf 16980091067) (lf 10603986998) (lf 16980091067) (lf 16980091067)) (node (lf 977398781112287384) (lf 1022395190134030348) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2105598) (lf 1153049058962374692) (lf 2105598) (lf 2105598))) (node (node (lf 1035920284480454790) (lf 963886877416013908) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 47834057990211) (lf 918829987938271278) (lf 47834057990211) (lf 47834057990211)) (node (lf 66527500755045) (lf 1022425977399590938) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408183) (lf 990910678028714046) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1187975) (lf 3260777) (lf 1187975) (lf 1187975)) (node (lf 131403384938639) (lf 139649654702126) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364581849158054887438) (lf 1144052852273938486) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488510992432) (lf 140751984681048) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14027202705) (lf 13825064965) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 125358553464916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 1135023662652145748) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872496543863466033208) (lf 8560226080294565445652) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102815008776339) (lf 1026919677798285319) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551866527) (lf 112160790216780) (lf 140200551866527) (lf 140200551866527)) (node (lf 14430101663) (lf 140754333827084) (lf 14430101663) (lf 14430101663)) (node (lf 3195149) (lf 8560118009296671146032) (lf 3195149) (lf 3195149))) (node (node (lf 12416524455) (lf 117655797940231) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 1135002771931463726) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 1022413883576811558) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3547567) (lf 1153040265822011472) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3457359) (lf 548883) (lf 548883)) (node (lf 11745452171) (lf 1135032458745249797) (lf 11745452171) (lf 11745452171)) (node (lf 15638143177) (lf 1144013269855060020) (lf 15638143177) (lf 15638143177)) (node (lf 1941707) (lf 855785090914435128) (lf 1941707) (lf 1941707))) (node (node (lf 5033385995) (lf 3375481) (lf 5033385995) (lf 5033385995)) (node (lf 3691405347) (lf 737334) (lf 3691405347) (lf 3691405347)) (node (lf 62128917192777) (lf 1144016568390123578) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023651) (lf 1153035863212032012) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 1106032) (lf 1220629) (lf 1220629)) (node (lf 101716906541208) (lf 17046683738) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384919) (lf 125351037239386) (lf 14564384919) (lf 14564384919)) (node (lf 141304224522429) (lf 1153030366324899862) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2617548835) (lf 138547391594550) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 10604183648) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280612) (lf 1022413882368851988) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326231) (lf 1153024871048380472) (lf 3326231) (lf 3326231)))) (node (node (node (lf 106501) (lf 3178841) (lf 106501) (lf 106501)) (node (lf 15906349197) (lf 1294390) (lf 15906349197) (lf 15906349197)) (node (lf 44535388872717) (lf 113257751363638) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 1022431477239513148) (lf 7315693645) (lf 7315693645))) (node (node (lf 13758505101) (lf 3383707) (lf 13758505101) (lf 13758505101)) (node (lf 93091568025198314593337380) (lf 12483166266) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107603027) (lf 1144026463994642508) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 1153022669206519822) (lf 8389566517) (lf 8389566517))) (node (node (lf 84023517546404981246148614) (lf 116558836834388) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224227824150620029098) (lf 16912449648) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526963769429) (lf 1144052852273938528) (lf 66526963769429) (lf 66526963769429)) (node (lf 141304358953151) (lf 1153049058291286042) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8412526037914533249156) (lf 1135019265209892940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747289283) (lf 810743596881182766) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777095) (lf 1022425977131155478) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227943) (lf 1153025970828460092) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1630343) (lf 3473761) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122169894) (lf 102266258800686) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 8053801014) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 124809335324742) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957263) (lf 12080685108) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759972) (lf 117661569302606) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308436063486623764) (lf 1144027563506270286) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800663) (lf 7010555462912068419604) (lf 8523800663) (lf 8523800663))) (node (node (lf 5973155865) (lf 1026916381478387758) (lf 5973155865) (lf 5973155865)) (node (lf 4228341815) (lf 138549069316150) (lf 4228341815) (lf 4228341815)) (node (lf 119311240331416) (lf 1022407284762116108) (lf 119311240331416) (lf 119311240331416)) (node (lf 3260675) (lf 7674674288259443916838) (lf 3260675) (lf 3260675))) (node (node (lf 2751782949) (lf 1035944471454072916) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 927837188803641390) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243881) (lf 1044959918455324698) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359035) (lf 8560181070686570725444) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187973) (lf 3391851) (lf 1187973) (lf 1187973)) (node (lf 8781442908838841073806) (lf 113261777895476) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858300559) (lf 9298077849736501100602) (lf 114912858300559) (lf 114912858300559)) (node (lf 974965) (lf 140753059471464) (lf 974965) (lf 974965))) (node (node (lf 1812111379) (lf 14362001413) (lf 1812111379) (lf 1812111379)) (node (lf 3825655861) (lf 138552693194836) (lf 3825655861) (lf 3825655861)) (node (lf 8117540287063797563540) (lf 1135023662652194900) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1040507) (lf 6493947550754970746902) (lf 1040507) (lf 1040507))) (node (node (lf 102265185853578) (lf 98964972961844) (lf 102265185853578) (lf 102265185853578)) (node (lf 139650796044446) (lf 113260301779022) (lf 139650796044446) (lf 139650796044446)) (node (lf 14362984606) (lf 1022407284896333838) (lf 14362984606) (lf 14362984606)) (node (lf 3211535) (lf 7674701315354766327856) (lf 3211535) (lf 3211535))) (node (node (lf 15637749925) (lf 8926396506) (lf 15637749925) (lf 15637749925)) (node (lf 7047028807) (lf 98962489393204) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 936839988602601510) (lf 909421) (lf 909421)) (node (lf 3260741) (lf 140752254074968) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 1335429) (lf 1335429)) (node (lf 11879669901) (lf 126452763590758) (lf 11879669901) (lf 11879669901)) (node (lf 6107553867) (lf 1144013269855109172) (lf 6107553867) (lf 6107553867)) (node (lf 1958091) (lf 1022435875017654328) (lf 1958091) (lf 1958091))) (node (node (lf 13624254603) (lf 3473785) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 917558) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461298454544) (lf 7896134317226884448332) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056371) (lf 6124994650483552600078) (lf 2056371) (lf 2056371))) (node (node (lf 83418980840614172431630340) (lf 16912449541) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064422427) (lf 983136) (lf 33539064422427) (lf 33539064422427)) (node (lf 14430134423) (lf 139646433230938) (lf 14430134423) (lf 14430134423)) (node (lf 9445872513900345131196) (lf 1153049058022850582) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013854883) (lf 954865384510095418) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 125354929750116) (lf 13624729795) (lf 13624729795)) (node (lf 134705543946405) (lf 1130511268542185492) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277083) (lf 8560145035292481929272) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1155205) (lf 3293529) (lf 1155205) (lf 1155205)) (node (lf 1062952877965000844) (lf 14228373588) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 114912724082885) (lf 116554675683382) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941733) (lf 1044959920737026108) (lf 1941733) (lf 1941733))) (node (node (lf 9961593089371192508422) (lf 3506559) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101716973740181) (lf 113263388508236) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 9371981929517390020684) (lf 14430150867) (lf 14430150867)) (node (lf 16980549861) (lf 1153030365788028942) (lf 16980549861) (lf 16980549861))) (node (node (lf 963853893275631750) (lf 10604290168) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227823600260169882) (lf 139654889193596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526963769369) (lf 1135032458745348196) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114783983) (lf 7010591500505180471332) (lf 17114783983) (lf 17114783983))) (node (node (lf 56628003266595) (lf 113258623877198) (lf 56628003266595) (lf 56628003266595)) (node (lf 125908377247941) (lf 95665028251694) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805189808295) (lf 1044959918186889238) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408175) (lf 1153035866433257532) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598023) (lf 3391845) (lf 598023) (lf 598023)) (node (lf 105015240155303) (lf 117659421818926) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 7516979254) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911055) (lf 124809335406672) (lf 16040911055) (lf 16040911055))) (node (node (lf 401425) (lf 1089590) (lf 401425) (lf 401425)) (node (lf 9002857885867424645268) (lf 126457662455886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530389) (lf 113257751642190) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 7674674278363839266836) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393365) (lf 1135002772535476270) (lf 12416393365) (lf 12416393365)) (node (lf 8523341879) (lf 1026922980225876026) (lf 8523341879) (lf 8523341879)) (node (lf 12765696388194831515674) (lf 846753702403866636) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3383707) (lf 1153024869840420902) (lf 3383707) (lf 3383707))) (node (node (lf 3288670245) (lf 1135023663256404052) (lf 3288670245) (lf 3288670245)) (node (lf 127007486173379) (lf 963865985285799982) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227497) (lf 846766896543399972) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506491) (lf 140752253911108) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253521) (lf 3408241) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 12080382004) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 7896161328929044070458) (lf 131405666967695) (lf 131405666967695)) (node (lf 974947) (lf 1152999579327774732) (lf 974947) (lf 974947))) (node (node (lf 3422740499) (lf 1106010) (lf 3422740499) (lf 3422740499)) (node (lf 3825655833) (lf 125358687682646) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834291348) (lf 9298185950421209350228) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2089211) (lf 7305658333195195957270) (lf 2089211) (lf 2089211))) (node (node (lf 10671579287) (lf 1144013270325116980) (lf 10671579287) (lf 10671579287)) (node (lf 516157) (lf 116558836531284) (lf 516157) (lf 516157)) (node (lf 193520556769360) (lf 846754801915494414) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326223) (lf 1153025970023153712) (lf 3326223) (lf 3326223))) (node (node (lf 1400875) (lf 125353251864672) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 918833286473154612) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 1044959919260631078) (lf 892971) (lf 892971)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p32128 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3efc2be8fc0a2a3189431180ab212d3fee7cb838d1ee920660188029085d194632885b28e631bdc32b84710e623fec40c514f81d211dc8a6c0a5018d452e2c78625036e08f28a4c41b091611c27b2cebb049e3d928a3c4bf09f545160b1830ca287008c01281728e1b1bd438650dd8b06195436e9142902f080c1b38816915343744545143838216ca40bc6590dea205a8a0c6b30c6a1c1e37a8706a27f107c801513d8f3205aa89dc20321bd1c2637a8708a023080c8085069843a18aa45ac4b90ab5205e383906911691f5e44288168e1b1c343eb513991661d741c7513785260ada89ac29105ee0bba899c7c10fb940a6814868a8f7b22dc3de513183ae37fa897c25d04c60cfa88ec06d223a02ca896cf430b263e92895d0230fc944a6020804509f614ac2bf4843908622dc428857ea0db41b421c486b90d6227440a4863910a218a05fc049017d449e32885b08ecb22543b2806ca1ff43fc036510580da44140d3512590c222744564e4d87063932891c15b0115097e12f81cca24320dc3c6c8a30f19222e455888b0d1544460ca91110f21447e41c8783914a1e0a88ed10d0ec5446e07a8134a0bf057409d476fa0be1dba88cc2f111761f4644e87d0911b2274446868a8f8f22ac3e3483b912a20ea88bc7a10eeb228c3ba5115832a444e41d9111912a1e92887c6db0a1241e42d8510d914a1dba885c04b0f1e04d2884c3a709a9441e03681a9220b1eac3b151038a8e1d9e0368767107943fe87f8764a20320ec87fc895103943f6028827c8f5b22543d64a1d9436287404550fb81d2022a800d001071d05de0b1808a82eb05dc0148174a1f305240ab850a89ff400c35a85fd0e0913de27b869309fd43de1068034a1eb021c25750f385460a8485150ab8dfe199485547e18fc21fbc42650f18dfe1b8432e8744a1df1bec1b28858a03f407c42150ed840e069a418c89d106121de7ee85931e95183e326848d0c1e21dc23650eb90b62062874c0ef0115439e3f787e0a1cb1f4c436c88510d941d637d836520e922d645a87d70e571bdc39586830649438e81188a6a1c309fc13a50df8df60d5c83a50dd9156214a86dc8a7102322dc40845b58b0616d286cc6d50ca21ca286bc3d10b6143560fc8316a1a7109422d50d18822022a867c4b90ab11e664518798a19b1d9c03650cb83ee17ca43bc8771156204a3eac84f0fa9432625c850aa18f192c394487990f2183a862c6f50dae1cb23acc7591151430e2468670a1171be420e8639211543061df845aa17f22dc421472f8dee1cba85ec6570e5d216636c872c8eb71d6c42c50bb8c9642e636c8728a16f1b0427c45518a5a142a2a6c54d010e154285ac4c1098600d23afc8430ebe21f4338442d8cb21bdc36c83690e5510ae216842b006942ce37b86d50ca21caa858c1fb0be142be2c5865f07c61b942e450ad884a4232855c36d0e8942a60f881eb0b45429e2c5858f039921d63af88750c1d212e3ad884aa14b18e43f6c6f7214a1c14453875f108622d43f650a5883e195c37b86770cf61ca42568558908b22ac42250a38852109c01a50a18e5212b62568844a13f00c40b9509d8d4e0e8e05483a3022600d284dc34f0c8608ea84cc5cd0b65425e2c6858f0069425636b8728901b221440650938cde424645488ab10fd423e7ff887ca11b1914829508b91721d6442288b50ebe229c382867b0ab1422637b872aa10f162435f863b0b45421645390838ebe22d439450818b1218fc829507fa0d222d283ec89d10d541ee101825686230c4430745b587a216d283cc86d110a20ca83bc60f1092221443c5075852a0c92839c5ff0c1a19c41258470a0e3080c14a832a8e531bdc394506f8ab210ec836c843116e2022835c84320d322dc45347c1910a1f02833c1cb0cc2073a3b3c87b0ecd41961cc83e685bf010c0f5819b036d0b5616a869505bd418e02a81ed04be072a830c78320bf22943d141098212041c353505d85360cda82dc50f0a2a1a9a82cc04102be022a82bc5bb0816411a2dec58b0b7a18aa82ac1ed03d608ea829c701041e18aa828c163082e4132827c4250c55410e1059042a08f0154823504d80aa07bc045504b820a049a824c10502be049a823c1cf00660fa2822c40708f212ba821c66104ed410602b840b011540f601f903ca07f162c37f86e10d4d40f608282cb024d40ee322823aa0730c5404385f28f5722943d5503580aa40d281bc1eb00aa066c0e75035839e007c045400980aa07b40e8400180260024000806d07a61d843fec8a30ff91c363af88a70e1940ce37e863b0d7e1c7a818c415011540be815870d205b229c3af87d711120c94304868aa05717e42ff868b064a40a6446889d0fb5409e081812ca04b12d42968508a04722dc3eb5021a03215fa80fc8b710a112b63ac88b8894f129c04184aca03b1c041a786430e3d16862c485a0a0371e4444a87788fdb1bdc32b841f0e521a042ac475d8eba1fb280ccfff10a1405e0da90158b120efc2d4501391721f6645587d8a0230a4c192500f891615fa806c4110be5402e37b8843108a1d7c3ac88a711721c142fb8728a0131c041078336862322ac43b430f8622021418750078a661b44802c6b1060e1bba801c6f9096e1562800c7e51fff22dc45a4ffd8d821c927fdc75b117d17b620d83d108d917ae2f580890bd9) (ReplayFast.packedGroup 6 0x5d2119c2330c55483e0da920d8c7e16a2905c07f0aad482631e83c4a40f1ad48c0906b20dd48162fe8704a407199c315520190c21f6a8ffc4b509a947f614d86a6a3f71c0c3a850ffa1fe12728fcc84b117e1cb28f6c6cd23d947de45c91f58eb21c128f9c6350d661c128f8c20f20b947be10c821b2169479625b91e4873b0e741e051ed8d56402e80585590bfa180c8428704a3d71af444651e58d6a46448058559117247928f4c5f70e51479e7ff855923cb180c39451e3879614228f0c5cb079617028efc84b0ab5477683f8706a3b720a445851d987320f928ebd181091645b445851d58e0e438c19351bb8e0a229c85f8558a33f1aac368919f0a5e400c1e58847237617028e9c65d0dc2102420b85c0a3a3197437085c90b8207c42fa51cf897e13d28e6c13b0a51472e0f881caa393057c18651c7857e049a8e2c8450ab1470e1d791c18fc601b28dfc63b0d7e1c728dec89d0dd6216e42d8896a37721842e586eaa3731d6441751b7842a09f28dac2f505ad46ce4258888a31718ec8c551b1875a452a8d7c0a1018946b63ac8898a357042c0ad813aa353058c2ab45ef83fa17ba8d3c6ad0b9e1bb28d2c1fd0be5468e4308846a34309e413d8213039d467e25c852f200646762848831108d466e0af8126a333085419b40cd814203328cbc589077e13ec8cac109024d449e31b9126a297452c8375193836a0b5a8c8c8450eb213fa8c7c7550eed46363c68756a3171afc2d050c18c7a43028c4c6410e39461e05080c6a30b16548c1c4d510cb20a443251818c721c128bfc63d0d8a0efc2d045ed891617b28bec6ab22f718e48b59179a0d61c12065c0e9019545de3eb8848a2eb190438f51738c82158438e51718a6e15fa8b7c5130aa945b63ad857ea2d712e48b4c41d0ab1459e2458ff0a2cb107c2ac514b89aa2094423512f8d5e14dc3755127875a165288dc5330dd5443e0fd85f2a1db205486bc8310a11433e07380caa0e70e641f450718a5e1baa837c41d200540e60c28172a05700dc88e460f8836183a808c65b20e522de37c906e916b1bd481748ab80a24592452c5892295228e2c1910e89ff1bd427f45fb8bf640aa44ec6db21ad226e0fc90388bdb194c2f646518b06194244ac701225d224e37d90109123012c88d488f8b06449a12fc05504bd221637b88b4910700ec876487b8df2433a437c15b0619219e1b1907090b31bdc42c43298df60ca22cac5810b29046e01c811a8b63160c2d841a9807606a20d5c03b0355069e01d81a6876300f41d843af807a0eba1d9c03d076502be01b80ae816300dc05840b3806e02ca09bc04b026d04d602581348273012c09c4133809604ca08fc039023d02f602480bc838b01340e241c7809a071a0e1c04d0385048601c8120876b00f41da41c9809a072208ec03902390f5602783d487af013c1eb43d3809e0f4a1ecc04f07b11cb637b872c8b67160c2d9480b9156202a411c8ab1045217e455885e8ed322dc3b4485b916e219a416c8b710591f3645b87cc803321ec00c47f790f61fda3dcc87b0f711ebe43d87ae8ee721ec3b9481f90f621ba3e1c87b0f851dee43d877a900721ec40f480190f6200a3fac8950fe91ede44a87b68f2322543c84785912a1e123f7c89510011f2e3f787ca906b216c41a482990b620a2407c85b101d21e6442887890e722144414861913a226a3e4c89d0f91209644e88248ff7227443047e38fc61fea438c7e310e521063f1884090431f8c41048078fc6201a427c84f10e11f1642787c48f77213c3dd47b1909e1ec23aac8a50ea91fce45287f28f3722943cd475391461d4a3d9c8a30f651a2e449868a91132244345476b911e1a2a3b4c8890d1501b63b5806c8ec71da403647618ec601b23abc76100d900663ab80188eab1d5400c443d875a18dc35c843d015a09040d18598a13319242c19098a17b1bdc85e43258df60c92195c6fb06550c9e37d83268e0b1bd4382470b8dea1c2a2aec6f90ab9156637c85588ab71be42ad455f8df2157a2cbc5810b2d16662c08598a29b01448a6505f80a6417a833c05520cd3ff637e8ffca1531624854506580ae419284dc20f21354176380905ca0930104824505783e2415a825c041209540f60af903c839701540e541cd80aa07320e7c055039d074e02a81d287d3015c1f443ed80ae0fb21f3c05707cd0f9602b83e487d7015c1f547458dfe1d120e8c05503a10cfe380833e8e431bf439040b9807e02e20d0c58f03410e962c683a4825b01040964129808204a2093c041024d032602880c8819b014406645c98b161722813c041204d04f6029813c827f014c09f414180a60502065c0510195031602880c4818f0144063412b808204aa09dc053027504be020812e8b4716242d145a78b12169a2e3c58b0b8d17162c585c48b87162c2e145c18b1617020dbc043036d0f0e02283c2878301141e043c7808a0f1a1e2c04507890f2602283c8866f1c0419b43398e020ce219dc70106750cf6380833c8b4b16242d245a98b1216a2392c6fd0e491c8e37e87228e3f1bf438f471d8dfa1c728a7c051229d429e02a90a68ea71d4c00c5165818a028c8b1c0a50c5545862718f8ca2bf3e3c7c486e91ee145765f782811a91456e1f4858d07421a9a8acc6a7022a45428abc625043608648aac6a7098f13142638034a2a7)) (q (ReplayFast.packedGroup 6 0x42a6531935921514d5e4068873087619d40569356a6d316041838a6326b2158452e8a610a6e1be425b86f3113e226444b88631046165c26b82ab26d21da2869ca6326b21c947fe92f50d7e29745298a650a6e0c1c2ed862f0de6227c44c886310e61f642ca8597074e0eb40d18a59271e09fc33786750c9a12248698a5aa71f1c9435f8a651ffa29741d68a59074e18bc97a8a53213608ec97b8a5703fe116c1498343064a12241c28674a71b42243028324899f1f24430888d0572133c377538b8dda4e264308880a26f0c1c89b53878dca1702919d23314c90c8e304832311151dae3b588630b2d4e1637484d4a70721e43b5521da5720a4490e538190c621229b9c2910ed14d66531935926e54dfe8b2937d909622c43855359a6b218ec53286ad14d54d669ac8a6aa6f70f4445153598d521ac4529935906a21c92895d12b071d4d663588a5306a21abc52e856114b2298453484950c6610743588a530cf61aa48b4935910914de621c841d14c14dde325863326eb1254336537394da1aac53553718b9645fa9b7c35f14a942a644f90a914be1b44299936f0ddd42a6371936f26d21bb42e585db0ba6299453385a30cba170c854819b03954dbe1808a54a6db192c9b5c6cd0e514da63698a54a6b3218c4068873087210ec1d380ad245a29942ed86ad0cea4d642cb50178c8a405a8dac8bd1176218c43085970dda068c8da5367a6aa22f29b2c1b50c7e08ea42fc85f10fd4ac695888baa46f18c491b8a6aa6c7176c2cb935d0dd94d8625f8554a6bf176c2ca535d90be226292dc86324b54d6e7ff9088a6b3068c9abc27f04854d56439866ea6a71b6452a53518d6e0d1c383508fa11e1ca29a7c3bf09f94d361a2870aa69718fc91953498d6a1c129a3c2550385043e09f810d821e043435353458132039405c92bf018a4d0e212866726194d06403877ea67f134c07a811e88cb184430f845e88bb119430b845ca67b1164224862aa6770a8410c833ca6730fc41c9811d26160eba99bc5af03894cd631f85a2a66703843d28194a663056c0f78312a65f1e34099532d806e03743ab532b81b200dc02580f526531d843c1811ca64f18643148460a64b1b1c2d45323900e1e5a990c4d307260eba98fc763263b1f141434c2986c20d641ae8c28a20f013401d8197220e07143d987a90eae17740d45313a62617ca98dc0ef09614c6622884b0a62f03b4257531581124c4e0428554a6234bcc258526f810a49ba00ac133002a070a987c6110c3e1182986c64524914c2e3f1878aa20f00ec2ea85cd220d4c260b18314a60f1e34448530581120204257505f8216417a981c4e70aad424e3189092a6030fdc3b252ff81de12bc97ec08905194bee31892f98d6e0d2438352f78c2e18a411d52f58c861b0c39252f38886114c31552f183c200ec025814921994bbe0fe9256826f054407a8507026d137626e84e90d4d4bb6088809b066205e2975c1110d4d4ba607a811ca5cf06740db42d383ee00bc08482d30b3606da28cc5190aa54b960f581ca8b3b16742fa52e389d604a2970c11b25bf003c05752dd8a3604fa96dc5010a9d4b660828128a5af03dc08e52d588f2148c1f252d3813602e2968c7b10f114b3e1748197038d4b3604780bf01624b2e8868776a593046c93f8134a58f139c09452c5895e4b0e03f8554a58303f40b681350f221e7295fc09901ca031a395c6fb257a21e43ee88bd0e554af633f8687202742248098324a57707cc0db5093a1261c1293ec42b24f94ae614882f7056d4ade0a3929f01fa1de43c88134a1a301148684d9f807200f46cf52b58b3a0f221bbc37501860dda959c4d510462262958c8610dd933be25c84b519dd4abe36885330a114ab636490b509f54aae2fb9088a05340a444952a98da61b4462752a78ed2225a952c29511691a0e3418324a54703f409952a182be0b1c18b529f812602fa94ec039007a00ec768529b82be0b7294cc08701120c52678c5cf0a5e33c2948c08125214a5e040807f062d4a560ad8314a52746b4384529180fe0c52839c40520e54a3e43088baa51b065c0d3528b841e4a1c80e412f82c204ba944c20f06754a1e34a833ca50b0a8c19e528384fe09da940c11b24ff1e0c3c7527d8cbe18aa93dc0a102e549e632c9088a4ef078c866527586da0854855869b067d49ce3558708a4e31dcc3c3526f80fe0a32264c3a1099149a68669268a4db1b34396526b82ca0cf2934c83d0a85499e8ab8336a4cb042c09e52638d02180c2ac526185ee0a44178525f8c861c7a92ec6c90d4d496e0d18596a4b3197c37283e30b81495e20b85f4a4ab0a444465253868e224a928c6590e5d493e35a8708a49b1b0c38f524b8bfe1c1a13cc20b04f14926105862aa48f12dc2ad5245836a0b72921c3010ddd490619886a6a3271b1c8c9523f8e0a41fc396523d848211542d4523ba2ae0cf291cc6070ab148de3558704a46b056409d5233836a168a872c6dd0382437487282eea463086c19d522f8b96170a80bc6c5202d48b60da85a8a4571adc384522990c21bba913d08121e60cda912c769114d488e3b287788aa312d42a852218d564602674c4b9096e33a2193c295064d487e0ae8140a43b1f2c345521b884a15da90cc0830785427639d8737213a414a90bc4bf09f14856835855ca4270edc27a5211865e) (ReplayFast.packedGroup 6 0x13260278ebf009a3abc1ed85bb1d8e16fc02d84c91b1e363434a86c526620b7c75b8ea909e63b0c26e84ed1d7a25bc74e49dd85be148631f85a087b70134757804f1d7e363c6c683db039e00bc0cf89dd0a42411c09f49dd809e3afc0268eaf07b6073c01788c71d8640dc754805b09921b149988eb709e63b1c20585f089e71b144ee86e91d7a25e427982b11d39231e0ae92dc87b7013475790371d52013c75f8089010a0f6c761851b07d200c409f43db809a3abc0f78eb703e23b1c042805b0dd225e41588e9d024b040c093405b809e3afc291804d1d5e013c75f805b07b6056c0ae90471d6e3b0c2dd86e91d8d016e26482a70996002c02d83db024a279c74e88390f06047a1edc3db09921b240268eaf009e3afc6c78d8d118d279e26484cb00b6017c0ae8ec325aa151a293c4c90996013c75f805b00be140428d85431d850f6e1ed804f1d7e1024202808709921b2427d84bf098604fa1edc08709921b240278ebf1b1e363408183db1d6e0afc29343db8992013c75f84090112021c04186c907b527763748593142927561cc83c48993013c75f85230991167e3fb883c89930134757804f1d7e415c76389e71d8613240438089080a04fc75e81031d3a134c4ee86e9062a3ada264c9e71d86013c75f804d1d5e415c76384c9027e056c75b86e913ba27bc2968a068993132401881031d3a167c36383c51d7a134c4ee89d50dd2164c75b82cd1d51167e264804d1d5e4cc475b86e913ba25e426982b11d7a3aa42cf83c493cf013c75f815d0812154a4b7c2b10b2625ba264c04d1d5e013c75f8d8f1b1a13240ae851b0812231e09f8031021a16fc1f443db809a3abc0278ebf1b1e36341ed81cf005e067c293c521027d0f6e761804d1d5e013c75f80531b1e36342dd85bf1d8e0434374813f118e0f6c04544c9809a3abc0278ebf1b1e363475d852113ce16fc08684c90d4d148629085270d4d3aee0268eaf276a067c75d92951d6d3aee1c683831d66418c75d53b583da07bc759838d1d6d279e761804d1d5e013c75f90731d7a40dc82b8ea90b4e3b1c2c989d513ce14bc50a5047810e021482353b383de073a9d8c10302b204fa96ac04f1d7e15f4760840725aa148c018813f00fe41129d7c15902b63a741588eb6a2e71b048b953ad83da07ec2e352af89724aba9d5c2a104320cda8e5c5c9239617029d4c5a903ee16825e5c49509262f2a9d3c63d077216a29d2c64504814d7e356935ea74703ac077845ea74312e42af522986be2164180922911754e7e36c9088a107420c44b470f8e1e29a29cec1850af549762c586e524b94e6e3bd879ea7330d34926525d897e49729cbd1dd0e514e3e25c91baa6d30e0c377500b89721b5c805489d8b0622728ddc70520d6459280fc84322c929be80f91708e1f4d64530938f14be12e43878a6d0c6229bc8dd51858eb24bea537ca61230a29bc20c841d083e296452d866326d21a5c84653958da214cc9c9c705272346b43755369a30a29bc530841f14b6198c3878a6d14d64e3c52f86d10c6212e49ac8a630a661c14456883110c24abc37583cb0b96174c2e08a668e1f1c3c530938f14be298c25c935914d61b44299834f2066299431785db0dd62264422916914b21904391871f26d21b0c529470f869e1c3c535538fa30a29bc9bac57114651c3e321870ea20f078c88351bd8c9a160c2e991bca6a7056c0a052f7915e21cc33652b38c7e08fa91bc41b08d948ce2ed86eaa30b4d4c535864b0e5222e43ac923714da22ec43087270e9e0d3c8198a650bb6190c32586cd14c64d6485486eb0a6e2974360922d0e3e29648c29374a45b15847fe51858c5a1c3a87bd0e71182422280ac6c52029434e9ae8596a15321f47ff936c90574d74375470fa6b21d3c869870f1056294c91990f7034606d4532862f0b2e218c85450f79056294c91990d314c61bf49ac922d14ca18bc97b84890926125452d8a59084a158452e8a610a6e12dc87b845f074e461287bc42524664d6446888d3016e02d495983cb21ee299c367864926af1bac42d85b0a1ef198c2c586e107be18ac9bc90f6a567198c95952f7a45a2994317882b14a648cc86986fd11a2234c85488730cda19d430186470c92193413f935714ce296c97b823b048629642c586e1041a084422880b726f200d41ef92b3890e15cc062522d9056294c91990d3245a4e3c85492b310e617dc319867314b209fc22a8242a71f168c91684110b12298c37e88d111a6124c24a8a5b14b2198c21283b908aa18ac121820d0422443c01a86e126f30a7c08482dca56720ac529923321a64e4485452338b96176c919482ba1a6298c9c78a652566172c2e985a10b46299c1d381a30cba20ac52c84950c664de440690a890570e9c53193590ac2111452e8a61210214dc25b8a5709aa0d0c41587cb226d4ace18390d314c64d6485492b30bfa18cc52c856114ba298429b84b70de6471444c52b3a71e299418390d310e64acc0d193930cda193452d857314654e4e1838a6326b2124c24a8a5b14b2198c21285612102297452b853706861bcc89b87c711314ace53193590b520e9c9c8849514b2158452e8a610a6e12dc95986f2a7230e9c439880d0cda19d4301827f0872090c22a8a58a71f434c53193590bb618bc9b48a59092a42a443188730b2e19b40d1860326ad))) (q (q (ReplayFast.packedGroup 6 0x1c92a5ac8c10e5d52ce322845aa413482423054b1915e218c2cc54af8b1a16241e254ad8a0e3eea8dec6db0a5e46f29cbc6ab272d523605a9447842202aa451c3d10b9e228a9ffc0f527fd4ba60a292e88fab1d94a46430b86161f5409952eb87ca511c1f4411382264baaa55c08f2955405631e9014a957034405854a9844618aaa53c39328c5529601e83f92199528e204808aa943024ca1d549f806e03840a3804b0ec2527688693f08edf1dbc058549b8f4606529a5c18926955266203847b07c9447e08e911f0a85525e1ec9495900e01b2a49c44d01715246866948f8f4e06529f7c0ed27dd52363bc80bea917132c2ab548982364cbc3c0548782c6207aa42d3cb048714042a64239847218641215483882e155aa40c15d0a361552956c029004a007401792aca8ff4c8c1eb53c9a03604ca09bc4d3072604dc9e483b2a8fb167c2a0543387ae50cc1d9547b8b76073aa3cc4170aa951de29081b6a8eb115405c547382c651c620b8552a8df056c0ea8314a8db023c057546b873210141e05469889a12a2a33c40f0a9d519604880b0a8c70fcc1e95111828e444409a542183fa022a3eac7d50f294ffe0a2942127fd518604780d1017d517e04c80e50171517608188c6a8b7104c2aa52c7820a4b1a980c04f2601516600e80250115515e0ce82a4a8ab006c011808aa8a7042409442cd859a0af4353545182fe417a970d10d25c1513e1cd83c2a89b003c058544b88aa138c1e05449809e0e4c8e142cf882a12c2095c12b057e0b3c35354478cbe170aa22c2c72335510e0a692d6a8830b1c824409d813a027c315543f8826057428b854ea87b095405e543b88d602fa994c039265146be1c985af07a906060c091aea5c70414971543988ee11fc3155437882612c2a1ac3f107260f4c1d794338fe61ffaa18c34306b2224aa17c37103954bd63558706a0031b641af82f720024222133c35125e9097612e82670c5549960bf9264a85b141c09a542b81ee0ac408d50f580fe43d22cec4110b39444e0ca91130a81166e2cd82dea20b065c0269104a85300ec0a5804b080649da240c4812299509e1f583ed010600b406452c782c24b1aa12c1d7032e06aaa11c1fd03ea168aa10d27f0239507e40090cd000e0f4a051c0a304ba0322830c19520c20472a0ec40509064762818c0ef2061506e13081cd00560322a0cc03d07f64332a0bc093017922ae0c688aaa82b1b0c35f81b6a82708ec12080eb017150462838dbea81f0364059540d8142425a95bc0d3256d502e6e9857d1ba1407e25b901ea8130144037827d051938562be8e1e855b0ab46ee8e1505663662a03c0d31b0950162738d9c99f7174c67d5403855e053c08d5401828a4ffe07a8132a7fb104c98d513190e621226eccdd9226237aa9fdc2b325194fe60aa814d1b494fde3c3811ca7eb039404c80c4a60f4c1c3ab53f3808600fc1204ebfa76e3afa9f8c0d92607024405752bb8b12163c95d4de182c24c0a6cec159020604a2156cde11b3a0ab46c94de1855e0ac46f053ef88a202e294dc30f25360c526ecc1e303ba37629f6c19722094fae9f28760a7d303640708d66a7cf34bc58f52e18f064b829f2c78302414f8e0af8314a7c313bc22a83c69d7f190c3488ebf0e3e1d3c94a8e3f06fe1cf472553df859627ba9eec1f906294f6e730857d1cd94f6604c80c8a0ab41540e753d7a71219ba704d3d708020ffc7364def9bde38240ec8dfe9bdf079c0ee8deea633102498c53d7a52a39829eacda50afa368a9e9c1630812155a9e8d2951ced34060438d00a52b16242c592949a03022418b4cfd99fa173468053cf826a44842a053c1820a04b294ad29527764f02092c15902491dbe3b78194a79b0c1c17b8aa09a630c045fb49ef8b12163c4f74d2f8b12162c6978d2d0bb634c2697c5cf0ba634ba9e5c14702694f263fb8792a78f013c0258db6a78702e40148126a77b1a5c350858b0b1a14a423c83e69d7f3afc9e1858b0b1217ac9de8e76a78b105c2f853c39d7e1c5c9db8e71277b4ef49e0c5890b164efe59785cf164d4ef62c4858b2777174c2ed8b24a773162c2c781cea76f16242c585eaa76b1cf43a753af83ee08f29a5c47d257d42c625c855a92f316242c684e3078917be2c4858b0bde42c44bc53198b16163428983e8a5ab1f6419248d791ae236c04548d391a2234c0454ebf9d7e1c5c96a52dd889610341e152d58b12162c2f592951ced4b160c281748ecf01043b34ebf9d7e4a562c4858b208f2ca459a85cd16613afe2c585890bd639c275ec5730ae2104c9624ebb881a3aa6076844d09613a76712838d1c1138a6711838d1c0d36360769318940f03b425449ef83ea06da4f3c14d03ba4caa4bcce29071a383240fc1fd06191d9e082809b212d16fe20f855c8a4f1054279c0ef095d132635f872487b7192c366908880bf1b1c9a5405b8096016c751405d8ece150202dcd8d1b1e0134757804f1d7e0f6c2df84c9021a016c4638ec280b713cc2c8805b009a3abc9988eb71b1a363c0278ebf07b616fc264810d0b763b1c2d5805f00ba1ba42f4881f107a149c4f3813e89e7016c0268eaf26623adc6c68d8f009e3afc1ed85bf099204342dd8ec705be3aa42798ec30dd225e49d782b1024e3a724b7c19f054913ce0268eaf1b1a363c0278ebf07b616fc264810d118d) (ReplayFast.packedGroup 6 0x4a2a89bc343226d55c61d3811709b141c63689070aadf044c0bc556d810e55ae04285f4aad318bc2ed866caacf123433655658c9a176c31783ad091a554e945885f90be19b2a09c1b52aa600b4a09551d8b8654742e44f9186863e4208cc7db0232437a9ebc62f0bb64f5ca7c522f8f8221cc12b866f037248baab1c5cb00bd542614e95088f97197437085c2864714bc26b428586ae0d0cab2838f050a4e7c14986af2ac504661ab83432aca0e3c14295670da64e7c14986fb0d5e1824191868b243a1f3c44c87cb0231559e9cf834305261abc1ab9565064e0e3c3ed82852ac71f243e88861226e046615c81192ac55596369834305260c1c37d87e90fce133c3ec860921bd133e35784ceaac71b4ca7791072269551625b9544aa130834a8455618c2e18a4120555f83464d8aaaec043007e08e2aadc6af075a54349ae928aaa7f160437d82952a7d55663f3838eaaaf06e42e1555590c253baaa9d20f00be10441e052458d8e4912a9cc3ad2a715546a778c6eaa9f385ca7452558da649520d6c1ad04810e6e1cd842eaa9b06e489a554b82be4b62aa4c20f05360d2c19e5547869647c2aa2c41f0abd430e32690c290b7070442d4d3f9a7e173c6a144578bb6351a223c44708ae18aaaa1c4b72a854d8e3179362aa8710742af5541813a02e2a9fc6d3254e5432a9ec7cd112d54eea09809b048154e631785db2516217c33755378c22187c22d53818d7218bc2ed84b7075a10742ca93810abd52dea5b833caa6b193c337509f805a427aa99c36b2a31169e036882109350e662d185a7080a0e6431e83c0aa631b4429786eeaa5f172c0d185a2aa5b015c1f08034a1c302242a94fab837243827b5c3831ed53e8e08981729dc33eac77084d31f453dae1c28f6aaa5712dc2af53a9a75217cc2d0485b8d9e19242e985b310b61bb2a94c8992a4f1be425b888aa01b168c80685a8aa4b0c5416d51bd8d5e46f2a91c21506d60cfaa90d0950972471445c551f90ea21f292dc5db0d5a18bc9b383db04fe22f492d823aaa3b102c2fa47d385de095c3e087d2aa3706e412b5519842a4172a8bc28126cd04f6081813caa2b1acca8993892a19544e2ed9396aa231b647ff90232112181486f4c438d9a1b64621550f8c6a1acc2cb550d8bb653ba17fc8bb0fa20bfc0a382f0a72f193c9cb54ef8da653ba16ac04300f6010403c831505a9542e94d82d6aa1306b40d05507a6ce1b341c39504a67753dc99d55058bb6540e95883daa6cf192c31783db0bb64d9a7c8c2f706ae3e42a80c3450406450487190dea9ff0d1438388a720460d6c36c90df0c0a4772a7ec40b07c953ee32a85cd272d53e635d85db29e553de015802f02e51a2637b865904060d9c43c87dd10920cac344855ea7174e2c33754f580560834a09535186d253cc94783daa3bb47748445253a6a2438c9294cfb8bb633eaa79c2fb0da61bb2988c0ed262149f62c5927ca4771c0491d52678e02499a8cbc6c5232d47de31891f6a47b18f491e547d87f651f2830c14d20c1447e0a8911ea8930fc4a24430b82920c2a095c15f025550260399408a83f013ca0f52298d9a48a2678c53319e1455e3809156a2b7015c8ad460f8c66183a45bc41d116d43de36c90f6a2570d0c89554d78d8e53ca2cfc3f50b3d52ee20194d6a3ff1ad48ff53978c6252ea888c0fd222104de1fa8136a6571b349cb5235828e4caa305c10324690c8e3058322a627105c98952bd8c024af28a5c4b7229546c635c91b0914b184c45254e18cba53d2a6ac40329a950ae0a7942aa943035ca50543b81ae50ea8d7c3fd235d50b60a5942ca7f7075c9fd541b81ce506aa5cc14d02394b3606892cca6430fd4990533f82964cfa99bc1dd266d146620b8518a34f1b3c8d3548d88fa5382a3dc34d29714ab6214948c8247048c95652e382c24b8a2cec1f70b39512e0f8947aa6bf103ca25528d83ae4a32945c62f26bd2276329889c8dab0d3c94546518daa1942448c1451121223e36a888e84bf07b412f48678df6219a52bc70f14ad016e024805a93ab10144ea53d981ca4f624bcc40f12f1483e363920ea45b190491651d9880a4762832c40520c943de1b290f720e953d637091caa73f0d0c140912aa2730d24140913925f547de8fb939ea99b0a7ca665227841e19941b69226a9e706d49078455274953c63a7901ca9df0c0437651378d6244daa76c7270e9d44ae1ac912b286153ae87388b30e1149361a8924c8bff17dc2ff901282ef07e40bb45c58cc217122cfc14b0726141c1d9859f0a8553a644587cf05dd539e36285a6a9cb104c2a954e3880e11e41f545c78dca171aa70c1890195537e017813ea9bb07742c99163832e06a2051c0e70192028c8b154db81d211f48c3c183230d4ad620892b4a9b307e49378314a9af07a40abc1570ec953560ab86e90a8d534e076845125a540c68e885ea815307ec81840a78152029c31554d18896138ca3554cf815210baa49c0ed2925533614e8034a99707ec2fa54c98a2615da972c19b25c9531e07484a8a98b18e420e8438a8fb51f41d751fd8e0247f2a61c66506e21d12a60c29d053e10aaa5fc41b087152f68488670a9770a0433753c9880e0f9a961d29f01fa4f2213dc083258509ce13d862104e50966327825897ab198c332865d17a9132631d84c8a973417436194b78c32)) (q (ReplayFast.packedGroup 6 0xcf219bc7511d7e1bfc19b8a85060e1cec534934315c244fc4238a4b10c215c4a988b028e772a1429b86af0e762adca1887db10c2490c54f473b950a0c1c25b86f90a6e1abc1878a9f06ba573c70b836f14950cde3a88ebf0dfe29bc19b86652686492453b8419060e28f42b88ad710f6468ca98433b8dfe1994924834f1f450cde53784b70df21d4475f85370c821abc265830f14a61cec19d834f066d1cee183939f0232295219bc6f90ea23afc3208a57066e0cee52b83070dfe2aa45468663084a216cae7862b156a387410686e123960f8c2a64337860e1be43a88ebf0c82083c39d833b066e0a8c8f8857315220d7470b95cea3e31bfc0b980a70cc628f239dc6411d7e1cec1b79053084a28f2529c6ff14e229dc529830110b60d749218663084a0a0432795c91506227c31585cb0dc2170c3e081ff2a3545565858b1d022e576408b8e210d5e1d448f8852f12032ac457e8a7f1532241448086ff069e455453186651f4649228aac20f069e3afc3718307120a240432086ff2b6e216c58c8b1b0d7e132432e923d20a606bc21490f322a947c619587509f4743cc8cc432b896e1be435784cb156229fc18389051202190437f8ebf069e083c18795d50b02160c70e8b1916361324913865d23a64cf42ab926f047d045e710811706562c4419587511f4614dc3578a970dfe1b4c1808357052a490c44f8899112e3afc1a882670f821f643e682f1026247c453086650416535c99e93a52abe2c328f8c35704060a04433825902ca02ec52191578e7a063a7d1c32b0ea219043a89157155d0cae7d191f10ea21b0c3208a9f096e14dc357832b2b9a160459351f18ea219047d1875122ae2ada7d1d1f11f454e0607a8145291147c653791f124cf12dc29b86af2486573444c91c58c0e47128c6d18d02693e8e53787511f46499c55493258ae628e2933c34d2a313e8e25b85370ea219043578fa314ad47c65488573146d3e8e327828106a23e8c54683012b92172c2ed9580822f388408b8b0b163a12dc3a886af23e148069008888a477029cab751f19202241454c953f16320d44133920f036a535c22a83b90416084411c94cd24de4f748c941178ea23884320811722ae322a08bc7511c42190408b8c9122af0d347d14117822e3882884c3a7241d045e3a88641022d3e8e36186ff1d7e47c4aa487370e760dbc0538fa287470dbcaa341178d861bfc3578901120a2ac41a6829b2332298c08b852f15fa1b8c933923b22ae1cec1b794f715320c0442d8b1b0b1640fc1d1862a822f0a6c25b811716322a6435792431132208c9924e218ea2132c2b295d3270238845888537158a29f424a9183060e2c3435f863b221221542bf4e219c422b3471085372b8256fe525857315c13886adf84b70df214dc3578a75060e0c3c5478e212b9d4e069c095db96162c74aecc4b71a622a6408c8a7ea7032c7456393810ea1575e1a79008a703132c2b28b0b27022ac2aeaca992b9e29fa9c0c643069e083c39295d50d2a49ac9c055d589922c62ae9c4cb0aca57461338750a403480492155bf8a6e1254adf55cfab9e490a537c49314de44faab5d1a3227d54a69c4953489b3176c26c54f9a906105cab54c8f8d5e2fe46478c2529f20a442c086d32a51573e9b98896a3330db48cc53738da64dca26cc62f2a690cae29b84b70d5e0d5c14a83012b9a442430486070fb6211c195887b02ce05a426c55cd8df60a5436992a72485572e32e85c0a493190c75f9248aa6b0a04a9a55c98de6227c44c8873108a19bc432c5fd0ab1045e35785db0c5e045c37982f505ae219416c4117913e226443188230b2e135c0d1811705b93ef67de87171fd9571e20783c889b312dc3578357052a1b4c9218899112e208ca9387cd09b2135c2c2858705de0bc40268755028a442aae2c63b0b5156f614095bca30714dc35795730bb6460c43186812b87227c3754285860e4e7a08cc343050a0462ae0c48b2b7d45b629b86af0da60c04377916d114156fe421906eab7b193c33855bb808a010c2d44865822e068c26b88650b2d54661b69518a3071abc1d691832ae534c61838d30a2131abc41288610de61bbc2e5868122121682921c6d3248546c625b91b0a35334048d455b98502193c3af55b78502193c9eb55b59a2e314c68cd55b1a310c8e25a8322a70b449c1d69384ab4f14bc8389571ab4e1352992c1b5264a55c492252a5868a0d5c95255b38b9656c2835d06b23e540be1a286f506ae0a5436f902eab3f0a5435a959eab63017c59655af8c121a1c192559f896a567a7bdc27f04793db67bd8f6cab5b18f422f55ab8b260ec2ad4c4010ec9569e2e583a70b4156960a784d6ab470a1c3e18792ab43196c43c5223a53e054c911559f8dbe22d2acec2f70571566e02a80570b915666314823c8f73070c3dc8792a54b1b4c95255978f1e56563cd816aab231b4cac85593883a10eaac8c291099d3dee1c18f7aab1f084c0d0558d8c7e1692ac5c6312691445e88b81948edf024406c876eab1303dc08d44d9807200f426c5587903a1fd41d855858ba61b3c37655838c7a1692ac0c05f156555fe85f906ea4471004911557daaae095aabdc48d297d55e608b84d686530d64101832891130d5c193482989aa20a444450718d5e41c2a98c6af2a6155de3269566aaeb02942175573875a) (q (ReplayFast.packedGroup 6 0x195c8445387852a0d94adb5385841609da9c1c6e50cc2170a414c581075a20a260fc4c72146307c01a52b3841e4aca68bc6af1a2d17e625b85f8a6b7199c92452ab836a483c22a82389127408c4494d318cc24e1a386d07f23e5180638683248bf334c42fc860126b61c1293dc5db2aa549e632e86e12aad49aea9685c886471abc19152058c22481291cc18324f548963188704a40b4c3c231840d095d47c60fc9058a3c3160491291f287bb0f741d2515580a601440c7460985f60d9414a86cd0df64af43049590a1af07043ed87d105dd428620d866d23c211b282ec8ad114e223485f9238a027056c09f4f9b882a12a2739c64b23ed20ae2ed882b251534de1a6905d0c324e62698c6f51116223445c88ad18a534b632c8885910a12b484a4d1d814e05e268cc58b0bd639da68bc4b52b4d324e1b386590406404a648c0bb04f9323e32d841b10e9322e20f95a098c31d14331857698bb435c45d4c53a5561c1260fd52d07720e9260ecfff20464e32328c5cf0ca1306e5ff8846983345e489f4c118bb634b2600c75121e12ffe368852f096a20c4430850923c241c25fcc62f10f12f9e0f6941a961f2c3c5ff4bb7833a1a9a5a7cfc11f8a1ba47cb4b0f98361234600472b8dc61a9a390cf6b1f351a2602280411dc1158e16086a6827b46a47cb411982b204f208bc43d0e4e045c26581190aca1d3c8f8431d86c249e208cc119087a1c9c18e811709960d343618720823310f4393831d022e132c2b1874b02320d2c8f841199616324c26581170ac610f4393874b1ce61b3418e86af0232083c5879181183a0c1c1878fb082332c2c64984cb022e158c21e87270e9639cc366831d0d5e083caa39549161e0d540b29181023222e48448b990cb254cc5f3443d964610f418e811709961a241a691550aca47c2344c43d0d120c3c69891552ba510f65918b4f0e56324c18e86af22aa40cc1878d311c4e38acada84b7083a083c32186d502ca550c424884710c6203421e94d8969f1cac08b84cb0d862d3c390c5650e9e1c825a7c72b0d862fe2395c1170996158c3958b4f061e34c48aa8fb0969f1d2c69b8c1f06923f0a587c4b70df222b4453888d217e0a3c93595428e57324c18e86af0e562c3c69b86390e0a229caa490bf02ca550a587c72b063a0a6c26581170ac6324c8cc8b0f176e38845a74bb7822e132c2b191551f852c3e25b829b0d5e0bd41808c610c721c1445788ad10c620949c2919318b91cae64986af1a3a18e438288ad10c2314ca7785cb00be346468b468986960c7618e81171916323c344864b19211a2663a86cd214241ba18ecc8f2a7e48146478b0f2b5e54641ad86cd0d5e304425b841d2a0e40cc321871f0d8630642c08637063a2edc105925b18350c7637b82030cb21a24395831d2705541ea768c8e98235464a838c10ab5f546408b8bff06a2045ca8c8bff2a0f1b0ca76925e991f2c8c55895db191e48161a88b0e9927045c5634c8f961e45548198c930d8648146458c8f192148163619204a9b3317492a8c18a40b455408b84cb0aca48147e152fd909641ba649cb0f17f3455408b84cb0aca1c825fbd2fd17f20d246494b4f9f6253641c58f8c961f2a645908ab1161e2c2a08bd5d5022e1abc5a7834116462a641af874f20662c74a838b18969f2fdcaea834f169d30967d087171f392d3e5a78d31061e045caec4bf7969e1abcad786cd17ee0d7c6129519156157663a78f96984b2fe46088295096e53da5fbcb4f17ee54646124fa39f462c82aeacb4f061e34c408b874b2ba7132cae4c5671f61522626585010a5e15347d64b4f969e045cae981172b5e57241af8b4f0d5e52245908a4506d61c3c32c91f7163957265a781172b92574e32095d2ab9356bc62986cd2b91574e3a79398ab831d3c38f4b4fab5e2d3cae054f78dee53daae0cab10d9a570462995c9a3ca3182ae0cb0b161e2c82adbc5ff29fd56be08b8b22968b12d45a24b0f8d5e2c3a5a2cb45196b1bec3ec8cb4ab0347e4442548989961d2ca44555f914e3ffc1ed553f9562546453f535ba6b6229a5a7c1170e9e2d3aa8dc4ad22c954661ad86cd0dee0c1c14983430c12133c95ec7db257953de304868b111a439c95ec8bb2719182630492bca913159c7e9532b8c964caa97ec3450686307291ecfc11f72134c7734c5f881e155a623cfb1071a3e32607c3531f2d2d1644c953092030a04849432b81064bf208bcb45022e303c58e8b0b16421abc480852f0655303eaed8117968a045c5908b4f8c8249325a2cb450d5e2c743188705115a218454c950d29de172c02f8b18968b34c418781170d5e1bd47138c5f0c6248f425b8705115a2184a988b45181e49546234b458d5e18c4698830f1c4e48f438288ad096e1bd42b88b4524aa2d3a91ec6f51a62314c60886d305224bec1a484cf1159317e37a8d311836317c1a49591115a1abc3845205868629fa8f8c30f1a623ec27d1c34914fd3876107833e9c2f080ca7590de996b56bc4454b0f896e4a9239dc42508bd0cde20683c8823312dc42287592a86157c9028cb4822f388408b91550ea21abc19b8a7d162223fc47e873b14c20cec5578a97060e046425a8a53948615c457d473b860e23f447f8ebf0c821bfc1428aaf069e083c54b95b710b62c3458786bf099248f432e86e1035e414c85190f30226) (ReplayFast.packedGroup 6 0x38487f51b38df245ac25c91b2ab5f00643cf816aa407085490155a789724592ad1c8570afd303e18c83012b46001460b874b2b4e0c3c60755a3800a56ac1878b232b460c041ab83190e9e2ce48b98fa115a60dd424a8fa9094e11d42ff55ab8e9e09daad3c00516722cfc355924b113253bca8695b2ab4700141048af8ab4303d499455918b96285a925c345249555c620e8878aad314cc9215557897240baaa9c6ab24862264925c7d90eb2492c86f4d198b123462aa1c3fd2b55545e1b09516aa7f1ad48c052498dfa4922893c6b9224d4276380909ca36b1ab48da510580764412a9ec193263d0a1e2e78287234d3ff63218ffcaa5b18dca7650d7852a435c89d439b814a0e6aa8dc4130951544637095caa1c3058c8708312a3131b0c8c44399a5ca0e628f1c6e123c6572aa83c84510f51436027804b0a19345e41288611a2d4d6e9ad91f2a9ef18ecadd54f38bb64e0aa76c3ad279d536603f84a8a6b7173c9ad520b8106482a9e7c48b297d4e66317938d8bb625ec9c493838c9a124c336535d8c9219b29add1ad225d4b2631d86bf0a6e1abc412886124014b061d385cb2315499e3f1878b02354806ab8912ea1871604953897aa0eb03d49644b4584060c9221ec6332185082621e81170412305444f8873168a0d0c53e8ad916221934249838b0ce219cc31785cb00be2c32685c64d092655a221ec00524ce10f25a2c6af09961b4c14a86fb168a045c3a88537182a499c1048899068a41d42b6854d1cde222c25a8d0aa0eb045c1048b45000a305e1a28b3e968b0c0400281170a6e499c104834106862d142658c170ada15347d6830f0d86497a60bc277182d2d163a7811724ce15cc5214209a4ce0a5436983570602305444b87cd05e222643ec85370d5e2d149008325028e08249604b458d5e2d121bbd53d05dd0a1e9ae8286800b43bc1bb80050c8641d435494ed0e3d41d645d886120ea305408b5075a0ea22ec43094ef0b964d6c02f8aef2a1a2bca926c64329da49329adc30120ea4a0c002830f29da3e5a941c34314f148de3a7903299cf33b42998ce6a1ef0d0c15b507586ee190c002872718a71b04ae0437798a60d141bb4c53917621846298b2b0d5a41d2629d0f718a622ec430805f0b9653bc3578af6a1ef22ec91b8b2b0d5a43da91bcb151176314c45c884510c2017c2e594ef0cf6405c8b48ad0a467140c5da50f790c22cac83ad50d166d328610681ca98a70014393830f060230943a48f96984b0d0c54445218d8a148260ac6af0a6e490a609c68522d1303624986709817125431986709813192c3364c03891648da5fec899112e1d647ff8c52976b052c9e74bb3809a012c1794a6d8c3e118a50bc6b129e525ee35692329183218495e488f8926125465047c5892a2ff22ffc6fd26b50c9ea8d938c85ff0e9c27e42878d5a18dc2cb42778c864932002c00506820ddc527834106ca0a5436992bd0fa20ddc649800504ee43bc45c88c10fb21d7483a81ff060229b4177838f0cce030c0dc928284ef00141a08365052a1b4c13b92bd10c220c43e883770bfe324c44790ef0cae22f445c88c110e61f643ae832706020bfc17882ef071e012c07e81d903262c5448f8a6d12f64f2c3ca87930f8a433414384970bca19b24bdc1b90a664abc37883cb0b5e172c2e28b3292e70c047d0488f86820ddc0028ae4907f065c50b47c38a6615fa304c4030ec9166618082f086ef1b4c3559386800b0d44393874f000a1ac433d834106ca0a5436992bd0fa20c6418783012a220bbc7d087e503720dd41c7827f0b32199c1bb93848b330a543698365257a1f4417881470e4e300c45c88450fb20c9c83a860d041215d42ac8501258114e62e9889c84ef0d041b282950da64af4430907d0fa2324c180951105e20bbc3f2838f028e037c29c8605040e422445c87d904ee0c9a29cc97b20e909de07e819503b21e843d3878d0f661f0c0e282870ba6223ca1686f0800b0d041b282950da64af443087d10f92324c2cc835106ca0a5418083412a221f941c780df04fe1b4c95e87d105de06e4430924305e2052ca7b8503009653bc0ee84030c12324c29c872706320c3c0028bb30afa1d3c3258fa9184a45cc87b84a708fa0dd40ff866704ed00162a0805d107e00144b987bb2b0a07125d9c6d306ca0a54a7b92bd10c21f4464983012a22490ca7782f105de1f9429981dd02020e3c9e580df2b4518261a08365052a1b4c95e88610fa21f2464986090b330beca7982b9056e166437782f105de07740cb853311221e5450bc7bb0f6207148d381a88c130d043698365052a53dc95e88610fa2324c29c83510c1125ee87388c121dd18263698bb318160c0492194ef05e20bbcac285cb0a0606e46049383180d16661a086d306ca0a54a7b92bd10c21f443e4853905f653cc15c86ef05e203d40a284030a064f3a29cc34106ca1b4c14a86af176a0c04a8894f7257a182442e87e5112e1f441c7924329de0bc40a380df0a7213342e582950da60d9495e87d105e2012c17781d90bfe324c9cc85990eae4c7c3d9864b2b0a43dc10381c48b3300ec4bd859900be285a5dac6af06820d94369829506025444a7b8c93257a182444b84b7096a1f44a7782ef0b9606e41a88bb5182a3034ac293831825506e29b811698070f6c844865718054e663699386a71b))))) (q (q (q (ReplayFast.packedGroup 6 0x2d9c3068c73041230b25b4cb670c1a1b0c3648cad18ee08246174b678d862b445b3870d16e2551c3868b670c1a13fc1b58bd1186254546604b6796ce183427f86c92a8e0db45e68c2b2a2a32aa5b3c4ff0c6a1834354868d0cba47cc45688a717fe42fc5b385730ae2327c89f8cb096cf2d9c5b4856d18322d8a1c0c3ad0d9a192c2ed928b2a7221744318fff113e42241c086ec8ca322bc456886d10c2194417291a699bf14bc66f4ce5868a0d6c8ee4cdf875a54fc8ed91fe99ab173c9ab4ccf8c6a176c8f98ccd8c961b3445788ad114e21cc4308fff0cde1bb41c083da998755cc633d1252a7d31066418005187d2f5e2ed9566977753bc5dd470d8c1a330c27f86350d9a1aa4633860d198613fc5eb870d26d92f5e5eb86c9188133262f181e12a1d2f5e3068cc309fe18d436686a919921cb408b9349115a21845eb4cc989fe1c346614cc78bb633f2661c60d0d52331c661941b2451331e661860d09fe1b0ca0d8bef18d1330e30686c70d861b243548cff1a0a57c467e4c8ba17e479a643d13f095b12b49584c3d8d9230f2633c35f247d315e1af8b5698ab0d7c51b4c4d86d228da61bc00515452fbe366936d251e25ea5ebc6cd0a6e4da25e3c35f10b12f061b09250975b18d49a44ba582ea4b4c107823e972f2f041b28bc68d07059420c952a8c0b1cbc39686050d052de61018c8a8d1f500407a92808c1b1834692868f16f21aa45cb8e7318ad2e5e1af8c56971717345d2468f8c1a1b0c695460d96f21b24306868f1a06479436c8c668d1f1a3c5bc860d09fe1b248f988a71ffe310c863468f96f2183427f8b8b0c1a2de48f286d9172231342b78b548c1b2de437b84ff0b021b0c3648d091a9234d4317864b0d1e330c3068ce5083e124c89f95211092212c68a87d710e621e445f846d2706404486c83cb0b962fbc6988d468d1f18bc1d6841d20de1254836460d96f21b0c6a484ff0d921c9c3a386c70c1a17ac6a385cd0ace3fe2306c65f16f21b0c6a484ff0c5e1b2468484b70d221a3c34693431a92192c5f7915d06c21cbc45e88b90f8221cc42295350ab2172c306957c97231b5c8f24b8b8c6a1fb48f98cdf114e3ffc85d8c36970b192c3974b7998aa321c5eb8b790cc61b245c284ff175a18d436182a70d521a343a8856d0e8a2e5c5c58b9106aa4d2429681911a7a0d14acf8b54990f2f5c5c88bd70d922e145d684ff0c6a1aa460c4c658ea242aa5d6cbd70d862eb262acbaf17af2f5c59e4be38a5a3e225ebc4ff0d861b24354868d0ea2530c5f1857317ae337c6818d49189312dc5edc63523752f5e2b984ff0d861b24354862f17ae33d469a8c1919a92f5e27f862f0d1a530c36186c90ae615c42a68bd71a122fbc67284932b7244fa5ebc5710ae613fc317868d29861b2435491f3115e22b44538873104a42fc5ed84b7227e2f5c66694fb2a6a14b466e85cb09aa19742e1859325ca3d325edcbdb198e124cade4be39a56349468d863523e622bc4398be32b7a15cc2498cce87bf0f7c8e544ff8d8e13fc5944bfd8db24e1a27fc6c909fe1b1c57744ff89fe045c3668bfc89ff13fc08b4be98d521a348cf8bff0bfa2d7e456870489ff13fc3638c551a461b1c5594b518d861d4227fc5372bee0a9c3548b51114e42fc27f4b518d8e57dc5a88c651a462fa4927834516bd2fa632e868d0ae615c45f493490bfa467c643820918912fa629b919110a615fc07092070d521a344568be917fe124c6644d2398ca0e8c69144ff896e464427f924720de156442988ad084215fc41284d509ae0fe407b814d24ce0ec2691c6c7148d31963638b2c83634b940d8951c98ab082462a4be9896e22b44538825217e13548b2900307f21274210958696a357dc5a886c70d52045c5f48d230a6e4e4c6904be98a6e57dc15386a918ca0d645f44c658a6e57dc36382a70d52464444c8191248634f49a4863118c934f625b88ad114e209485f84d7248e400c07b811b012e44f43c04be9a322214c2bf8191240e12dc1018345249e22b44538825217e408c26b84d520060c9407c811b07f20e543c387f707612d4608b8b5117d21b3c3638b2d17fb57dc8f286c70d52315460a835f17f92fa6afb86c71a7a1b348f28d2096a31b1c5a88be918c630548d695fa986b145c2a64b518d5214dc36786c72bfa22b44538861217e1bbc1808b510ae6315489f8c34abfb1aa4afb8709068a295cafdc6c72bee1aa4384834506821a548cc8ab2a7271b3c31885d3272557e660d913eabef1b1c3618b2a92e70d7c4b952b18cae1ca267ec6cd25624db267dccfb19f933fe6828d090bb633faafac8af10e64e5aaf9c86129de3112af8c301188957be52e9515152545e65578209152d35062e985cd1a8119de31c86810cee45e48b455ed90a621444228fff22d21a0439655eba4e24ba2a10c415284157a620e9520abcf0c1c35886ecabcb14cc80248a9892618c42bf88a90e09578e3ac91f2abc3107c32b9520abbf0a4435e888aabbb138c23255db868248b2aecc55d095a2162aeac487018615e29f6c1d727d900563c887b70029574e04780bcab97013486655c1881e011402880e702ed54be7c48edb09a63e0295cc6b10f92218495c952f142d56de1a78ffcab6b0e147d055b38e2e3ebaa93c30f1516045c60a889905220c0436986af162e549c3a78e26a1ff) (ReplayFast.packedGroup 6 0x1a0e25b8b7b22ca44c49c1450da9862e321d1c6c305c21d441d1860d09fe176c31781990d521a3408b8bad16ca22bc456887310c253cca778bd50e8a2ef41b88b4c874713fc17091f3115a22bc439860d0bb618bc15386a9022e4e0c1d144cd809a4fb21d5c3ab0bc216521d1c537096e209426a83ab09ae21848d8863523e64644453814d10a621fc85f9171248e156407080f70c06046c3c38803093a176c337838d0de50b8626684ff0c1a24d48f988ad10c21c3417081990d921aa41d18c23248614cc2b88c7e8747133427f860d0d061c3431a86c907461a0436986d118760d142b7937f18650e8e26684ff0c1a24d434191f311621d6c45390bf115a218441883a30c6a1bd436486a90ec614cc25c916b2b4e4e54480857f0dde143487c85e10bc6261c87f4763899a13fc306893523e622cc3ae88a7204622b43e8870d0746066436486a90ec615c461d4763852a0d14a8083570602437c3b1838f05de07fc33283711f5524d626686f505c2183427f85810d921aa46418345228222b445387d110c2408c61f86d3052a0d5caa994ef0b32222444685e101fa48ca386c6c916fe1a0c1d184ff099a0b840cc860d0d921aa48f988ad10c22d7449a8b7d0e1a53bc5a5470da3e622bc31a86f50b02172c2e78b8124b22dcc5bc870d169524d68f988ad106218d49ca92af0b96173c1e5951117012406456886110621b4c29984b921921bbc171905c8d0730f417086c919021a0c30684cd03321b242b88ce710eb0d14aa94763852a1b4c4a78953068a0d5c92583012aa61f3c3f382ef0a7a14fc1c781d92a791a0e30684cd0d060e8c27f86c90d521d8ca80870c8ec71b241708b5c8e1b0a54369834506ae492c18095530f9e1f9c1c782ef0a7a14fc5d980df03b224d498f46838d9233b21d1c3a3099a183427f85db0c6a066436486a9272a1a0c2b9856d16f91a0e266860d074613fc2ed863523e622bc43993830d524e540cc86c9198a15c45b945b3a1224e0a1d1c3a303321b0c364868d0ea2530c5bf43a3899a0e8c306453b8502193c9c544cd8d861b240cc84cd0ae22e1a266c6c30d92183427f858119ee33ac29982e1190a1aa467795cd1889128e36883d10ca633521d1c4ff0d9257ba170c2e103321b241d18b8285c3183427f86c30d921aa431785db05c2128ca9a95f31101128e170860d0c9e13fc24cc5db0d522402170c49903321b0c36482e117b9126630684ff0bb61b2435491f3115a21845dd81990d861a3463242e186da551a0ccc1990d921c3457c42c98da2446a0d3c64d17ad0666164870d0d862ec427f91f30c1a16cc36984cd0c1a16cc369868105c22d2427f86350d061aa445788630b2a0eaca87803b115a2184838882505921c3436386c30d1a0664323864d0a761d1c08b941b0de62da46648763174e069c1f192590b9207c42fa84a3082e3fbc7f38499292d1d8e326870d1871069e3868c508333183445788730d0613fc31a899b0cde19b407188632a1e077c2d986d30d021aa42ca83ab007622b443088a7104a1bd4164870d0b020a9c29d89430ec61ec40cc8875083e2eaa0ccc1df0332069a4cdc60d0b661b4c3408683115a218441288af10e6218c38684ff0d5214ec4cd86350cde19b4071950f03be16541d5803b16b61d9440e849b0a6e2d9c379453b8a7656943794bab8e1a316a5b4c70d13352d9e31a838d0cdd16ce34186a90c1a22b4430941b0dd513363868c6a85c30b2438682e10c922eaa170c6a90dea13fc30688ad10c21a0c45788630c6a1b3c2ca86eb099a478429d91a7075621cc43682c90e1a16cc1708b670cda2eaa5b3c60d0d9e1a0c457886d0b6622b443086a909fe218c8d38cc92a1e1c34153910501c6424c6354b4989fe18d434186a9115e218c2ca83ab2a1e22b4430887310da2d6c386860d054e33045a48cbf0d9e192484c86eb0cde19b40eb853b01c644125b2c6cf26b52d6e633912685931a0c386860d09fe1b0c35482c916b653bc63542c996ca13fc16486350d061c34306811728364d2445788ad10e621849c1897b0da615bc61c4b658c1a1c345b284ff0592314434186a923e655544564b5b91321d645ad42c98e1a18343618b6709fe1b0c3868d4b0c5e1a0c5b488812a6a0b245f94b698d061c3430686c30d522184aa842c98d861c3430686c92a6631bc3a482c9060257225b2c6830e1a183427f86c320e2227c44c88730eb22d6c3178b6518de082464d953517e654cc3a482c9060252225b2c4ff0c1a1a0c83895e311312d6e8f98d4a8d07183427f85db0e1a2d943418cc10b9e35143648d070b96337c689925916b6338a341c4ff0c1a176c38686c91a0e2da427f86c90c1a176c3868d071a522f345f686910d052fb627f906b16c92f365b286c90c1a13fc2ed870d1a0e173c6a286350dea16048f988af114e42fc5e64be9975a46b460a4bd1860244b25e6c65f0cc2338c5f6954516f20594aa48c9696e33e042c98f3c8d075524341908c96d331ac1048c9696cf326c1048c6e96cb1c34361860d09fe176c6a54b5b8c1a13fc31a91f3115e2034a76811696931c345a486c9195e18345b38c79041230c25a4c4ff0d921aa45b4863516922d942b88573194e32749c78ca896932d9c3068b7116b608245a44b7196d22dc427f86350cba183435485710ae630645f48c9e96e3)) (q (ReplayFast.packedGroup 6 0x2f3406c80ad0b16502c6428e5320ca120c6324c8581ee024401b85890b1a013c98093290ee2132c64280b09443036401b8c9f187e23145e685890b1a13bca5783c713aa021c21892d928160244058877114424c0472a857d1ca5288665581e91c2928465108be1142132be6ab93df1ab932ae0f481e31c364f7c6f241198a02141c6dc81890231231665592951ce1230e0238589118a173c2ec88c300d9231602385890b16283446285e300d930ee0298c3a995b0ffc24d91010a8132ae61f8411100607f40fd8e289953037c06c8d5a994f013c0268df4993f05540a98e1e993b445ca0b4c9b81c2501a64bc0390076364a64ac18d0189324673694111cb132362c4858b197632f42ed8cb899132a540028aac976b03f45da4c8588620f1a641c04f2055320622a945e98ff07f482c4c7d88f6419263cc62f24f531de474891d000a238a639c14520e931be2c4858d09960f1c72f843108aa52ac6b34c6b99ba2f8466d4c69828a56823bec7bb0ef9055e1fa815689f31a842c4858d0d220f1c1e1840f09f1319e39e857a970f39dc5c38e6498cb011435086a30b12162c02b907313aa4544277852302292e9e2c4858d081a2e9a62dc5890b1a026c22a921928e90eae029810b07553166305852898a34b2c0574c4f80a6015c2944c4988a215aa622c16128b530fe7278c3d9d7e1d4261dc103212d30e622d945f090d30ce18d82eb151930c68869302985f1504a0d85448757163c2c6803f075530b60f68261214d30ae23383d28303098c0c04c23817e122c0ca4bed81ee2fb260dc5011121305e040831497f3056c9ee4bf3809a07743b04bed829a046a5f5c1db05d2070a5dcc35f17712fa606980df1af52f862e785cd16692f7e33790910e192f762c5858f03da073a5d6cbad00aa186c312836b21fa2eb63518bac87330e644bf4bd99b6236fc2d78db697af2a946078abc97ab2f0c7294bcd8b12163496e4bc39cc216bc6fc4bbf8c6a1acca5891f2977b162c2c793b29777058c18a80890aad2eb65d6952297670b1c1874bad82de05c484b4bab83f6200a5d4d10d281d0b16162823e974f11341e14b938b16163428d83e8971b13ac5c4c40f295d2e1e3358e0c9703003ca5c4b7d821650325bdd20b16f3104c2574b73963e045c67c4b69882643ea5b3c6310fd92d9608b8b1e96c33fdc2be8ff096bf506c3774b5d897247b25adc6390d56174c97b918096af1aac9c94b51a2e6155a5a6c65726d52d2e03880750aa90e1e32e86e12b350dee35586310c961b345a5838706f60df49c5438796961aac318864b0d9a0f6ca8188bd070e4d525a5c6310d56333497a4b498db20d7c89a4b418c7e06bca7a49c99392271c01a499ba31e02fa4c3c7170ea1254e1c583851f6d253e17481c69287015ca5143dd884a0edc1ee49358c861c92414c6b9105124060dc8c908d8f0a4435e82f729d1195632a86c6916b0c3c7d048a38c860d3c10792870e4922160b2888490c71f2495e45b58db616d2412c6dd21ad1a1e25b91ea8d0b16045fc467f86b23dfa33cc6850cf219fc34388b49007162c2c485f08ec71acca7f470d8c621c1a302c84b117e2134873835b0c091bce2e485c3073e53f2363c36322760704899825684330a8410c833e8d871d3c391468f8e9e45ca2dac6530b6904b609693c125091a0e321860d8e9e1c7c39186c10ac913fe1ae913889ab0d2caa4829b248a464c80b954a8757026c01a43a9a3f215721d1cc1715790e6607c804300820b6a170c0f900f6010c02080792a490666370865d2a220e642e140f98d5213fc30683a305c21b4425a852f0d061be40cc863523e6478445788ad114e218c412883110c242fc1d584d509ae1bbc375913f075203e40a785cf0933142486483d505c64c8c09941998c1a0b841d1852f096a1b440cc84ff0d8e1b0c35484990b96176c69f91e3105a225c9218c688933183417083a30a5e1b4424c819909fe1b0c354868d0dd6227c4398751175218bca9a8b4121561a3a364c3cb255d1a0e27f860d05c20e8c34186a90c6a12645af852f0da221844bd8b8e8d1f2d841048b568d0712643618b928a77194c451449989320e8c170860d09fe0a9c08b8bad115a209419188612a62053c41884b50da214bc5f4868f0a15126630682e1022e18341d186d105c214bc0cc84ff0d861aa434687510ae6530c34184990a76197460d46838c5e176c9c6897b2a522f6229dcce1227e349a24ccd43094633821d1c2e10c1a13fc08b853b17d213fc30682e10a762eb4457887307461264a898b52893312642b881988a771b0c0cc84990a7615c45ab453b893206642b886c30a762dec30682e1022e1b0c5c9956b182914ee24c856d03311436107834b20751266170860d0a1a12643418c4a8a1b14ec24cc4ff0c1a14341d1864f093114ee0cc954706de2e22286c6c30c1a4aa462783a309fe1aa41808d110c5e176c29d43a396a20e8c17081990c1a1a342868bdf189642ac341c2091911143630682e1022e066427f86c30d1a1a0ca61850d04122d4a341c683177d14360cc856d05c2183427f86c30d521a34855850d18fa3124646468397d22faa286cc69041232521d1c3a30c1a13fc17081990d861a343a88117283614345e18be10da615b49cc8bd88a1b506c08b85db0c5e530c286856d0d06334462c86d32719) (ReplayFast.packedGroup 6 0x36749fc449f987e23145e684cb09de4fe49ea8761221a02c40079328877b30fc4628bcd1c12000408c8d6904be0bd4461883d1caa005c2188e5b01c2021c1de92d927f244721e3d10d0165005e61f88c5179a396c07085890b1a0f1c1e184cb09de021c9fc93d50ec201b491a8a25221a201c9948dbb2816003c00b9265016214042459462823330fc4628bcd0002396c070825f1c1216242c693e108aa4fe49ea83c70786132c0418405107a2894969940a800330fc4628bcd142a00042be825f187e23145e68e09142220f448d81550b12163424f80390ec201b48868783100e12841e383c30996020c08c8a25281614149698d668a0b394ca5c92350242005c6dc82a707ae4cc45ea44a1987e23145e68a110afa394c0aa80450d2e1a8421884551ace319405894ab001e004c6c294b900a22df40c1852d0a5230ac2bb449f800215f412f8c3f118a2f347048a11107a055417a85890b1a4f5427793e102be0f1c63788c31ace10c4003c761221a5192000c25f187e23145e68e09142220f40aa82f5000210c4003849f1186524224fc8c5187e2f34704825f142216342c4800108620f1c26584ef000e12841e18083107a246c0aa82f50c36188c62d945f0172121c046849f007228943b28dcf1aea1de4a1d449f82aa16246d08d911ae211aca5087790efe20ec3b288210a82151c01d89c3093e14143739362894320f40aa8c3f179a04646d1803900b9001e61f8bcd1936517c9f44001987e23145e68a15118a30fc5e68e0904be246c5088001107a055417a80071442230c438876100da44344109465094236846e784ef2a9512865e689fd09de4f7c0af94af18de4b640418089094211ac6e28d750cd63724616828d1b8e091488349fd88ce368c6c884a108d619ac6b88d9701ce461a438c83d02aa0bd4461806d1042210443889fc944330fc5e685890b1a4f8422a8da31b4211aca2f8d70800f231461f8bcd1c12097c48d8a11000220f40aa85890b1a00e43b0806d221a1e0c410884110e2001c4fe8455078e132c02e9103023212842e98c8c93fb055461f8bcd0b16359c6b284a108d619ac6a78d5b01ce07e4616828d185e34bc75f8d59048a0f4488385e9177e34ca003c25f187e02c400794b90236132c1538d01295d000641e815505ea30fc5e680450b12163400384cb295e0f1c03a845527d2230c3b0806d221a208424d8e531ace51946e880b1295600046c2850716fa36e2461c039007600dc6578d50907b2ef4653400782aa30fc5e680450b1220f451081190936207441087851076151c461800713fa13bc6d08039288601b46e78049278e2df46c049fd8b12162c6788cf2800f1fbc980800707aa173c4fe41198a02055461f8bcd008a188c31285890b1a394c02785071b72056c9328dd1144a368c9f08c3b023202aa510cc3f179a28560678c9b27d20264a3a483d82aa150441b87fd107a038406f8c9b1ca638141ec8c2d178520f62a0883d195a507c7294a11987e23145e685890b161634832840520e6275423383c30a02132c2188455142a4fa45084a15918a30fc2c4858d080a0f0c22a89d509de2f342be93d5190a359a508c1550a8232b44208d67006e240c036491b82aa30fc4628bcd0b12162c2c68e6127b6038448d9065080a41cc4ea84670786140426584311959246e61f88c5179a398407093db02aa382472c804f123635b401b9490923739640278c3f118a2f3473080e127b6055470485890b1a4f8422a8da9078e00e42658a1484bf30fc4628bcd1c1216242c68c9f1236097c5088e6d1cc235b49ed80e127c211546d483c7078600e426584051cb2013c50ac05d0ec232443c183ab2886375a508cc3f118a246c12f8c9f179a38242c4858d1442132c2778a111c3e386c6ae8d990afa038422a80390786101470c804f00ba1d8428387831b66510c1d58dca942330fc4628bcd144213bc508891b04be327c7048a15118a30fc27784cb179a320472d8da51ad2038462d8c830ec2502c3c194429903231461f84ef09962f343748b1f0afa4f546b3845518b6517ca058c9b144b03dc9944a118b12162c01c8da50dd2284250acc3f118a246c12f85890b16012464086e9142a2f845124c819ad232046c34c83918a30fc3b0806d0f062104a6a8da51ad2510c62d8dd2944330fc462891b04be2f342c4858d078e11546b48d671aba1ba42be8b1e92371894309858b0b1e246c0f381e903c607747008ddd1be2089c82a491b83aa162c2c78e2503b6073c6ff425f9442036401b8c9f187e23145e68e090b16163c6558e6d1c4a320c26584ef123636a41c18e9d060e392c090825f0f0e572c6ff4c8381b230fc2c4858d078e27542188c831cb132ae51093e698df368c96c8dd09237132c48d91029443327c61f88c5179a38242c4858b27b628849ea8c6f1c3e07a46558e5520e6275429184cb246a36ea655c1e901b200dc61f804f26021d843b887831956132c96f94b8995716242c683c7086240aa637cc3f118a2f349ed8a2127aa036401b8697193e382402286a10b1615f470d86e903d231946428e53009e4c043b0806d0ee21e0c4208cab099614b463794af1b0a01d40448b7d277214a45ea8d0e9957186c31192e90a8636e4280805302fe2df42438576990b30fc2c4858b20e6275429184cb246a36e2632cc3f118a))) (q (q (ReplayFast.packedGroup 6 0xc6e00085890b16010c2028a0a80c3016406c801701a6353c6168d5927d20eac6b680671aca16bc31286a30b1635540308d61067a2ad418d8d6304c65232202c5931aad018602c80d9002e034c6a78c2d1ab24fa41d58d6d00ce35942d78001044e355c2c985890b1606245ce4059802e03840678059193608ac0288099185a38dc6fc8061093e101424d837f1c89127e1148de50ece4fec6d1440581c201646dc8017193630b46fc822b1c6e033c31286a31ba20cf42028c331c89101604c840480c3038402c8001002e08a46f2849f0b26398464d8c2d1bf2014401f8099212e03cc11580610b161ea43d78787094236e499782e91136386a250ce37007e151a24fc0e1002e08a402c8de5193630b46fc8051007e026484b80f3045638dc030849f1c8a12843d487af0f0e14146dc85479876368c159811a8a0b0184175932e8943065c03181a8893f005c02c8c9b0132033c202c2631929016600b8bdd01a6016424f84051b02000400b83ab1b1608a46bb85931af216bc25081f904521a8c348822b253512866c38d8b0b12162c6be86e91a71127e0698059080a360400080170756362c2c482291aee164c01f80cf0b16104c24f8d7317ba35e42d78a0d02ee35f41748c62893f104c24f800101a601642028d810726005c1d58d8b045235dc2c9803f019e014c0ae8177011635f40f68d790b5e071c3fc9543086212aa0e3c19700ca018c3dd87b1109e071ca1282fb0bd1127e00080d300b210146c08393002e0eac6c582291aee164c01f8065019e119c24f80530942104ca1f815d0996022c1d981ed0fe235e43fe91ae8943016400b822901a635dc20284671b0200041d58d8b09422ef46bc91af0ffe13e63d594dc8943034c02c8d870002005c1d58d8b0b1208a46bb85931afa1ba4594449f88ce034c6c08001002e0eac6c585930d2e1a842c48d73093e104c6c385290a0e2bfa24fc0d31ae6000400b83ab1b16164c2c4858b093e361c9de85071a1a16bc5ee8d78893f034c6b980010b26005c03180cf0b12162c5ee8d79235e16bc4028a0d0f7605dc9678d7c880b11e4250406788f6128202cd4db00a200fc04c9097002e30b41d5822900b2033c351806708fa03241228895093e12849a580f30002162c6d68daf1b6236dc5ec819707264cdc55a84050f6912862c5858d2791127e00b809900ce014401f909701e630b41d5822900c236fc6ff8deb187636a424f811b0f0e1ebc946449f9b5208a46f582b3045638fa24dc18704c60312202c001007a16242c581970b261d540b48d20875710545d54067802e0264028803f212e08a407993ef00cd0ab61c983d280cf005c616806100c6033c6f48dfd032e11f4064824504c6392417580478f7204ca00bc0df01c22fa46548e0501324fbc7034001987e011c0008ca9174e019a000c017029a00e40238c3f000225e420782ad0f1e4edc7388e2902c62ef42aa8dfd0a022fcc44883f71b7a2e4c72b42c583ce07a40f182c51c010ab661f80011712132c00b8783288625e45c684f90862097c97482ad080a0eac6de4405987e00044bc8dd4855b30fc00089791ad5097e8868783170202c2033c04701c2037c7024047808e30fc0008979171a13e42188b890996005c6b580d9055a395c12f80671ba90ab661f800112f2011c6b58613171a13e431184610862162c8328c7d08ce4b346c4425f987e00044bc80471ad603642078b8d09f22eac7388017029a00e421883f704be3624a558771221a4c045f981e91bfa2ef4711425f987e00044bc840f008e2eac7388d6b002e2e24265804500a230b45be8dfd13ce36f2090c0d900cf510c9389464808f08ac023405781ea4182023c0eb045230fc5d38001081e011400b80672b8205dc311861b00ae121c02a804700a6326c0a68c3f00022e3434886a305ba25e42c58e570242379471b8db9056641d44b883d112d1048661f80011712132c4bc83f31bd236f46fe81d718d1019e00b814d187e00045c68229192e2e242658979055a04843c380670326097c6f48e2303c24c6472b804f077b0fcc866425f987e00045d389791cbd04661fb90cc80cf30fc0008b890996005c0a68229171a0ab40908785174e4ccc70d83891c6d005e61f8001171a25e46d34001987e00042088bab187e231400084110b1216341e184550c4a184c9d788028003097c00080171cda07745de8dfa802f000412f83bd0002005c0ee811904be30fc4628bcd080a37e42be8066880b2ef412f42c58c4a184c6ed82c513dd019e03380631b2a35646ec89ef054e126a00bc1190002019c031825f187e23145e693db1b52005c4f782a7080a35b424dd2e1293506060738180880b097c00083bd802e08a45de8dee8233000412f93df002f2ef46ec400184be30fc4628bcd1c1216242c680011cb6005c27793e102be35a496c8dd3293e36746dd4017800230fc4628bcd27f2369472d80e1023200e47368e5526021e9400b81948233005c61f88c5179a000472d80e104be0bd470485890b161634832840513aa119c1e184ef086211549fc849b118620744818764802f000461f88c5179a38242c4858b023235a400b907313aa148c26584ef1b7648d49ea401784be0bd408c88c3000235a461f88c5179a396c0708e09107a395400b8431093e52bc1de8dd3293e51946dd87710eca) (ReplayFast.packedGroup 6 0x2cd432584952a4227b425f912910a621444228fff22d21a0486344df8086011426f86f11425137e021804509be1bc44ff44df8086011426f86f18d8a483226fc4df02a203fc4d88a0f0c9618cc2d9c495215219b226fc15101fe1c9c03b8043008a01f42e594e7136227fc50784b1092a263c509807900f61d3c18a83011f510e661af8301071d054607f87270b661d2c07f85b30086405403c804500f605441cc84df1432265c18a8bd089bf03fc0a883990086405426f86f10086405424c46f18d5603fc36686f10c6a48fc3f6835f13091bc607f89c50fda18c450744df8732172c021901509322d7426f89e5141e4964316c5d31415137e2e585db0b9e27a492c8b2e893327dc2ed89f48733172c2d98043202a284c51686b307322f84511925913da402c4fc43998b6628b402190151426272c31a87ed13f1054648c89130b6624841bd80ff82a203fc24c89b90de228bc2d98043202a286c356807b00fa17d45158a2f146218b402080430e8e3bd47a79225115a218426f83988a0b01e4020804500fa14122d9c0790082011403e86c10ac2141224cc15101fe28ac03d807d0b6612842fa8a2f0c5a12641538a2f00f20104021807b13320c4c17d8f411dc63ecc15995b31f2912660a880ff09311bc60a880ff0de228ba2d9c5b302a203fc5158a2f14621aac3169181115a21841cc86f18da626621ccc97f01f2010402286eb0dda14ac17a84fb0d4a0e622d9c15101fe28ac5178a310d5618b48c088ad10c216ca316c07900ee010c022807b00fa172c2ed94e7143916ce0a880ff145e285c4cc450589ee4d8427e44998a0a25fa07fc0ff0ae6232a1cbc0790082011403e868d104103fe03c80410086011403e883f0de220ec25f855509ee03fc4f689cb13f2569c42588b123e6284c80a856881ff20fc37886ab107612fc0218397138226f44df917d135a405407f4397907e1bc4355883b097e010c1cb89e313e612648be9015135d0e5e41f86f1072e20ec25980450d56010c07f94e70b52172c3168705237616cc4fb483b872e20fc37880790082011403e84fb0a5615542b8893f126624e435588a912790e5e41f86f10d521b144278571093203fc4f689cb14260e5c4fc449993c627cc4e089ff072f12e45ed40ff909e15c407f89c513ca14cc4548a0e81ff1bd42c091f3115a229c4188861217e20ec4de89bf0a661b4425c82c9255e21ec28586ef111a17842e78397028e03fc24c483ba3e622bc439863529e620ec4fb484f927e24cc49c893b0c6a47cc457887329e624f241fc8cb0cca01e4020801b0042011403e85710aaa13dc2b0842f249114ee00e801b003e00845018b35139227a45078a1f0a6614ea378c02100fa250450489cd145a15c41f289f10a661b444fd95a7108e20c443092af07a2289ca8889970b960c04378483d8c5a18d431895bb141d20ee9c789e8905318c438548218d321b8c2aa84fa903b20744bb82f713292076180830712c5201635284fc8f5f0d1461246e78d1a1a6427e458d8d6a18c460c41518dce05442c64789860e3b820a8c6e702a2007400d817882a31b9c03c802100fa05443c489db0aae274449b857106e2273c87885730a66275c1f4882113751e263c48b1f022e1e2603c802100fa155c3d788050f1214041f2881d0412261441489910dc2530c49748298a6e208240ec537103a2602410c3d11fcd207603c807b10391e263c489a10ae224c23c4c2090f1120163d7853700f201ec4028981103b0c541808fac900b08242b9892e8f5f19944d389950f5e15b44f689f9103a28b435a95568f5f20844e5807700fa14b459a84af09263fba0a8c6e702a21ebc4d38995140a201450286650ea22074410c9ed0ae224fa40ec4a114260a5437d84b50dbe14b441489b5084a4922402c9cb00f201dc03e8557095e2cd42498357100a0dc449f4805808201147e38fc909a63ba23d7c6e702a21ebc4d2820913251ebe3738151022e1b9c0a8807b00fa1ebc456958b100a17d42c887b4900b1b9c0a887af115a562c03c807d0aae14dc3da85db100a3fd2403c997041226a2402c7510e2e127a3d7c15110c21ebc2ed91fb0f6b1ed410487b9934612844d447b5931e12844cb47af8d5e44bc16486d30f13262c2b8892e82a305441b8893682a3267c122898913b601e4020804300f61b4c180829506ae0c5479f8edd1e461ebc4ef83452aa61aac92581510f9e226496b82ef0f12075c41f47af93b601ec03e84a113b2274c2fa85db1f3d1b9e2f4836d042a1ebc38187b523f61b9a3dac75124e91ebe49087a9869e127a373c66500f201dc03d807d21e240d4373827c89a3225c26887688f4b1aac9ca477f932e25f417d8a2c8dcf007491c45e993c2266451785052a4d16364cc89e1145e08244d54547811e034462895d28a0b28bc4cc82e1181e0a6c4d544df85621bb2250c6bf29ed127e105864327e5126e1c9806d2892201c26592db07a5101607c830e8757035ca524067825e03e4a2940658dfa1c041a9406189be13b4353405996ca2bb200bc065019e000406c80d3002e01649f48d4f075630b46b68d5900ce35941c985af00c2354ca6d8d5501fa10141eb9323279510160338d650a0e35a423e8b78863751fc448406181b2016400b93e9075635b40698d4f185a35640338d650b5e0c6c0288b7d00c1)) (q (ReplayFast.packedGroup 6 0x761a8801c89430d5c412442d83961f2a1cbc6430e3900762d284a101fe007c03d807d0396170c00e40218406195200ec34f00f601e418b8505003a0e5c40e8020872f269459a899304122762010c07d094201ec2f88021085a3eca010c0ff12ba269c9cf8976803b1a0438c871b0a0a03fc03b807b051a01f425085f1003e0d3c00e82a5039601e418b85a50dfa00fc010804322e60e5c2588ebf047a1a9c3108629096612fc3a292eb1156121c29d881d1f6610b45098be1144510b6216862c8d031aa4282807b00f20c5c250807d0aae244c03e807b0be220747d9868919f5141607f807b069e01e418b807d0e2e1c4428285570d022074344895113b625ac14289d88b87197437085f50b851aa636085048b4b0924494449f838216d2216c5db0b9e287a16ac62f0b2654d2124c913085a03fc03b807b051a169424f82490086545c16a909b0f710b5624f842d2a2e1694250828505aa25b2216c49f0d5210b44ca46a98b4a03fc03b807b051a010c354909b134d1aa624f85a511721f64a1882d512ed16961248a29093e0a041248a2d049228a424f85a514321d1c9b345a5849228a424f8043008a18fc90785a90b4a25f435485cb26a2265a3a3c369132d1c1e1498c928d0301ec03c8317008201144d389650f12267a24fc0ff00f201dc03d807d11a510d602180452b050f8e3228631007e010c02282392ac209fc22f8489297a4892124c707049210d424f83e301fe1a044a4894706ca39ca340c8df049210d424f86808e0f19bc21a449f8d521ad4359849f13a51a061f183691ce519be07f8077007e010c03d8645041e0a3411e4435886a0d841f186810cde260c4ca955f2a7d19be124866f1ce60f8a340c2490cde0f8c32591f7131119be35586b513b510d61f180ff129609244a8953f114e3ffc85d8946849310d412488a71ffe0f8c33790c6886b09244538fff085a09244538fff07c64db44ca424984920f8c91291f30d56010c4da9015142509260228249115e48848c081510ca2483c509424980ee01f41f18431096200fc34084950e061c9c3a38e97008a3f7421a80431e96398c32587070c621bdc07f887310f219b433885cb0b26539c509895704920f6a383c4950c6222f445c88730eb219c4385827f06825572340cb1f01fe25541f186ab244a229c7ff842d13190f8e59a86ab0d9a03fc4ad865907c642148c0466f81fe1b344ae43e38cde0f8c02189d9136625d480a8645141e18d438386810d9a2cd2383c0ff12b60da44c946818d6e03fc4ad865924a647744d28341041e4fca337c0ff00ee01ec4d9828d07c627640219015141e1acc07c883d01fe256c01f82390a1a0d0440b89a48ca31aac35b897687c70f8c46f45f983822d221f1c3e311fa0d7c36c86b500f201dc03d807d0bf20a4446b43e387c616cc47343e38d6a0f8a26fd0c720fe4892268c8bd10e6302224fc043008a18f42d443e38db20d149c343998c9619ba189c60522d10aae0258c6882a31acc8c040ff82a203fc18983e30e061c9c03c804500f61d2424f82ab0c8a18fc4d98a0f075a0c544c983011f490aae24f80ff0e4e0c4c3818749041605441f186ab0d9a1bdc01f8043047a4fcc13f83410556283c8a088b30eba0e644c942ab80f20104021804500f6169490785cb062e25d41838ee50dda389c7d28f430556134224fc20b01fe0c4c1f186ab0d9a00fc02180450c9618c424f823d27e609fc1a0870d23ba22bc439866f0b96176c2d2835f131d127e07f831307c61aac322863f199e054407f8313136254fc4538fff2176263a0a8c3e30626054407f8043008a27641bd85cb0bb656344e943e3862605444ed86b5007e010c1058b350c620f8ca9f8707136a0d049d243e3966a03fc4538fff21762652189c91907c61ea40a883e30626127c26f88e701fe0014a8c898889bf128407f803f008625b44b3820b0c8a08f43d4897504fe12644b2449f87c60b561a882d487c70c4c07f803f0086011451689b704164e94322823d145209fc1f1897d241e0d2c50c89a909330d6c9b343e381fe00fc1058313136e1914021823d1452192c13f93a5068240044cb43819ffe2d32189c31307c612841c08a130f521ed21c0c0ff007e010c1c0899504162cd424f8643047a0d44325834104fe40044bb438187c603fc24c86b90702264a24cc2092ab61ea44d243e38942054407f8c4313b6274c4c486ad000a267c2d9896b05f60d7ca8289d8862705444ef8a2d086201e403d88070b660c4c3bf815100f201f42ab856b0d11054634083e302a2260c07f8005133a16cc4b382fb09be1ab466389b287c71a0426f859107c61264328474b85f60a4415b465189be16440a880ff0e4e01dc03d807d0bea12c43a7803f008a3a6c7f084371fe516ce14d82e087c7137c34080ff0b660f8c2958bef14050f8e35680ff008201143a589c1104246045ae88a713c63ffc25f84fb0d1a0f8c50090b30ca226321f1c079003a0f8c2b791cc904303fc0208045083a1b3450486c109f612cc2ac884b117e1cb41af898c8e970104022841d0cae4294a908a0913c61b048a346f1a01e40645a645b381fe137c34089130c6e192c2ed85b28d03137c0a880ff0e4e2c7c34089b50b2201dc021804500f601f459a85f509621d1c24a88771fe51a060a889b501fe2c7c36089f9083a) (q (ReplayFast.packedGroup 6 0x5b205ed1df117d011e97e88be802b22fc396872f1096498a008c039029a037c3ab400f83b200543bc80bd001e0044023495b82c213aca3349598db222fc42586f7096e156430186072112577c45c48bf917e2e149368b3492af101c23d94c692ab56543bb48b38346201a3aec203068a193c1408631245e1f744578b450cfa1c3212bc359068a095a33cc537240116e62b48e5c88d3406ca3043298b7240da12bc67904061bd4318864f05021c2c45788a711661f04439887920461d7412c82572b7a54d4194838f01ae11a40ee922292a31be4ab8494d806e00ec01e80391da63a0422a8ed08fab00dc01d803d1e9208a474944d58c7e083c1a59549036a1354a9d4003801e000c06b87d4929703f40b5494984a213124a3c1d103a6022401983e6928b1b6c1e88653083e12e4876846c8037006c5b4494380362eb24a0c01b128524fe00d8c1e927b006c935433b80360cea49dc01b298124e600d94cc82ef006c0bb49378036489a054c01b015124ce00d91ee9263006c93e44c78036131a497c01b2139229600d88a49253006c8ac4921803643ca215c01b0855246e00d90a29233006c85a491380364132481c01b20a123f600d9040806b006c01a408b8036022a473cb9706d20d9c61342ff8d420bfc0004821942e208444b472b8dfe1caa46fc27b286d234e2c086bb0522222a38fd4150e3d234600d841321d10f260a481328367022422681b30791232e1af95d8877b013c1de46878df21a1a12fc0d904bd019e0b0806682af013c0ab44cd807613320d3c62f034d128e35684a2918b045c62045998da61662461c6b5183120fe359883e91571c0490143ab80920eaa3b1c6350ec51bce30f86f28f6b1ab43da411b828a046a44dc0f728050ab61f882ac807f102401f44c581a6505a1eec4c507b9225606895d290ef03e48fe42d781f20b5a16ec0f905b90b6607c82d890e303e48da486b8d62573a427c0a7207120fe37a91e0907b187c902483b8c7e504a415c29321ed2096356882a90431ac49b9481d8d564a9240bc6b124a9201e35693628f731b34a8147b58d9a54123d4c6ad2a191e2601e94488eff0154a04474781f24de2382c6332af5046e07a811a8d53166c2dd915a8b3703e42cd43bd81c20ef2344c43708591a061c18f968cdf0d3c26446558dca566a2f6d16b22ee17b216dc0f905b5194628b921e8c5b4454617462981f213c4813414182b604ec0a08525021917c607484ae8bd3006ca10406182c201840334007806e001a1e9c0d31939004e3bd8801017e004c1e945cd87260fc41d945b382be471a2d8c3f9007a03840a987608b4b00dc06887568a7713ac0b08c5e8a0b03640708e9688df0f449574083810602042f9443d8da219341e885d30b6221ac23644358186199c1b591b6885b0364a3243e987f210047eb43e38c5e1b44299938c85c31b44299897a84a7193443987d7091a4282124c8610fa21b4c17d8a1705de172c93c41cd892a45ac85f88510f850706016803102f105f61c695b481ff0fec1d7407d814205e203dc17d235501e601d927680ef052c09a4045892a123463d40438036014c891403f8a36231c01883e8803b0b9ca00401b81fe234400d803f11cd006e00e801b068a0d6402186ab05c20a3ca758b448087011400d920f14260074a808994807f16cc00d401f85023e1a00ec01b003a01149078a29003a03fc4af8281003a286407f807700f601f42fa828d003a265c03d80ff003e072c4af824914621f2c51385cd03823d4a00dc01d01fe007c03d85a50036010c2e5803f145226dc21a8a190b9a10b4513403f81fe006c29d8505007e252c4d989ad25f618c445788732b7a124c4d740438036010c01f89b28087010c00d8505003a01e44db803f81fe01dc03d828d003a19bc01f4079abea4bea021c0ff003614ec282801d12be256c4a6894b0d6e1934337835307c501063088744803714ec07f801b129a271c327801d139a18e428292fb050222bc4398671092a270200dc5a5008203fc00d895b091a193400e895f0c72141400f807b008622bc439866d0b9610b2021c63925f1010607f801b12b612343268959003a03fc4af8b5b12b9006e489807700fa14ec21884ab0b4a006c07f80c9003a007c021807b091a07340208de31bce3a9c4a080791e8e50bc79c828d049e3cea03cc63304a2094c21e8c8f10f9010603c80ff00ee010403d828d05023b6203cc50501fe01dc03d82b100f20a341408f6880f301e403d8316839b18cc28286f50d6e1c1424686330cb6106c03b807d0a7610c425585a5003603fc064801f00f622bc45387d710e619c433685cb0bd211bc6c183cb191e544412381cd1d5917a6246863301fe007c03d824b049e323c0e58df68b8718a422f453b8a7616961248a2b003a28c407f89610a0a4bec4578873272e172c02180450b4a286ca7385e88b4b092407f8961003a28c497d88af10e64e5c2ed8a2e8a7703fc29d85c312b914ee29d82810b49170e28286b10b4a14ec00e80ff003e01ec140830712be4bec45688612b0a25640e589472b221f2a2d2c573127914ee03d8079062e03fc03b828d003a20743a88f708a0b007407f8043008a25f44a289750c62193c140896312ee194440e86d32a2a4e2c4b685cb2b1900fe1a9955c803b007407f8077007e010c03d828d0471) (ReplayFast.packedGroup 6 0x26ea4e0c6130c46117a4ddc46b294203769a082ac816303743ab87650eea1dc4a30848b016104a62778128922b24544dd81e703b23d6a4ddc9151ea207747b7491583b607a40f28f529223066c83148b3a6161732421c1e92b510f66283942d26460f6241dd231006902f625b80bc8ff72cd424a849319450c0e372852885e30c0c178814b0ddd003e127800e8ed757ac057475f9fe23a6421b8fde8e633acc2358f828dbb07840f28f3c837f2a7c0df8ae1166a0eec607857314950bce0028b38837f099c1798af30ac20eec5668b1d09162c4454f837d037e2ce459a8327160615c452543278a66210cad341bf8916107448889150d4a1a6c14786d9000a43bc45f95ed0cae1cc44658327117643ac807952101a6024c0b384bb0fa2300c29583f502aa150c0df8b0285e70eec36e8a9e837f0f2c41b85290ffa1dd43a9813107ae505c0df82f28dbb082459a468ba49a068c34588e3153e06d454d8aa115321ab42ed862f0b2e1fec4408d0b2a6a2a4452a893b0bfd1ae637d820311651a2e3af8b3d036a0eec0d18b3504ce247437d829d053e1a6c1478b290c5e1a2c567891b0ac22bd458984b70d721b74598865d135e06c2345c68b10761dac4dbc849162645ac4a8ca4d0ae22c12459c64f2a3e56f241dc64304ee2c7c48e869f0d460eec1be829d053e0a6c101831f14d61994924891b08562b3c25389831a3a1cf4796468b877609dc58f891d05820df414e829f0d16080c53586652492246c2158acf094e260c39e8fb48d1716041dd82670df60a3c86f87dd0fbe439c425876b159e158457a8b13096e1ae489f868b149a2b8c36f856f16091dae4398b350c5e16043218b1f123a0a7414f86a30d3e1254ade8a6b04161994589862b12a210ac3268ae28ebf190c16086950e4a0eec3af856110761b4c0d1876b159a0c0440381b5159120ee36981a3163a0c0440381b516311dae1dd8c0f0da6068c14781b50ed616043568301100e292c58891b30ae22c0a3b5cb0d164e291c0e6857115fd1d7e10486d303462bcc1808807036a2bba1ddc29b156e0a6c5588a8d15721d7c55d88e9136e2a9c41d8aaf083a22cc3d48ab3092a18cc1a8805f241e172c1d383bb087224e44078211110e4d9413f876a9167107424a863306021b4c44f880d10e6564c21c95bd06a2190c05683a714ae483c1058ab31166090241dcaa7092a18cc5558c152306227c55988732b7a0d4441d820b14ad26e69928abc936f0a6c5468ab90ebe2aec1be82a7051e099c55886d30ac22aac5578c1528361abc25b86f91132225c445884510461f3430384d70b3221ec6394859876e00d23afc29b06fa2a343af8abd10b222e43ac88bb10c247cc559805f0b962ae435594ee907f09141b9475f85362ac414d8aaf0ebe0a7441f8aa9136e569c5568571147126de52b8a8d1092212c43688b123e62acc02f85cb21ba2ad4a708ab907962adc35589ca907f0a6c992475f85362abc546828f0cca26dc2b9857115522ab4558841f0dbe12e443d883f10922acc406829b11d2483c31f81b5074e27045538639279d0df614d89bb156e2a344dc835f157a15cc2b88aa9155e2ab4558849309720df455d89c3157245b4555437d89261934318937f22ca0df43af49c393760a6c4dc8a8d06be2af455785731552107c55b8ab1092615c45568ab907c6073421e8ab3154e2ad431d922d0582270a4ddc9bb137f0d5c55049bb937626e434d8571137e0d5c4e249bf8d3626e44dd89c9298615c43a88357137e2a5454f8a99152e0b040e6922d151d272e249864d083e11b486d922493930d5c1ac8a54938b15cc5488aa1152a2a4c54f89c5237a2a724e3c65326f527162b98a910cba57e454b49c3870e197414e86950b5227048ec94e093830a7414f86a30d3e1a5448d93a70c56085c49c49bf8ae62a445508a9f0ae22a5c54a8a9907c6073454d9015151d25165488a99153e2a5454b8a9d092625122f6ca6114c6296452d8a5f0bda299a4ddc357137526f620684b093770d6c55249b9936e0d5c51b49b7853628e24dac4b9233a569a4a1c943115526ce3198873101a10e4960866c9363246c846456381f2158a4d7c661249126b637c8495083a19c443f884518260c4200dc051003526ae206931a8a8b03f41ff8bb5283615124d4c6230c36121a4d3c45525a52696076840d28d1268e0aa911293430f141e184cb086204824cfc0e900a2058c2f446798d5e19e24cec14702aa142a4ccc6df1549265e33395d4931f00ac4c74995833e073a4c9c0e7011526467d6857d1f51263e01482a4931b01540f8808a866f3ee419b8fbe931740845c24989a2ea15924c2cbe5091a2f4a4c1c49509162b824c0cb1d158e123456d436986d2295a022c04518ea124c638497f9e423cd43358f36801300240d0497d8db20bba018c03100660a924bcd45528b205e24bbc089010a153a135c26b229e18aa4bac0f905360d34a5b49718bfa19ec2ac496d8d9a579a363c4b70d8d0ce6151816f067125ae3578b5e92d31ab43fd88610b2e1bb40d182f505ad0bee17d86d30ddd1dae31984950ce91b762c08be10dba1daa465c41d1195259e0fb81fd05b52596319849526b9258e31c937d22d525861058ca092bf0b5c14e81ca878311341e0454582961514890807692bb0374a32460f8b060f44307472d81fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x84437f87390c56190c3a842398e7a2774010823923a615540b187510ac2237c5b58bbf0ae622a211cd3130471111e2b087508473008411c873513ba136c27286ff088e1d445d08ebf0e26082c353868b0481111e01087390e6a138c26d84e50dfe2864ab0875124922e8211cc73513ba008427184db09ca1bfc22382390d4e17542908751262a1a2c2c749dd930e0082452c353114a423249dc93912420d4a392c93b174d0bfe03082c3174d08860fd89928043088433180210e4a1a44309862300024c6417f83a7188a30e2392c27b0cc61bfc3a886c10c861c9404e8225209e02e2010c2210ae61cf437f87510d8256dc75f82670c861c941a089df13ba10945ce934308c6104c5b483bf206254442f28b630041277e0b18d010aa9277611085731353293451d8a43148a25860e68a40928b4c644d448a994761254522489385b638741a9488f82260cbc68e422184423ff43a8445788ae2e2c5cb8457171627c44548c6a8d771f2c1f28033039518965df8b5b128916764478cd3111e123465944478c26189411f43c386de05ca1d0ca490ba629321cdd4b30171088637f8735044213b40b095d1024e30f4084422184f62de439c873d09961bfc5af8221045608dc1128231013a02e480a84470e660e7c5d683e907361d443608267061e2ef45c489dc8737088411b8b5f0e721cd41cd8750873f474c1cf439b8d8256dc5e5422196be09ec5bc87390e6a1d4436095b70c862f0c5e5822123a615541d080852a2247442e4839b112616744b0439b84421cd439c87510d82474c1d085c923a215540b18b5f2b6e190c5e58bc304f6099c5bc84cb044e2e84130901513fe455c5268a35177e0c1c4f442218e6a1ce45af87510d8256dc3218bcb17861bfc98983c32316421c8bf82210c5615dc1cd915687871cd439c8b5f0ea21b04adb864317962f0c13d826716f21bfc1e18893081e13742aa808525ce1aec8ab85769127190c3608b5f0e721bfc22e84fd098215dc8ab8bb70d77190c35d823d2492084406443c38ea21b04adb86431786099c113821d0aee2e8498987350e722d7c5e5827b16f21cf4295915704c203044ef840f2b820f0c1db8bbd128a2d6c5e682f70602224a5e6ce8d1e4a268477149df900a277c27e4bcb8dfe48ea5e1c6c116be1cd437f815d021d2efe4c0898309262afa5ded3bb208d258631f8961047900865198a391492008451b4bb7844255d43154bad88120faa119c22104652eae26e845c974f05848ca4ba1a4de0cac2aa44cd856213324fcc4470dcd16f65b189f88b47089422385a2873f1bfc3e59511073e16f25cfc38d070a3e625cec64508c12e5e35986b7184125ee31786ad21a625ea5c9c6c52669224e58f8493180908d611a94a890bb206415246bb8c2e56622cac6bb0b2a224c42e47fb8ff62c7a5c6c03512320e925c5c4570bb6174c31886ab1a1a34849c78cd896d72dac7cc837f1f252e267b6866b16c5092e125854694530574932414f829e4ca2513ca29144d2e0631892f71701115e6a084571a752e0635b870c96fb013c02680491d55175620b90ca8b1f51dc973858e87d317541f48fe307e23f6a5b5c38307123ed24f1c04f13c52da6289827b20892c3e5008b6a8f8b2c3c24987c496c70e141c68f9e8e67105c2fa9031010a17721e1c3a700021bfca2783c30e6618aa518c3350d4d17965188b9f0ba62e722eec40922dd0fa61f983e88bab17742f285d51a712d7e34882fe93bb3e147f18eef1e66037c4ee804f144b05345124b5b96b63e6478882e91ec12d6e5ad8f0905ca3c025adc2e705d63d5a5abc2e705d63d62533cba1173e2d5c5ce4a5ba7ea15cc9ec4a318bb62e2a402c695100928be29082de9437012c50d4a1f943e3e4c1c58f68945b17cc2f581f72b8928760258a1c93e7037c4f94a2b8cca4682514c38d070a3b724fbc14d13ed289e76b83831da9168e1d38001046208dc11285a3289e18aa511c32d0d4d1cce39984dc94230ff42c98a11016527760f381df03ca27747a04a058502151a2c7c58f0d4d27764ee8914855703842008a0505561e0ca218ef6944303d499c4a1f87120e347b9439f873e0f921e1c03107852876027804d1dfd286e02680491d3d286695d81f3176e51da50bc05503da022a50ac21506da09f2508ca110ee1284e0bf852894231fd41da4a0f80724faa4f8c9f1163d28367088e0d0d4d177e1fc83b283df058c0f783148baf179c2ef85d71a71282e74b946d1d81264e028899294133c8474486891f01281601c840105562fcc77e4a0394063fcc1fb8fe4940710041f98fea940312542498b6293ff036407080d31cf927f67b483831eed27ee77c8f1b1d46528478b49f99ede0e0c7be49f782a6051c76449f580a2039404549f381a6038475849f18ba6304233ac0d901a639ea339c6750bee19ca4f7c6310d562f7a4f6c6150c4e11824f4cedf1d163ad44ed8f0893cf09fc1c58ffa93cb0e347d44985979626145e749e380923a824f0cc5128c10e868ec83e5074213f24efc0510192563c48c49db811e1daa4eccef513a23c7a4ebc38b1f890466027811884db09b497249d581da12c2006c14d288628943c3800d0fee0eba4e9c04b00720aac3ab84cb0f1a306c2a749d18aaa155c28089cf89962736448927f25d1272e2049480938b00f48e149c38a02) (ReplayFast.packedGroup 6 0x237c45289a921e24c542b981830382533c4eb86190bda2efc00f49d793ca2e824d4c569174e05d2452d315261222924d0ce991e3a3bcc501923492ff1d0451848a580421534452806100424c5413d8929065e0db414689a892533ec41c18fd2914b15a4272901c907b1a9c26d8a6c8d4705c415080348d431adc9c74691949a28fc51b8209147118668788a2a8bbb19ac7ee43c588ba19048df8461084e0f122c6ca4f148628fc2c68a3c8a0b3a6c77a89a11e6d0186030854c890f1914112862a86e72f347c742ab8ace2d8a0cec3831ee1030662284eb08b901860ce80c10aee198c37f82ab0e822d2c1b98161188a13ac27684e70bba0184309934508b90dce5a5819d018215dc21286630dfe0dcc2098b690aaa057424384511d76114c5af88050a0a130c08a448786e6104c0ce80c10aee11f437f82ab0e822d2c2aa815d0c32121c0109173202e1c9230cc6910d461a844944487833a03042bb86ff12fe0dcc209855502c606740608577262a1094331802122e6229451a8a4f06923fea1b9d31505560674060857700421bfc41e8985128a121c4bf819d018215dc212866300420aac98a8985128a1d041b980c1033a15dc01086188e4b1c945238635149d0dce37f84db10ee4c341b949858dfe4d1452d82631309121e0ce80c10aee10943318487079600848b98a4d146a290c5208a4f148a4bec8dc92ae92ff4d0c5d046198c322e5a41ec0c1033a1b9e2bb842505ad1416988809d041a2e3216bc645173a138c22f42ab833a0304010917321e24c4c8bf852b14ce18bc3924275aa6e1b9c3a240c1855603041b88ba081830aac0608ebd262a15cc0ce802122e614ac878931322fe09d40b084eb09ce54dc22e87450d3608a418a82d70923115c7ea83831f6509d60ce802121e24c4c8bf82ab01824c542b99173099610c437f852b17421414332820b0d3612444f1827489231a5c99e89f885573af401082ab02c2139c41e42ab80424c5475e8985018215cc0ce84cb0dfe25fc3a0874303160dc415591d313ba124439990150c7a4b943798235846a117a155d31526260744155497f8182067401090f1262645fc449cbbd13ae3e3a060cebd033a030427584e708ba08ac0608ebd09ce00840b0883da8f22d8a060d315033a00848b9883d0d3603045d0927506a6089c98482da84eb115c0f7ce9b1dea048479b40c1833a20f43708573175a1d0439f86990d362d2c98a802122e625fc8d081890182045442c821304ea40dc0f7889292ff20f43708741262a074401093131d7a25fc0ce917f0ae62eb426584311406287452d823302422ef477a4a1da62625fc98a84cb031e27cc5be815d062a2454513483d9d7a2d2c98a8573004206748b986ff298614140c6836f17420d4c4c292ad01f2405c3998491175a0744a84891910b20a7c35345bdabba20f2282c19d004243c4989917f0ae62eb43a294c31d7a4c548b984311742280c4bf85bd161e050c0ae8163031e296c0e885050466287448a8006961f03e430d86ff0aaa103c2328a5b161d16f698993150a56451422b85bc979f3c7c783866b1e352f367aa85af1f052f2e106823c94db184453642ab97962f347c78edb1eaa05340ee82aa979b19ac4eb414980e62162007cf871ece3ea478d8ec101aa05240074bcb9f7e0e2c7c34bc385ee44aa4f3c9e71ff60e247b849a993ce3e320cec9a911be0674010857317862e84a61868d0fba497c2b44bc3a62a15cc46f819d177e4c2450f4bab8bca3fe25c4c4ed05fd189690685ea84673a2474d866b1d2d087634b8c60833b26a41198b891756008446f8573033a08740c6818921e22f9c01090f1262a14ac1a891450c4906769db822d0339087698a8ba1045a0874332837104fa0e7c0c781cf02ba537a119c2331351217652388a9149a176c7f9423397122eac38d854d00424c5446f898509c615cc0ce918b046606348788bc2846700845c4931511be26145d5871b179606762b9854d09c6136c27286ff0e664c4c2d490f10cba1b8481f8563033a0dbc42e8232979715cc5c48bab0a9a237c271918b262a2efc5e5818f13e2057418a4bcb977e4c541b88491177a17b41408f8497872efc5dbcbbd1fe52e2e5c58eda944f28945134bab8ad22e262a68021173e2e2401088df174f15cc3ee4b9f8d820e5a5cbc73316c52e2e77a866b1de12e265268a43147629048be8a4e96eb22a47f84b639fe23e343358ff896b72dc47c749e58cca492212cc28104b126162c58589278a2e1a3eecbbf1fe11f164f28f868d0b0e347724595a26641ea1cac985008a080c1ca4433944a3b6a1cac985008a1f142ce8b450df618bc3ee85950d0a0fe4219839523852c3e087818e93832c3c27284db09c627043534b0f96be2eaa392ca470e4a28662ed8a4c8e4b29345228a410f4a293a030c945090e1c940304619884a43022c7c1490b1d170e30c85c293fb11740168429241127c65cf89fc93d310a405549e3a6120b624efc1fd261127768ec83bf23a1188e5278a45147a293451d86ab23ad184e309862308b5216648d8859171920ee9d5833910750f0e37f8113078648ea389c93905b11aee5008b0f091a2dd22c7c2e9001d125e02589e2804300842a64491a3a61aeca884447845a41a211cc5630b1d027e248849716e900860108447187a08e413d80b9013e)) (q (ReplayFast.packedGroup 6 0x1a767c38f8f01c2100403c85a384623cf22d0c5a10b4613b434e8f208e671e843d1878d221a513409a45a39df203042d145a19d0a3a24743814701fa4f2c3c9877b05060a047418e9b13a613141fb8e7f0b423a5234ec14705060a0479b8ecf13a6151c1fb8ea50b423cba2d1c42d0eda1dd43b880371e3e3c1c0f3930105023c5c44a8ea30b4311ec33044ed828e118e07e813508b752743c7445381fa4f2a0cfc19f20cd04be402812e874311f4330412f8a2e04ba15dc4670862132c280917f24b2179442741a1a2e6068422e412f85760e842298b7508c6114c1d0812f09d613b422d412f825e058434e412fa2e64624097446388a6118c15d83a116e9118e23184bf0b460e8422985a116c61c4e92b88e50bd5168623184bf0b460e8415d845316c61ccc2bd44638742114c23182ab11ba520a231d1bf22e61c4a229c3a1111e114ca1b80812542311a229c88f082605842ab84ed09d60aec1d088df094a118c22989150b4249645d5491587362634857446389d6118a46fc88f082605842ab84eb262e118e23185151711223e46f84bf07420aec44785a311ce152c2098a4714322762447c41313aa50dc074888e91cf17ac92b930511cb07c485748df8742104c2ab88dd82c6311a1d0c3a1100b0aec2c585890bd6179473843a1900a12fc3a786e30dfe0e82402c74f057613a231dcb1f022e2dfa274ca4d1486291451f8a6f11b90e8615d83a10c761cac17f8805074e13a446ec56d147913a65228a4d0ea219342498c79148e13a439e89f08d9f29345288a39000a28da1d0c3a111ba12fc3a7863b0dfe1b8c17f856d260a129c2d1925687430aec46e84bf0a561d3c31d87510dfe1b8c39582ff100a0e9c52688df24b229241d086cf1f1620941c68a4709d23eba46fc489094e28f48bf864d18f2291a46ec62516f51a8e0b786a28b67041c2d948a58c624e0a2d2c0490b490f0620683c083af075c8b148938c9e48ba3e2c335125d1d9e0698c22836306d40d845058d5a430a003c0d9000d1236372893c88ef335c2468cb6880b1aec3e243dd8c3605d21e2c08b1272259a15dc76717661d9c20288930576229433084bf01d250dc2d1899f24b20f7423f84770a92058c18780f909fa0f145de89d902f61412452cb5f097e2292202c4050ece224c15dc4bf16be22942a48767061e0aec5b191a51cea4972202c767112612fc46e8ebb080a13f246ec767112612fc5af88a5111d23162339259177a16f62de8e9a914b18ec3a7872b05760c3a449cbbb0ecd223e74c8f8d140a3b1242fc38d1e19213e7f594351fc120f61a8812e900715bc25344638c2a189c23147678c32311a3a1cbbd13b11cb65df8eed13a23c62392c517031d116e28a845a8e2753e45b146e7963e23145b9469da9060aaa234ce991de63b1478e8469112106767bf8f0705ce3dc20bec17d033a3dfa34bcf0718e63b6a33ac5bb128d19860748b788c771c443a846258ada1d3a30dc701248118662b8874e8c2f223c33083748bbb3f842ee8f808c27024c39645ed85ce0b9478145bda59a3b1a1e2cb5f1d7613f434e8486834346fc20783c52b8d052680a898d24ae06840a4459790be165a2d1c6c5269d155649388dd000a23921b1c8e70aaa32641b18c6c8aab239c5f8452198ee24b2274c6c102c618eca11831481e31374519402181e20082145c28b0512022a26eca4d146a0a1451c44db949e294452684918c624caa22dc61305fe1854313845a88af01540cf8858873f423c338439b882e4ea42f541c1882e443a007c1c1001d0b6e7f084371d3509d606f8674818305340a38eca80c3186c26e883c80434ebc045401f8dfe0184010801f01824b8c0b08105024e026c963827b169631141cd87672a6e185c22b95471a39030600f806100424b1c0b080c10aa6539416d421d8baa18920e0cf1b1ece0ba47d4402180c2008437f81c104ea060ca6d9315268a261410e427580c207040108275073e15dc13d92d302ea4edc33190ac88af1914427439f830a43c4989427580c2070404d802104ea4fbc2a6827b28ea136c27292d30a4210c4224845922e6115c248822b043e08a41cf44578cc615cc4a284e8873f01840e0854d0a42132c5a5809b28a20084295839f175a0e9424b84571e3e3fac77a8fe1028e288224bc93905b912465c384910e4a0614878889289231bfc97684870e7e1a9a13ac4910e8609d424b921b0a9a2d7c03084e98c8a414c0ba44918a9a125c8bf802104ea43c45d5427580c200842b981851d7a153424b827522e645fc1db802100c20704207855502c615345af8b4b21e2026c29584e90e261242274c4e9081e1bfc97685a30e7e137224bc06104f64b4c0e0c0610382536c00f81830dce153216dc40f08b9070600f806100421bfc2a6931503821ccc20b9313100618f436290f10cba1b8405383c28383008400f854d038245fc8b98724838300840309451003e15cc75e818521e215348b9931322fe09ec2de8745114a138c2f68bad07d21a6c30c8697092e132c98a89ff0dfe191468e802f039e4c2415389f705b20b6c11381c0914b15342658bad26263fe42eb89a08c331534989917f22e62eb45a5816f02e221649d5834b0bdb153426593130a5627fc22b8e9b1d8e3c7c4ed8ef4838324545078b8a803f018445292c500c222940ba802100c2) (ReplayFast.packedGroup 6 0x15c4032805101ce06344c98289275a08b400b40658a26145428b800101661d440078501013e08ac39280650ad239d45c4812e80cb12fc067806501f221dc11682d70c4e48ea04fc0010ea2003c11581490862061428985150a2e00040598751001e1404067809f13da03065c48060813f27fc218805b097e1524265850109ce138c27280c109da1f5404f85c30d4e096c4f482c1053a0a7c22b9015091a532c1f481ef0bae1d5a051c0510465005e00b8669014501962a5806506a6412c19885151381096e0328a2306a508ce14590ce843b08ac98740b3843a1632030c9ff018213b4030876d032a02cc13a421d8ae21d3410e856b001e1f72063c0c708ee124c652421d801e000410e823304c615c4115856708ba57043a689288467039c19593d90192159c4fe421d8ea2003c00085010ace08ac4f685130a2a019c28b812e82f749bc19585568167282c05983f309263a0c74280131cfd05262b487dc825f3b147f48ff108d611a2067c61f0c22118423284e30acd003e000841309e64c6c212800f0ada033c3a7841316a1045612d82650c55033e2ff926e801f000420984f309120d042b680cf04fe14ac0078bb11732315c4c540cf8002104c2b784f2802f05dc7268e2c801f18c438588af116221cc3ad86710afe192c5cd4001825e261c097800f019e2e1c2098de11b1a000401e85010a2e005c73b8dc11b560b141fe804b028e4c1a085c5890b162ef468c40cf801e105c2f740c7892a11da010cf65049a0944757401187e60c6a007c12f130e003c008812f0042031c27284e30216033c3728148819f04bc008800f0042031c27284e3021612fc20b8d8d1bc21404067410ba5a6020411b82310b52495a067c4e50c36138c265809b08624bb40bc956f141a03cc0858d9f1b8639a472880df2796012c0a383f90f1e1e4c3f990cd076a07542c89256818f482ca7c92d3134e0e82010c12f0022031c27284e3043a031c09784e50022152c25f800f082e1b9430d80cf0ad21bf438d8113247605e4310865f004602842538020819f04bc27184171bc215841968353241e239a063c00f025e031c0088417290602142f986e50ace1c6428783dc818f04bc2b28011082e520c04285f30ae2058ca7c812f001e18f42b386fd0e3205f4372832f0c2d027e30a862708bd003e0978987025e00440bd82df001e138c27284171b1a045404f80c70e360aea063c569025d027e97787130809003e09782df09c6152c2728011082e05ec6c681151bc2140422c8517046202dc05a9015129a263448a80c70bea4bbc0078a1b13e607544fb809f04661d5c3c680cf11221a1216fc12f0aca0044097817b29f2115422c82df111d0cb6271854b09ca105c2b085c308ca052432a86e505ae19140108627014a109c49d89c0829317ac31e839a822b004420b812f1bc2172c1a0817b1b1a0f1c26584e5097e138c28b811528be15a40c789f30a2a15bc02d86fd0e3628b41aa86a7051e08c419685a9253a17d404081d503e2550482182770c8e0c3c00789f707290456271854b097e105c2b08449046202dc05a90150bea01cc28983a502920f1408a82a306a513b606087750f1a27ec09a889101fa3b3a0a4c4e3082e158422483a5046202dc11280b502920f1442c82a106a513365738ae31552001454843c7a9f2159422a83a188b2159c16fc719057708c42d4417b8a2e00444ef817a855703a4a1b428387260fc41eb42759e5e519474a42398ac6515a119cecb1e1a3c5477d8f0507f213320cfc775112905ee280817b1e0e3a242768f2082f7217c1c68e8f09da3c9a067c891026a03f476640618f421e8c3c6910d00c252ac3998ea280c33a0c4488e848023004413a880304ea04bc11984e30a9612fc27284cb109e00442098de11b1a1404218917f02f612bc98280cf05061b94030819f1d0a3c7c78a8dc3142208e477d419f8826363415540618dca272c2e085c70c3a067c0304283802204bc42782330a9645fc28b84131bc21d0a0bdc4310826363492c88c50862104c6f08d8d050605ec3a142ab878e0b7a141cbbd03dd09d6119812f109e00442098d8d04ea50dc25380cf01d2119c92c8283025e138c2a58de10bca140434b851b13b10a0e271918b0ad109d60978233097e139413a851507b909d628b8011082604bc6c68de1109e08cc21884e3050609d42a5850108261682141c66108f60aea119c01116f615bc0088413025e3634427920b16f60e84258844b086249642338567231617942de40118a2e04bc00884e70a9615244278b8b13a22f3a008c0110aca04ba008c517109e10c40978501179e144c11984550022132c2738b8b1122280c2ee878f0fe60ebc1c98fe51fd619ac7c14011979e012c1558b8b028a22443c9878d1716280c34e828300210aae41e85668467213c218812f0556139c11942ab909e145421882ab0dfa019c119c501179e2e2c448878f221a503c11948dd83063aca447c567025d213e4c3812e900b138c62f40139122004c3c946979d363fac7f08ec7055a023c9a080be85bf051c0258edb1d123e3c7c0889101b20ff43c9869700f2274c1538f3d03ba0b7c7aa43c781be10c46c688051d363bd444883c70f1d20160f380df028e012c6c68431089620147418eeb07fa40aa402c1e701be051c44889d30f1e0ff488680b31d25))) (q (q (ReplayFast.packedGroup 6 0x2e522e1c081010a4f0a2e0c001003d168648c85a0806b20ec0b880348b7b0384a5245a9889a51aa2d0c3bf0d8a13ea2ced0f5024d165e2cb8f86804300847bf8f5504aa3aca2cbcf831d663e044dd8f208b1f0fd41fd8fd88a731bf475f852981d614e4aa0440596ae17b47854363880a0d8c6148bc5181e2f221f3c4bf0a5108de0af881e844b089411b862a847b03a411e40838b76020a017c033005e0f9c2c6c087024d08f623d855e8013002411e456386be1b6488c90b8880b0d6c20245458afa15122afc407095d14e610f933c8a6f058c2a7450f8f2604ca230c64108c1140e7de8fee89ff124c3e142fb8a660bea27ed2c9117513d6249832685930b243d288990bfa541a279d37105910d9e2e583cb2a222ad2030c36700c22d12276d13b21c649ca274c5d312c9139635882fa89a338e473587171cdd12b6317859688cb174c180835d08c91266180835d071d123625685be88e7194c1e887d710da11cc48085b48903176c4bd443da4de02a212cc20306b209621dbc357076d043e0ad810e880b0d845dc43e9896a0fa21dbc6ab076d0fa637d82930d7a40a21dbc295076e21d20d0c84b116249ca02cc1a10ae601621dbd02f2496140c3e7859880b32bf40d0848d15b62c2c20f8b1d076e0fa458d8b1f00b210f4240898087d32c2c32e86e100b20fa4adb43b7963a2b6c585841f09722c841db8b1b163e14e43558869108a1d642af870d02ca1012246cadb15fa2c742468b1b163e14e443488452b4e2c2a246cb1d1562068432e86e1091a0dc4531849903421b8432e8adb15fa2c7c02c828514fe2c2c1f482668933122c590448d83421b8432e8adb163a2ac437d8afd161612e42468b1f00b21b441f4849915320a541808357135e099c3798a7f061e06e4358954e89332c74531828504ce29fa1f4c5612b4e0fa4563448d98020682245c3590eb912062b095b688cb439433e885a87d3094c4244249852209221dbc36f1801098e17b84fe846b191411a41a1818e06845918afd076e016458e864b07d2098a1dbc1a1163a2c8c32580c715fa29fc58586d70e5222e425c86f715320a444698b190cde0fa42328aec834306842408b2315fa2c743258b0b110a55220d0cab109022c8457e8b23161606841ad8605218a2e448b588b915da2b1c3ac9017076d12065908a7f0d6e2c8c57e900b161511de1a7868288d3107c83b95a688cb22ec45c91c50d0d1186212894288bb190c62942538c66094a22cd20f09de491222bc5d313dd1116355939124e510a636094f0880b55247d143e98ac22c2caf48ac687930d3c94443c7869e24d21e2c6811f6d0ede8a08b18876b139c7e1421b8d4a086a1d2c0d50b1d0e86360925e873b0c1c17b8b54843724cc19f419fa7fe4ba41ae819f0f0102ae10d80aa801f2804007439b881a0e721cac7211ed60e347bc42cf81de0b3a1bfc9531eea0dfc7bf43478c264e6c94f432d85ce0f2218dc08f13c10c4e48c921300690bfe2ed8870818f031c58f42f38a6e14b458242df95ea14cc57442db8a0e004a162c69909e903c65df80f08583322458242bb8dae1b6454a42a5950a2cdc1a38ab6851713445c2410b9576042c59d42899f9e15f47e542758d9a420c376426392ea0614a3d425b85260d0c65a42398a6e1bc2119c34309720c4a116d2a72bc9087635a870c83df021ca6c41c1841a00d20d0c345164105ee074951a82932cd455b82f3153d04be05a8858821730dc59f40f193062b32063cb2301832a640028ab081671b341ad82931182401204fc2a504722f2a030d0e729690116a1887e1227d005e38589710e11005645c8014801f2db42458b76800300040078ebf0b12162c3a885710bca3462007c74f0215000600b86fd008a01842a4854b0d82000400791bf0e26145c28a925905fe1d0a007c62500890006000801700c21b0425f8549008a003c38d871709ce138c11580b32316496428a856f07ba132c5de81ef05b62eda030c0450ada011400b86fd001e000429580610e9e05ec8df822b2686571c3af8ad315922fbc5674061808a005c37e800102f64d0c2b24045802e1bf400780010a1e145c28a80450ae2018404f85490a961b045c484fd20b61cb41db864122e6087439e822b264e11843bf8429124224e414580f0813f01142b884e880c301142b88017001e000438c871b0e2e01842a4856109c602cc8c5885c80c3005c37e85150e320bfc02285710a1e0f7438b80010a26145c00785010aca10c4905817b04561994223848100c1011604f8017001e000413f822b069e03043a791bf008a3fc2060c74f0341027e28985150a2e005c37e800f000214ac38c871b0e2e0bfc04f84cb0a92152c2b084e3045602cc8c580c106a2089c86a8f4b1f52280c7788e971e36078491a40c18ff6031c5f7859c813f005c38c87170e360004289800f0aca0d3c113920b02f6027c6989087176e1b9c24984cc8167532c11385a8808b1fec063804509321672051d14d04b9027e0fd84170382532c14685a9088a26ba032d4ab2596225200bc0170ada01941a084da80cb15bc00bc001016615242a580170146005c28a8001001e01943a8852b0c4615ec3a2822b019d019600b9211002e14ac31180b30ea2145c00080170a2614540078501086215ec37f822b0181005e2898515000202cc3a8854b0a92) (ReplayFast.packedGroup 6 0x38402681c30eae3cf423387310f6607dc0f593d91eaa0dcc122818d031206740e4404d9f060e4c01e83f9009e00fc0ea8085010202240a980e10b621d5c3f987b32a863e3c4c68f55032e070c233873127b2091402641c3809e0fe401e81d50eae1ff43c480850112529c2d3849b17c5013601f81d517d6070c78382e5030e3dfa01fc085010202247b8891303ea07f47aa8f3d1f1e065c01f87b712023e1c0eb8f83009a10c47c684551f022d6c1c983b10ff21fc43dd87fd266e46bc122846727b21cc2026cf8703fa1edc0fa8f3d0102022404289131eaa3e340ea808125a63c84026814702aa05347838f89280a3b6a026c0e1007601343ab87752942239a0ebcf7112023e1c07081fd007e1edc0fa8f3d00760204044808512263d5402681d5122a1d843d58f8d03ae4b4c790892928d613bc265843292533e3c79e94dd1f01075e7b881f503fa00fc7c68f8f03ae11545b841d79ee207f401f87b703ea3cf401d8081011202144898f55009a24047c380e103aa24543b087ab03ad24560a38155029a3c1c7c4945d1db5240601f808910a51ede7c7840107fa3e1c75d8f80807f3dc40fa8f3d00760204044808512263d5402681fd1f1e3a2401f87b7031606140c68f071e423acc480840108060ff41fb8f871f123e047c1851311c9240606c81d5010202243ab949f000e1dd47c3843128c2119c25447b7828e05540a687b71e0d00fe74481f51e7a00ec0408089010a244c7aa819703fa07547bf803f1d6624040c48f06920307540408089010a244c0fe81f51e7a3d540cb803b1d123dfc01f8eb301b23e3c0a384f91f1250a43c9852911fb060c79044f9828e3a2406c81fd1f1e0204044808512263d540fa81d509f2274476d44f99e7a00ec026853b1f020ff427c87608f6f3e2476d94051f1918260c48eb2807f03647aa804d1f1e023c12a943d0ef21edc9a381c505d616ac1b98f07007e3e240aa86088a3b11f42f845118a3a144409548e7a8be3aca472c47923b1237e0b1948284db078c0ee8f3d04da3d52469c3ff07e60fe47c48f831f02120c28991d8918b038406c80d31f0e3a249a58eb29183051c0a68f070c163b6a432c75d1d65214e6c68f8c8d5f07f447e40bd86aa02f21f4c09301ea1e843d187750f1a1e643c19417112205ac08d92e90dbe0fa2294c0fd05d604ca058c08f0092036401b80b1292107b60f688c0845f08bc29445598826155a26bc4bf0d821caa1edc57100b108761a2821c864715fc42b885310e6211443295bc812f1b442a886f90d5e12d44228823012e156426b82930c0e222a04bc4b5108a208c2ad85590646025c07e9597280102f60b280bc85ff0bfc1ed44ed868a13b241dca6b09c2295c6078a5489e7124c80f44e194c6295c37d935914aa0a549ba8a5f0dbe13845358533107629a400f8e6f14c212e40e6850511162964532889909e51386535937514d2007c5318a5f0a66295c4e48a5526b2138453084b92b99138639e8e4689af12e42a8852d2702135a16cc6a509c20b62460d2e512bd1df63be889491571b5c84a84b918b9223e15d8999161122160ae8804838308440e04173957a0d5c5524113814e044c0b9487787a226d2438c0f92a1521a612b804904b1217e5798af515261194578485d950e303c5384005800a2a9a42dca8714e20d7c936484f810207cc5d2483d949a29041db8a369077297452b820914a9207e5828a9515d20824556462189aa2c322c4c5890c4104462c481108a531624294410f8b12043a401c589232908d62c48234822b162408a409f8b12027a1eec58907b9186e2c4861a8ff71624aa044878b12121a223c589088d0f0e2c483c28fc316244d8426b8b1209aa3eec5891a3905062c481408fab1624455472b8b121caa033c58900cd1f162c490ac814f162405347c38b124d0a3d2c58910ed02762c4809c8eff1624a1c425d8b120972089c58902251d7e2c49452859b1624166412b8b1204aa086c58902191d1e2c487468ebb16249a247438b124c32399c58926790b4e2c482d28e5b162497947258b121f12084c58902111c862c4908c8e37162482d462b8b1218aa353c5890d4d1c4e32a924e8e1f0e4c1eb46f386c24dba1b4c6310c722b32002ca8f000a2b3a1b2c36506d11bb636686d915411b9e2c486ff12fd00d69d58034820b041491c46d5978e2a7a35dd0ab0e1d028e2c480e701451aa657c869faa4e2a9234ec30116691a5e1ad8a8c8d0f28d41a48a4e8d0b53bc549467da12255da33bc64b0cae2b82335d283155508962c4822480c3196403045f5869e17d218dc0d1063502ce1a180b28cd3422c33b90c6893700f424d40b1809202c2178c6d305e118b631989ac8017055431640038016000a2f5c40b0d510f661fa83d88183030458f4117963e045c02c8b7e8b1703bc20981768b133afc2c4858b0bd61d449e84655949e0d1451c465381e604fa323cb2b068a2aca313c18b26a5047e269811e8c4b05fc0ba4623a67e4c2c99046218a4a147c43b45c79f9a15f47e8400f801e171a30fc1852421187623e84a68c2f14949d84615a026455a302c163262a0c52088c69f022234722fad2890e7a1b521cec39d16860c045a345ef8bde1b4c36c8bae8bdf2d543668b58819711f406545ed880e175a2f2d1a902f9177620684a88baf114450345c78d76)) (q (ReplayFast.packedGroup 6 0x114790812914523c1a094c0451e4202140c2854d008a3c840428f8d258e3b6c098800309964ffc984819c810b0114790818506fe01147908f8d010a3e1ca698e89030a3dfc0bf8f0702fa510476d819f099654bc058c44b0ac902167c480d30afa0ffc00580818a020162026c049077a02041d58f8328d63e02022c04d03ae3c1c0228085048a024c069800301621e743cf87910ef6114c02d80bf030e119c280800305ea0ba44f38f5505a2072c79e803325e20fbc1e681c88163013415381d71e0e03f40a3818f06aa011404980d30092184c0b58129032a02c495b929f25861b7c25c8779052a055c7b889e707120bf416881971e7902c60eb8f07028e034c094819501fa024c0b580450006061c042865b009a03e415381d71e0e03f40c78355008a034c70882f501620e244f3879305860b4479e86dd25e2123c7c381bd061614f47c4871b188906f610182e90b2a437a094c08503ae3c1c07e809302d6080c0268147031e0d5402280d300921e843d387750f1a02fc229805b0cb60a5405886df0cb63dc43e982cb037a00ec79e404d810a013432d818f03ae3c1c1aa8045000607ac1b791c91ee204a43ce879100b60bdc18080b117f504a6022818f03ae3c1c0fa8085009a03f41aa80930c2605ac101800323923dc432d8389025241ec3df88450fb2569c86f943117e904a600191c91ee20ba4094943114e104a63ef884b2b4e2a52058c05b052a04a41c4907b22662d12026c18f03ae3c1c07e814706aa011404282450126034c02492b7253e4b0c1a384b90ef21ddc3ba86df0f221e6c3d0816b032a02c45e182951ee204a41c482fd1eaa065c02641eb831e075c78381f501fa0214122809301a615d4233929f03d61dda0fac1d71e0e03f40c78085048a024c280857108a61e3c0f5c79b02d60c641ba41d78316063e02281650176063c0428f7f04aa3d541228003276215c40e5821906c5011604280931db603dc0228f0703ae1e043cc816b031619fa0ebcedb029a562415380451e0e062c001886f02f9011676d80f7029a00e40b280850126034c02480bb1c1604c40c78355008a1e843d187a70eea1e343cc8783017e114c02d816b0cb61b7c1f48295037a080c44d87d2808b3b6c07b814d010a024c0698195029e1de43ce80bf02d605b40eb878f0f06510c022958883af0214101865b02ca02ec098818f06aa03dc0a680390126034c024845300b61b7c14a8bc317da1e1c0de907b0fa61efc1c492d4837b140423381bb037a433400c83ef079a0e440e4c3e51f05053e76d814d0f0a1e44a21958908a6016c265852d054e0bdc2808f8921c23dc2042c1650176383c70584c50ef21ddc3c287910f3602140dc814f1e0e063c0a3845300b60d5436f81c91db6510cac486c70c2507260ab8f71098a1ddc88683891eea070c36e8f3d029e3c1c3bc879100b60b8c22986df02ca02ec0c7835501fa051c3cd809301a601241e9861302d60bdc25c8196838708c49f88e88832f14043d6803b11061d9419285310fb63e24418895b0a120fc47c04157800616cc05882cb058e21c20a7c18b029e05f430b81031c2216cc809851f0d4e18a47c6414f810a13143bc87851db60534ac482a703164cc40be4085898a024c05d8f55107609cc0ab814f1db605343bc87852b121ddc3cd80f702d60d0ca2186bd02da12dc3c88e0f1c16500417680852439055e0018157030f4f8c7b841579eaa02ec41d8273098a1de43c88129029f062c783412985d2016a058c15f00060c32042c7770f361de43c28e0f1c163b6c0a680f728865624a15816b02da12dc1a195df06ae556202dc147254501369728f3c807f104c20784090b2d000e00181971e41000e02d804d000600362288f8c800700fc75980d300b6013400180851f0e10c40ea857d1f1a3e2422a85131f0225dc1fc84cb09ce003476d4085807e3acc00180590a02034c8888186807f00fc02d804d00060bd470880b1010a4f64242848713cd02c62248f8c810b00fc17a8e110e8609c40be408188a211547c385bd1f01016e01f82f500b606340be405b9d66016c744804d0862000c01f81d50102054c966876f000e119c247855f1f0d0136001803f01020224026805b1d66021423c84a8810b034c0a981d5010a02040448f87029e02c405c81570052119c94f87790eca00e401e8f8d1db604a47c040b181623a220abc0b9005a0f942808157030f148c783415781a603f49e5879307124bc42d18f74829f0fe41ff8f811f124584a35404d8006255c7c3945f1d1207540c48f0711a6527a001c1971e4201347c1803f05ea075404280810112000c7448f8d029e3acc0ab8f8707e6527c0c38f0682af0224040804d0961053e06c803702a6055c0a78f8682af0fcc058414f809e12a4233929f0ef21d940ab81c280073e3401f8153009a3e0c0ea80891b1a517c2b48f871d66053c1f987310005053e0268f83009e00fc0ea80891b1a517c2b282771f0e27cc26585c307e6053c76d41c387e23e244028f80832f061401f82f502f9061e0c3817c809b3e340268e8908623e0c027803f03aa0214044815301b2065c7c3844b1f020fc43c4800709963c8496c85572a5d065e7c1804f07e6001c9968f210eea065ca3088dc832f060c398404d88623e0c027803f05ea075422884551f0e3e041fc803d02a6) (q (ReplayFast.packedGroup 6 0xd04042945102ea3c1c27c80811496170426d408182c634dc186407b9f1a01ec040819d13ce021601f861f1e4102067b8807b1e0e00347c4803f1e424b1c76d9381055e3dd430f817c809b00fc790800d1f12000c026905f1e0d01fe07a813517521e3a026c00d1f1201344f38413007e3c847c692c71db601960b189d0809b00347c4803f1e423e349638edb082627447c68065000600fc7908a3b089e00347c48413008a3a24708807f02c605f4197804d1d6602842f8847f04d60312032c00d1f1210c403282ab1d6501ee001803f1e42003482f8f8880cb00fc790800d1f120194a288f0680cb0114744808f086200347c4803f1e423e349638edb01b2000c46080f500ca01ec28081350f261dec05f84672416546a03dc4130a9e07bc233831a80cb0114744808f001a3e2401f8f211f1a4b1c76d80d909961daa026c83f00c901160018e110eba3e34759803f1e4200347c494d31f0e0114001846729921cc2022c03f1e42534c7c3800d1f12000c84f935f1f020fe4a288f0702ea4b1c76d80d3147a0114280851300263e0a022c57904f6198c3e292d2807f3e3402284cb02ca00347c4800311820204026816302523c1c07e854d0aae20149e9850108263e047c1803f026a3e1c1c992bf0f26119c4009462809b0114265804d02523c1a026cf71010201ec0068f8900062304025804d07de104c207841708123e1c7c08f8f1f0600f40f48843072601b43bc89e70fc652840c38eb2809b01ec7b8804b01023e340068f89000623047088de11db600e4522875d1b1a3acc7c3804d00b64e049618793060a123c866404d807202047c680450996000c46082f705fa562402687868103000c0068f89008a132c040860b1e0e03f4744845b2909020607d8e8902ca00347c4800311823b6c07b81391e0e02140a783ef08263e1c504949f0ee21e440408132829f00347c4816329160112042c1391e0e3b6c07d8e8900f601142658165001a3e247b88085141251947c38431241650da042c771010a1e4402d4139808a132c094c00d186a3e2207dce891f1a00347c480fb110a3c1a07dc00d1f1201142658003118215342808462810b1dc43c282f717d901ee0068f8901c203647c38e890826214a022c0031c22011406c80d3010901167c6800d1f12011400184e7147d011676d94430f021dd43c687870ee600e40018e11008a3e1c03e807b0122024c042c8651d1101ee0068f890006230403d8eb30aee120c7c183bd0102016c3288f068103075417e93091ee101f60068f890a02145c4e68f0680f700347c48003294202fc7c18467299101167c6800d1f12104c28e8eb3012602fc23385d7015e3a22006c00d0006293200dd3ef1b1a00a42c6400da83600347ba8003148a23341bf8a3f0a6614f4520801b1db6273478388c5008a3c84312807b0b123dc41578a34808b2894a3789e68037000c52084bf148a3e342be8f87001a0dfc30584f11e0e006c229878f221a4fc47448d8d2532279a00dcf8d06aa000c79094d3020a05d47448eb30dce290c528939d0bde0ea4233841d2599003600188c1001a3a2401b80d900362914466860b149a14cc29e8f07008a04e42298f212882187c0ce4045800623043c990cd03aa0c249508f708037000c76d801b2836293200dc341000629144668a3f149a14cc29e8a41097e27347838525003652e4a2180fb1e4205d430d8a430d82156c0d08a4e8037003474480d9006e000c4608e110f0e43340ea83091ee205040ad80f9062d0036022800d003501162958003148a29342be8f871f1a4fbc6c68029082a51148af401b8a56000c5228a3f149a15f42998f871f1a290475d82311b1a451c20a86c516b6291a006c52b000654bc75d8f870afa2912001c0451d6623f40228eb300fa3e1c074800d1d120364001910d00363e240428f07028e012c07e842d0862255c7c183f5285a1e4c0c6847d06fe3e6c7c7807903863cf203ec00d0006443400d8f89010a3c1c0228eb300fa3c8450485450a02141ca0e8f82801b006c7c4800d1f0e15f4040400d808a3acc094801b1f12021478385071f0600344ab4081810204a60228eb328be006c7c480851e0e01f47908545001a3e1a03ec04511b9000e00d8f89010a3c1c0228eb30f1e000c0728157025201dc448845301e63b6c79092d3209240f4286807c82531e3c0948f7f010a3c1c0a782eb1eaa000c3d1801b1f12051c0228eb31c22141c7c1848327b209a4137816d1f0e03840c7c57d032905b63968956829f021478380451d66016c47e400382ae3a2406c878f0f4602147838147008a3acc0018195030606347908f7f06fe016c04883572542252c0a7879c80370114759818d010a3c1c0c18f2101fa051c00d878f02660674001930880370114759818d00061fcc0b68161003603944fa8941081e105c7c18f811f1e0e4c0c3837e803705b488680451d66006c7c381830a7628220b6c79b0f0644340428f07008a3acc00d8f8703063c8407e852b1db6510c5f686bd054e063c744809112ba1a248a5816c831f0114759818d1efe0e0c7b88163000634044fa4187a8be08c421895431e79006e0228eb30006006c0b1815782fa04a6022818d1d6502163048045808a3c840428f8d258e3b6c094850128a20614783889118e61e3c153878325d2132c2f24129810a) (ReplayFast.packedGroup 6 0x1acc26a8a4683df1aac16440c590c20b82020c031149e01042e58a4d0d560314089d4ef146d03160188a4f148a01042e58a3d113e21cc4528a4a808300c40208a3b147a29142b484a722cd010651e80410062293c8bf8a47148a29348f988af10e6342c5254041948a292c020801f148228fc018852d0ace3fda020c56d147a00c45278a4b0c6207bc51f403194961bfc5228041149a190c0fe8a3f0d8200c42998a410dc61ce40898000806329140208735148a293401888a91476085c1098a4910e613a2018ca4500821ce40fe8a3f0d8203142b0922d2b6e099c1ee8031000220ec90d9248842f29140208739149a22a451d821304a628f42b689611485084ead18a4483fb132c0fe41ffa48628da0feca3f148a293402087391c4228fc5228a4d148629bc51e87c50d2104b68b591a3200d01065268277146a0e7451b830f0da6010480e834f041e1b0435f812d1f2e291c77282b3100d010613b830f073a00c4348883b22e60e843329249115217047d4847500810316062866503f903165268a4310761bfc0628a3f098212fc2618a410aee07343318a3b0c82486c006862a818b12cca0d8a6f064628f445486630c8203120feca4d0d321bfc1228a4303fe1aec0fe869083ff293437f8a4303fa28fc7108a6f0c8228f421287d50d2107f625f8a41039a28ec320921b0c56084c10b807283eb0c3c948826706a215843fd823e818b29145268245096607d45208a4314de28f42b68a51018a2f0436684fc83eb506c140864f0da207d443981fd181628d40188a3b200a22843ad84ff0f8a28f20fac6d109661a4c44f81f505c2291a0fec87303fa136452341fd90e61b4425992c9108e290c43d85fd2ac654d20fac827113e19e20f7c8c3148507060aa9268801b00340e04035801a00d20f5c00d0b15075e00685a08393003421e41c3801a086a0dec00d23e104be006812e8363003424b41a1801a1a8a0cfc00d10b1067600687e0832f00344684187801a17a20bec00d18fd05e6006893e82ef003419d416d801a05da0abc00d126d02a600680a8829f00348684139801a24c2099c00d098d04a60068920811700342154075801a246a039c00d123101c6006905880df00340454055960a0c0454a40538d6e45ec1a48709115a21848038b6e804f42c42ae841d158500961a7833c8047192c1cf40138dae5602006c023001a249437e806f004e01cc01286430026014c38f872313ce0154146405391c6245c48e80531076119448783870e9d014e01180530a420dac4674055841608ec1208265045d0096467802511d20d04006892500e201bc039807511c60d4446b82f70a42008c1c38371121e128441d4025801a0d3c492402380aa0094011817922aa233a02ac8cf22aa059447f891d025224b43668055091a23ca02ac055086a15bc41d8d2d11f504a61c385710ae6243c48288fb11e6014636d853310ed00364678051122e1c0c094883b0e920032094c12911d223fc48b863100a224b402a84350fda23ca094c8e3122e014449690bb11721d6497d88db0fb222f4439863100de008c1a28763043a437c48588f503fe18fc02f81b5202e172c05c8f7b0731014648b891d070e243c028883b08ca238a028c91d070e243c324805500a21994105938504fa09fc1b68457068a23a2029c05500a2199450a8053119d00360378073048a0a04006405380e201bc028805300e601d44bc91568233193460640fb8dc22ffa062c83b148e292ca8b8a4c81831b4c22240bf86020bdc54340a183620d443a3409f868a2a32042c495083a1ae2040c63d275100be58990b11609003e31995e7271255da000c02f0ac202040008a3714720d5c3678a45149622a451d8a430ada129c51e864d04ee1c5c6338fb51e5a0c7c1c5862c800300bc2b0808100021c5c3a793b50ada0164253800f147a292c51c8a43147628d432683431f6a3ca41c283210c590006360925f061e00bc02c80810ac2292c00080410ada1b3a020c4a7073a2642018c4dd149500be01780810d9d00be7fe802f0e7a2e7a017c6c10dc6010439c87150ada020436084d7097e1bf401782c3037e170485b402f806200bc2e08a4a805f263c37184bf239e485c62783bf020e3164093831312de00bcab687ca8063263c01886e3097e292c21785c1044a111c90b8107013d0106020871c810317d41a788a30ac21a0a02cc07b148a15c402c8b6515da1b04591901d018101fe1ed8a4480b3291430c805880fb0d3499d86432a8e55248a1872480f70164522404d8206144409f40458d1a0b1201fc8b30239004e03880730629003614680039f1a01f4001800d00fe18ea006c04d1f0e01ec03e800d1f12237c7c7840102523c1c01f8f21258e3b6c04080451d12036401b8003118215e42bd85010a26119c4488f8300261e4c759811904da0dfa03fcf8d00fa04a4783800d1f1200fc79092c71db601347c380451d12000c4608085092a007c280807e810b01ec7c6807d001a3e2446f8f8f02523c1c01f8f21258e3b6c0408f750006383c7058b83171e12dc9238847010a14042898c731f06544415a82a9174616b44464085801a15347c4407d801a3e2401f8f21258e3b6c0268f87008a3a2406c80030996138c7c083f9086e097c40d807d0aee15e4233801f0939020603d8045007e3c840068f890006))))) (q (q (q (ReplayFast.packedGroup 6 0x164590400d960600341608254801b2c141608b0903fa2bf458182c116122ab454a800d13ca0d5c369881f00aa007c56b84930062003c2b0917304ce011439b830f087e3e62007cb030dc22c042e98ad71586003c39a827714f500c657e8b0315ae124c1608b09155a2a5400686650416190c40f86c106ae015437f823b094e00c41b88f99253207d4187810f252206f41538f1118e63ba211dc9e50d82007c37f856104ce0c3c01883711f3243d421f80a1900613da042c6b106b60c1c3dc403596062bf401a8b09047e08ea01acb0315fa0914006c83b0e4e2c14120803514f60d44030800d158648b440f400d90761c9c120803514f6018455683590c6600345808583010a2bea01ac72704820a043278285155a0d3c54a846527ae2c0457f865d014242044398c0b158600c4213803484ab2c14120cb0716121aac12088ad0fa2218412a8aad152a0154a77829506ae1b4cac285cb05de49e45804255960e090445688610d562a5402a87a92b0a2bfc58084d50dc229ec13187510d75090631892fb25ea29ec1a08345155a0eec26a919915fe2a54a8a883a83fb15cc020403586de0ce401a40a185021fac24c889f0f522bfc45780a1160e0d1497d8aad09aa29ea050c3010fd60a041ae84990682091444f86d311ee23e457e896b15d248b457d8ac30c6607f4006c65d0dc21bfc41d82810c9e0c641428203091629ec4498b07113e0d443218a9500aa207c05086d3052a1ea43e9922d15fe06e45a0920f0b9200348ec423f8582135457f862f2a8e0d541a5829b0e4e2c1444782fe847729ec54a823f117a0904583823b06ca20ec439864b050240046058341158648b4574895915f5090611f9185117108fe85d8a94847708fc11d8ac2847f1bf439387c305762b5c57d8c870d1e2ba211dc8730c964ddc54a835f15f6044c02385db15fd025e44c8097112d08be3b4889712d5089600c93f6843b130c15186a6843702fc55080bf060e29c210bc199034b0d3c1e4836f08b9011e20e804683332bcc1a78213034a066410b821589922bba0ccc213034a0d3c39386430b22086c49a88a30d2a575c1b781990429086e10981a5042f1c9c0cc8564842b083ca9d933b109e06da0d2c643069e1b0c0d2856484270184ad541a588620692103c4250fa908162b8817500010806557913f1551045e08b82f305bd06b65439431157104e610681ac801b080400681388403197c1ef408b811617fa0fec633092a56f443f88450502193c20e862d22d215741008205097612f4ad740478c66192ca908495008e22fc4c5828b1096203c0aa84030a86064c2ae9593186220e204bc82d012d06960d28ac103fa066657c8aed14f22bd410384e10c9e0a041428aab1526217c1ae93d70cba092457788810d7e06642e586730f8a124c56a420795ea29e432086fd0cca05dc3e192490cd62aac56a84190c9a081c13f8a9309261934332830706ae084c40a8471006202ec1b8827884271ac443082492b0a2bc2103c30715260d5c9eb838f15de1fa435f92b883fb069456081fd15f107fe2b8803083fb03e45768af50dfa099c1a88aeb00c22aac0fe84e103fe2bbc02f92ab241e06d49d394d70822003488786e10e8d07fe101864f0df2160431785db2a6a21fc188841f006215cc56a41fd8cca1f0c1058ad50e66535c3268493274a2bbc0d186ad0bb612b20d2c7270e9e09dc57a86cd0e4e1d3c325936b11761f244308a792bce172c2ed8aef0d7e421c80e81a3226e2aaa059c6ad0d9a0d6c1a18293060e02cc3838c1d00fa05543f28897034a0e3caf380df0bc24c7a089c41d092a26ca053d547116901f6149835b0686218c415406181f2551c13b836f00f9014e59e8b3919862cb2020ca4b00a6293c02088a71ffe00c40538a5080a700c45288113146a07f441d81ff147a313403090bd147222ec430834f040e0594526839d0d9a25ac51f922d146e014c51d406185260d0c030420786f20f220ffca4d006229440fe883b0cb22914626872f117621840898a350d9a579c80385cb148249640188a51149207f441d8113146a313485988bb0fa217e451b41fd83fa00c436741fd80620d3c91b8a4714960d3c0188a5118aa190c10a925b149905461aa95d6822709dc018874e814f42ec51b40539196290a020c04100a628ec31c80a7269a28e2053c053147613540a88a4680a71c0c8f98a470082405c26a8713147d01063818a350d0e48aa018c0410062293c34380a70ca901060188a4f0082014c053c29b069613548cc8a37148e20ec52595151499025605383c280a7293451a8031149e1adc04a88ad10c2014ca0d81fe80a728d404a8053052228da04ac03124e6293a029ca3f146a0c1c0188a4f0d6e22b43e48861056e068c52581130b96176c5c98a46808328e4029883b03fa02540188a3506a628e40208a37061e1cf47c841fd8062293c371883c812b293437f80f9012a1a9c2598031149e207451b4095948619940188a4f0dfe2324466828f053e0a741be8a3703fa28ec31c8a4d24e61aac1db881d115a18048ea84bb097a1f444308095040e1d542cc82f1221507f603a874280a728e40188a4f149a13b451b40418062293c37f88c9119a01043318053084a1c843e18a391076095c5254053808229140188a4f0ada29045218a3b00a6258c8bd8a350caa) (ReplayFast.packedGroup 6 0x26aa021c1f9008501a603480a2818f13bc71d40a39c6a38e42be805880d32fe47098e35009a161c2c2815d081e01a471e81fb0442053c6bf80eb0092357c01b808f0a2e04fc9d880f31b360894265855280d30574070804d0b0e16140f484010146377c0f9806f132603ac6bf8d5f009200dc996808f00d2194c3a940a383d200ec0348a29276237346cd809f25a250aa021c40d01de010a04fc5870b020ac40d540698a3638cc027804d00d20fdca4a40698b0a160c280851b1c660fdc1eb404d828e36d40a68d9b0206054c70981551c7201a40a18d4d0b0a160c2c093b1009a231c28084cb09d638cca198e30812b1874065847d089e028a02cc07f00a6031a007c07f001e29fc35b805300b22fdc5588b2317fa2a62029ca99163a01640078b1f0d561d44180805314fe098c97d825f107622b4591886106da56148788b1a80a7014c41d8b1f15320c0458e954709aa0d541b68b190f6a2c8a029cb1f15322c74007951509aa2c62011c64d0d5618c4000802300a60254102866c812b172c2ed95b080a719343188703013e172c2e985db00be2c9456486e10cba191404a864725ea22bc3eb8052812b1bfc07c9547012a552204fc64d0d5618c4336888110fe1d6438688610d5653bc04f80bbaa8e0dbc02040238c9a1aac3188023017619b4440887f10c21d64a7792fb14e102ee2e985cb0c9a02ec53892fb115e1f5c0298a9c81771aac31880bb107656f443f8759244902ee2ed85cb0c9a1aac05d805310261d64925870d25f629cc1a08a7502ae2a0205dc3010da6174c2e58a83177a2b2c97d917f115a2bc4430896a80a7107ca8883cb08d9008e54583491702080c354400184aa02ec00081f50046069c59e821515f2014c08985cb00be1a7a0d3c64d0c66429458986ab0d9a0dec12f8ce50bb629f43108aae80472cfc319864d16761b3401192b1117a21cc45d87d108361f5c23683cb034e2cac33685d3166619b42e5828110762a8c02f85c506be5534544421583ea2cf435580bb0c66080cabb820591022184a778aa484072cf42e585db165a1b1431f805f15164bec1a488ad25722a920fac1f500022cec05d8255040a13840ff8b050406204c422826a8407199420d864d08da0f4459886e1040508164a886f50836193431982051662183c1e8846d102a204483e887d0b6a091c33842058dc21974101c253109209aa0fac431094e000405d825503ea01fc37a8431244222bc2dc824a83eb000402083db0ae22c1c0e68b14822718cc33e953e800302ec12a84310e06080c11c81f5094e003c08986ad0bb6460c685888110c21a140fa80bb0e0609541018239001e10c425381131a1621fc40583e30bb6106c319843b000200d412c41138e06003c218826d04de073408985650429044e0898aff000312fc26b86e30ae2081400087a5066a0c3c5b541138e06003c20d864d022621242ae8165099210c4020821704c909be381800f0836193458689b310ae13fc529426d8e06003c2658a6f0aca132458641f58472080c05d841b0c9a095421884a703ea2ca44d989b683eb1c0c00786fd0c9a18cc2c889b7101a21cca9681190cda56f457a827f177a138432e8643041607d450f426ba2d62c4a11cc2030e0602ec32682550c6608e459e800f08ba2bd41358b292a5a20244078fff110e1cbc1c2811884d7106c32689b3117a08ea11cc203246e1c0c00780bb04d609b45778239165909b68c18d0b15f20e0443e426b84aa02ec381800f099609ac05d8703001e342c43e8fff169a220443087a9154909ae20d864d0c662cb448389090d9a2d3437888bd004614f429f80df101a1f5c439870508da4ddc2e685e72381080e10186c10d7e02ec12a863304d62ca457a8b13075a52fcabf880884d7080c38c87110d7e03e405d826b0d82069cab2888110c21ea4549426b84aa10c454083071f623fc49488d010955080e13682030e2e1c0c05d82550862129c007826f1cce398c2b2827104d60812138cb1301760954582916b04962122137cb3d0dee398c137426d84061c5c38180bb04aa10c4253800f1cce398c136901d17ae09be11d824b117909b6381800f0e2e0d0421885c10a0614cc80e826484d71b8c2b88001097e186a132c00d040a1592101c703001e080c13285c1078e10c425382551fda010429982698ae20032101c20304cb1d3c1cb42038862129c37e825504ca0c64134820309c219944f2864310321f740208f3106e20c847e542698df610c425380bb0c9a09543198b131cba11a44a84265878e2ae2125c41b0c9a18cc40687d710e621e421d91490496046212cc64d0c664e0c43e88110a8e4522124c165042d02ee57180bb099a02ec1328ae5086211da05dc26515ca0954319843101762a440308a77061e09641aa836d107656f4232888104922b7a12cc34f094e2daa05dc04104ca2b94134883b1552095431995bd10fa1ef412c80bb10fe1f6444087d115220a1453b8359052a219c2cc81650262455c13b42699552095421884a715b601042b8837115ae007c2998fc906ae2a42132c25515b219a4573826503fe2b5a132d16b22f6212435b86b3101a29dc56e91092989097e12092fa84ab10c45df4241914e3ffc11d423f8ade010211dc0412176192c84a8a9521761bb4958810f8ade2a4202ac63d040d00c61af8aa0801f)) (q (ReplayFast.packedGroup 6 0xec0258755003a38c4008840d134a357c0478e3b1afe112ca63402b802200b40158d7f003a38c40bd844b1c7500b6008802b08fa35fa015c5850b0e01246da803d1b3603d401d804b005a357c04787550f1e1ddc3a980831c660044026806b1122500444a8501079a09142d281d5037637cc0e592e50056377c09f81e11c0607ac709406b809236d401e8d9b01ea00ec025802d00d6357a041c01d1c62028c0084071809236d401e8d9b01ea00ec008804b08ce11ec6bf806b81a2023c035402d803a38c404d801d1c6200441e0802d00220074a498e30807b004400e8e31007a02c471d40698a02004400e8e31009201a46da403b803a38c401c8d9b018e00ea034c50711ca38ca01dc01d1c62004401c8d9b0076377c01b8d5f00d238e4076844d0b06243420680491b6a16a40d9839b256a38cc03883031c7a141c70986e913d501a6076840d02c213ac0d9806e802300747188d4d0b0601a471c840f002200e44868d9b02c213ac03386e50aa5004604180691c7200747188e3b09c64b1c6cd854d00d238e471a80491b6a140428980111c65020e71a80491b6a373407e808d1afe024c041408d9b9a026404680911abe039400e809f1c6102660248db501fa0074718804b0b0e16143a9876d27e2357c0728099013f51d471d409b89c638ea008c5850b060042041c0d7003a38c40248db5009601342c385850eaa01ac3c7846708d604d4719850123b101ae2c38585133501a671a83ff01c215f40348d9b003a38c40248db500d6357c04185071c66026c265946b08aa38ea04dc04900ae36d2041c0491b6a2244041879680d701246da80f50072012c02685870b0a06543d0878d0ea62244047806b1afd020e0268841185d01ae00e8e31009236d42808507283a38ca034ce350afa00f4576941b163d00f600e80c71c61007600e803d1c7216042c283fb00d10196218856480c750b49918112807b018c6cd803d1c6a104c0248db500d60194709406b9c7600f471a801d1a9a16142c0806b0862113c22083b107fa38f41c683831c0638bc08a81c880d700f471a838d27fa380a01ec5850b0200741fc83b1086e357c0318d9b0bbe132c01e8431009236d407a804b009a161c2c2945f1afe482c05c808d0eaa1e8c3bb876680c716042c2801d00c638f41fe80698766132c1d884310aca38ea031c16100c601ac71a85810b0a007403483b280d701ac71985810b0a007403183b309960ec42188161086e357c96c8dcd28be35fc4e1947080d716042c2801d00c60ecc26581611a9a1464033406380d60fe41f88e351c6605840548e0300c635fc4cf80ca80c705840548e03082e01246da806302fa263470983a51be5018e2c3858301da357c0418df3049e1df40e2401d8ff21fc43f187bb0eea1e2c00e83ef00d60fec1fc83fd07e238e471a8e3d1c66018c701809b1b36027c07480ed1afe357c44a9461048a093c23386751be5026e3c6809a813f01246da85870b0605840be898d1c26253c6f9409b809236d4a00811b054e0bdca438e1280c700741f88e3307fa38f41fc8e3507de1fc43ba8e3b0a4e363411e84671abe51846bf401d8ff21ec4064801d1b3600f43f1809b1c7201246da804b009a01b40318e0303ca07640f381df1c2637cc71e8ddf12060b2c94b4063809236d4025804d0fc600f403681d5013638e400e8d9b02c21fcc0cb8e3500c635fc4c984171c7a2fcc0f18df31bbe09849724063813638e400e8d9b02c21fd43b887f10ffa00f40318e3301c603ac6af86891b9a4b1c71d40638b0a160c04f401d807a1f8c04d8e390fe21e343fe80491b6a012c02685870b0a160c07a8753011a2244280806300da039c09f8d7f1c06023c6af80eb003a384c0f5816d1c6a1024719809f88d60f5200ec0491b6a07840ed801d1bbe37cc4888e2e80c71fe43d8806301be03640708e031abe38d40f58e13013e08a46ef40e7809236d4448850128021e2c025804d00da04fc70180e71c5e06046e68bed28860a9c17c84cb21c2384a073c0e7009236d4a0080f5065a0bac7098df304c2240c9728e3d03c6377a09fcd4d03ca07640f381df1c2637cc71e8ddf290e066c2cd947306520af403986a681371f8c3c580491b6a026c6cd80f509a652e2089c507050503262c3858100c6037c06c8e031abe08a40d48dde813700f43f887e3019237343f987a30226357c04d8e3b27de04fc0708e34827f026c02693ef031e38d2089c04d0fc600f406c87f1019237343fa87710fe61e8c3ba81051afe518423381950afa38d4a558431094d03263c680491b6a012c02685870b0a114c07e85010a0e1d4c719808d012602446bf8d5f0906039495f80c9031a38bc2948df304c2415c7018e3d01be079c03640e38fc61fe40248db5009601342c18581081225040ea806d01ae038c6bf8e030442285c0b681f31c7a37cc70981c71bbd01a62658558809301a4718803d0b0e161402081131b3606240c5817f1afe38bc6e6804901a6024c07b95af0eaa1ddc1ac9416822701040348e311a9a16142c1858102064ec428085170312062c0bf86170a3e148c71c8d7f1c5e373471983fb01a6024c38787ff0fde1fcc3bc83b3282e2524a1e84cb048a380c6f99027025607b2051d4d11c7501a602080691c06062c05140cb871a384a051c3851c5d01a60348e3b0896) (ReplayFast.packedGroup 6 0xac00d800f22a600e47dd802d00523ae40058f0f000e3b9c07a803729723f0c3c385ed0ee651b4748403980363f040058f0f0a0e00dc0038ee70016273478740378912006c7e080071dce132c91e84d31f86112c0248336805b00a475c801b1f82002c78780071dce119c016847905b63eea016c00f00363f040038ee700163c3c2988535139900a6007801b00523eec8a9801b1f82002c787850701d211f400d80071dce002c7878fc3139a48f422585dc8053003c00d80071dce002c78784830052454c074840709523f0c225923d139900a6241801b1f82002c78780071dce03d40a285010a5a50747dc811d0f0e1fdc8a980e9080e52642548391086203fa007c0071dce00a40058f0f001e0a9c6394029805a006c7e0852f163d006e00d8029000e3b9c0058f0f139a4ffc28082fd0c0a3e5a016c00b1e1e001c02b8ee6803700b4014801b1f7e002c78780071dce03d40a2804b26520fcc1fc8fbb1f72144c01e854c805b006c0708fbe8053132c0038ee700363efc0058f0f01ea051401c854d0a0204d46398793054e144c7dd83bd060a04f200dc01b1e56104c7e18d8d1d22002c78780071dce03d40a2802d09960474090878108621dd4014402d8826006c795800b1e1e3f0c6c68e910486013a014c41313aa129c1558e9108ce00b200dc01b0a0200a420980071dce002c787855702c63e5c9e68c728053001c773800b139e3c3a00dc413008206147db801b099614dc340401b9f6e002c78780071dce4ffc1738f9703d60dfa003c01b000e0ed47e040078036001c7dc84ef1f85001e295802b000e006c265800b1e1e051c1d383fb00523dd40758037007e3e5c0af80430d5e061c7dd91530a0e0e4c5da947d1e5610c496940439f8a078c0ee8f451ebe0b2c517403f800e07841148f448053037c01b81e500523e5a01bc52b000e002c7878147009650643c9803722a63f0ca698f2b1b1a03f4203942d1f7500de0058f0f028e012ca0c948e8053079c0ef81d91e8a3d7c16580292335001e00d800b1e1e3a4406c8fc309ce13bc7e08fb907f601648a980371e5603f4048803f0086000c1c68f9702be001c7dd942d0f1e443405740078006538c23c8407000e079c0ec8fc50b763d7a003c00b1e1e051c02580070862305c2544043807e006c7e184e700b2454c7e084ef1f720fec74880d90996002c7878147009603bc02185071f7611e4203852707ca06f42548fc507223e5c21881e91389010e01f8e91006e3cac048800b1e1e03f4229878f0f3605ac18c800c807f3a4401b8f2b00163c3c00d8fc309ce3f042778fb907f6036426581470096140422987930f2e506442081d50a860c2401f403780363f0c273805922a613bc7dc8fc11d22132c0058f0f020a3ae40218041030a3edc1c28f7501de149c01b90451f75010e0058f0f08f252b4233847928c203747dd401b809a3cac0218fc100163c3c7e1805922a6006c748804f0a02045a027c4530f1e4434032842c809b4f0407c8fc31312159a00dcc4904ee006a021c54d1c861454033403fa7c63e5a01ec4e31f8500ae06c803d1d21002e005802b0c4e3edc0ad838527ba3dd2015c04d0081002e03485010a2e148c7e08fbb02aa013c1fa80631dce00e40058f97007e01ac748802b008601742a08839060a4f92015cfc107ea013c0aa8e4322a63f0c4f3809500da3ae4218844b29563ee491e87710fea00aa036cf971dce00e47e082cf01de3f145a781e924d226f491e406b807e002c7cb80631dce00e428b8fc10a463eec1fa804f0a0201a4035915326963f0c75c845129a63cac07b838d1eea0b3c7e28b4f2976447c3bc923d253e119c4d2406b9f820fd428089a30087132c31d403f809a002e0ad80631dce145c7e085231f760fd402781550a0201a4020817f03163cac7db800b01ee0e148a98f75008602a47dc923d1f8a00fc51285e3223d018e721806300d605043148fc280d7040c28f85251c8601a428085171f82148c7dd83f500c604ac265818b13463edc8a98fc3070a18a47ba86a701de06f415f8d0080d3038406c80d31f7e3a449a58eb880c70564081813b009b062c1e24049a06615aa01bc14b0a0e3ee47e283f7006e012c0248f7500c617342cf87f10fc61ff414182ad0b5616bc2ec84671ebe0134036406380963f147dc850702960fdc01b80630ffa20dc2a185e301b21d5a031c0491eea0fdc01b8283055a16ac2d785cf0ba2119c7af9269009b2f9c0688eb880930fdc01b80db03ce1d843ab92690fe61ff42e685cf050500f672180e101be034c7df8f751d72517c3228443043e1dfc12e93d8807701d4ad6402da8c23ae2014cfc50652066c2cd81f11c8603cc0868f0f005a00a43538995290e512c2d58fc100c63eea014c19b1f8a07c401681b70b220ca4721859b021a3c3c1698ee700520e9c720801109661a94261813328e617ac7e0923d1f7604dc283859f1042301a016ce4306520b4c773859b021a3c3c0a280f30052066c0d182f5074e0a9c15e82cd098604cca3985eb1f8248f47dd858f023e188c1c985070f021e1c3c587fd0fee210438783b3050e150a015c39307e20eba00ec415094a01ba008c0491b6a00f46cd80f5005638e403480770f1e00747188011081a160c016846707b238cc0388ea91abd00b62c28587009236d401e8d9b01ea))) (q (q (ReplayFast.packedGroup 6 0x145898acf157208cc59e4065806a17d4006802500e2099c2b2807d107607f4032805880fb09dc39a864306a204e413380f9006a1bf44f295610d161a9c26182d900e6022c05286150aed01c60128069807e0014020857300150196005806500c614cc19384b906462b82033c8a3034a1592022c0250c860d4413386fd013a4fbc05c929101d6287a012c035004a001401f82670ac2045c02c86fd2b56084c00686d1008a0174034806715aa2bcc57787c305c22094240883b113e21cc16a4067806a003425c86f90da2001401f835100b201c403395be80e307f456e4069ab56099c2b0835101f2190c37e920f00be06d4a6b92ab077207ec806820b042249bc370875f036101768bc8aea808b001401f80f900b200d4321804515d62c441f184ff00d22c32022c6d109ea33a48b2887715e6211c597865d01f5009602c803516260174571802504ce1584022402596260174571803500b20094022caf5022e13cc59a40258d8215841e38ab9137e01743608025167a158401a8b35003e45cc1e38ab900e220ec4f2804500b24ed414440458ac21b0437e843f21ea01140504071807e086c9cf405d804a07f459e402596261bf4393805d15c61f0c41d8bc111721f6401295ab03590096393834f245a53c434a802480bb00d458995e1160900d602085710069011e1b79008806b00d401f800516262cf4550835f008e256457a404780b200fc0028b3d16262a841af8b350e9e011c8b98ace804b0d3c8048199017a083c01240358082186413b400b81062cd2002c041000a15cc01a8ad90ae22b5c37c800500820f6c803853309722264422800b10f6181c43580968017001402083db200e2264422800b042e05948584035800a01041ed800b0ae200d48038899108a0174002804107b615c401a900711421d6c27f8b10806b119c002800b160600d4000883b02ee2b0a02ec41f227e09249d0400b8016016455b805d001a401c450875b00e213fc5544071808215cc002405d808215c4002400b80b2002c02e8041000a506c1a1830705261bec18c86b10ae2007c00686d1096a1344117405d84122a7a005c30705260014153804100ba01c436890071132225c3ec87cd286220ec1b8830f153e0d5c03e91351f223e8409881b90e2e002a038c319000a09a4020405d800a01042b983430d620a4c18382a700820c640028571001a401c44c87c7056e068c15c8897105a14cc368801f010a017425c8071202a2baa042c4a7177e0c3c7d3407d86ae166202ec25b0a160d5c9ff4005854e010404886cd000a579c44b8fff00ba0c645a6821b0d6209d45e3810f0129017602e926c800b0a9c10d80910d9a1ac42e580050632303c03e855511c2068c0429087153500160208091000a02542b78676812b016404886b1012a003454685332451025615380410122196441d8657061e016404a8a97152a2a440968461151d025632c883b06d61d3c4b94005854e010410d805901221b34358809928360014299811705822bec54a8729042e0a4445d81650ac61f2446589cd1586576c15c400581220264a0d85cb000a025455a85d3156d025611f809481331b3480288971ffe4daa04ac0910d9a1ca445c8845054e010410b8165061e02449ce874f12e62a5c2df8a90800b0a9c020821b01221b3437e86e50e5222ec430900512d614ac002821703321b0425f86a714260f840d04005a4b22aac3a791730009024615386a9154a303c2148abc811b1b4425c822c80e302345898b0d152e01c4588408f8e9e001a046c08d00fe347a046cb17161a2c4c020857316222b642b883e315f5021605985db0109020e0008ace80e30c041af87b480ab44fc02a406d868a1aac37d85fb205a4bd2035c635164d01a668b885480cf176c356912f0a0a120444c828f0346208cabc82dc80cb03c402c4063958a00045884005800a018c0a44005800a0522031c00115a500b61a9802c80bb05cc1af869680b720ec379835d1549015e364951080ab18c420f864d114a124c08c95a708e211b42bf81e701aa0fdc0e0404f897e1caa026cbbd277e2cd2025c56f0019012636b84b91916229c38585f70bfa548201fc043007e29ca021ca87150a01245448a7d008629dc01c8b671515012601c8a8b0d9a010c53b92b11176218454294f114e21afc3d48a80808729f401c8a8b11aa23640218059047e29ec36b84b91916214401f8a73009229e42b385650a5a012c320857f07e6081c0c98191107619641b0831d1a5a548445f88bb0846108441a87d10aa203f40b595af0f3a1e443b2805b03760bf414b897c809329f411f8a7b097200e45458043009220ec0268a890ac229d48b488451172216a026c03f14e600e45458a7d047e29ec25c80430dae322c453870323e615a402a8a80809300e45458a7d047e29ec02186592a42107453a856100922a22025c52d0dae4094455882f0c06541a024cb5d150d010e01c8a8b150a00fc53980431512190c337820f069e0f1c5408a870d2a054492d404380861aac5434043950a00e45458241244900fe01c885c807b08ec83f934c80732a1c01bca8500820f6c51a81ff14f615cc53b84f514f900b63d7800680572b440008b368053190c29c401b8d621d2a007c70104390026106800880171014005400580020012005cf63080a3c4c1748f9c800f) (ReplayFast.packedGroup 6 0xdc8bf901503ee00ec022c5f30cbe1f14000403b806e405c1df917f202a18f404384150e76049c8258107008d00ce04f8032806f405c005917f0d8a01142058037007615d40098000808f08c4111833d000101168bf901503ee17cc0d7800b202e1b14022803b006e16dc0ce8000808b45fc80a81f70be600f637085748077042437f8574806f40540d783bf025e167401d40338dfe023a017c65d0ae9002e80b800b097e40548bf81f7077e1b1401784fb046e00cc00986e5012a17cc20a8053153e1a744c84033877e12fc362802f09f60494380917f232e003c35383e7010e0a8404085b7033900be38084bf202a45fc0fb83bf0c7a1b142a4854b0baa01bc372800f0d4e0a840948179033a4e8c05b865f013a4acc33083310155002e80b809f001600dc047400ba2fe405436283bf202e002c295809f166a172c032857101822d4a005c4bf09f6052437f86e3001500b60c180cc805743c4a1383ed07d600cc044832b039e008200bc01924e5005600c8017002900a6009803121550066000834900860046aa49547030a0102006cec30afa3b02000c0010032022c01b8047014600440008091007e1ac414980590df600a4046800c80330064006802983fe00a200cc059000200b403380290122011c29986d1005e01a401580450d5a00642e587cb0372021414a835706020ddcab440198002024402c802b008a1ab42c0802d00ce1b442998061012e011c37d86eb1132225c422882d0116107c25c92af27424324ae6888b079e059c0b4829900322674287402b8002024401680670a6601940158493202e01c480f808a805f1b44251804500be172c44e89c710da19ecae1402d83fa00a600080a0800f18c4035400180b200bc0008029008e02540168345000e18c401e8829124e24ac58b88af114e22c412b87d710e642fc3ad804b15ce124c027404b907601043e186670186109473a8d8f00ae151c80b8d6f165a08c4115845508a237b49c28e510ade265c2c990571cf1000601480470c620d1401e8b1715a600044b1804b008100a602080290ae618c40238345105222bc45388b10f8221cc85f875b00a220ec1408869023223ba028c5730dfe19942b88743001a106443d8ad909fe2c4a014c727008e0d1441488af114e22c43eb8873217e1d6c0208573005200040318bbf11d623b4027c02300a900be0238b35153e0c041db802e808f010455c807d00a2013c55e8ab70ae6011a028cab70082014402e83db1579017603e849115710146028804f1371014655c8aa9155e01040278abd00fa02b4006804f0ae22af2027cab90d9a01f435584df156d011e027805d00a2013c023803f202e016456c86ab0c622c3468591f510fd013e023803f00b21aac91288a7217e0d1407c83bb155202b4100800d009e2aaa028c06d000201441a28aa680db07f402886ab244a090404d4051805607f40504047854e0292017c8750da61aac1a28357052a492c03687cf0fce1664177838f020201dc0c981d90f2a385c98e4017908a1d6400b40138dc601ec009804101061b842b98a9715222a740288aa08027004c3a0802f0d561adcaa38a86805f1d0400986e30d36011c59a9225114e42fc107833f02ca00ba023c7410026020c365869b0a66551c05f90090dde0d049494013813215cc3a0873f01061b840588047066602cc04880690116019c20f8012808f1a6c02340b3812201a404580671076127c83c846e81631d0434d8e1c81071b8c04180410dc602c401f8349041e1a6c1b7857315f60cfc56b8b0524e6059420f921481631a6c1a58047008102be36688ad117647a497a40ad89724594423883103de4abc237836681530a44ace40a581460d2403e4005800a3002016c005005900ae002802a814700143d740a1800a042a04fc0050549027600280ce813700141d14099800a293a04bc005123d0256002874c8123001459d408b800a2c52042c0051545020e0028b0680fb001455d4071800a2bda034c0051665019e0028ae480cb001459b4061800a248a02bc0050acd01360028b3e808b00145954037800a0d4a01ac0050ad100c6002875080532afc0008ae0804f14f48c6402586be312a009c473106611ba005c10928ae1a9a002c00b002602b402c8025006a190cad5860d007e0d3c00280270019002e00980ad00b2009401a86430dfa01c4133827700c20034013853300162b34562801f09ea2afc33187fb00524a449da8394801701c40098059004a002c5888063092a198c022400b80b200d40388061001a009400980ad004e14cc368800b04ee517c25c916b108e20c4020850b0262455a013cb13159e2cd425c8633092a22da009c0250026009c0308068804f004c0328165004a00d40188b131572009c42690e7001600fc1a188891541002e012816500b200c401a8b13004e21244068acf083a190c37e82670aca2cd4005801f0c66125433184390fba0e9c0914031806a00340b28059004a190c002803704ce0d442b2803102ea059402b81cd09ea013455f84590cc6044202bc57300c5013601381cd108e03145644031800a00dc01282670aca0d443688059006a06fc5888acd08b2009c59388470c6e25a441885cb00ae0132009c06502ca004c00295ab007d004e01a8b0516262cf4018801280cb009401a80650af2019c00695ab007e)) (q (ReplayFast.packedGroup 4 0xc3c10d81d31f423d74126800325fe2642004c01300820dbc3a2861103fe001c122800f0056001403f801f02e200b40b7801516c200342e3803500ae09440cf800305424eac115822700110056122930525fe0744010400f8176001c0ff801f048a15cc33187c50502000c195931b148a0c3c10d8990801700640574007800e01042b8800700822cd459c8065002e229c7ff936b0bee2c4403287ed0ade2b82003c04100ca000400a836f00262c442b98019003a001c38588a7217e003c0b281c30f4a2c44032803916061a845704007802a0dbc2b980652a8e001c0058368803b0074579401596722c4403280150032012200acb1100ca009400a401d80ca006400e804100ca1ad438488a7217e15cc58884b722ca2b8200ec0650d6a1c244538fff0daa2ce2003c065000e010c5818ae10d6e2c449c78064801f1574858841f1995002e31e901522fe0efc00e81af0016130c0398075016a117c20a84af01d20004a2381710081002e8bf83bf006e1b1427d801d001640542ea803d003a00dc8bf83bf0d8a13ec00590150baa06bc007802f0065003e03a800f000100ce00e917f001651e487a9017077e405416b82350e4208c4019401d801600dc80a917f03ee00740438044803b40540d7917f03ee0efc31e9479003a075c05a873a806f) (q (ReplayFast.packedGroup 3 0x1e002846700220c64122821b061e025402d80a706f206140c5818d1e4e3c3475b80fd01a6024c4aa929e800b00c40018011061e086c7138e2b00b20014003800f09262cf40268023162d001610d803f1522019c478800d15ce2b8c1af82910da6002400581910326133c00292290f9221843c3853d003601e44b6400f8326064401f86ed0cae1ca445d88b90fa221843ac800f010a025c04880610522158c5a488170d6209d417d84e502020774013400f80120064384400d8032019a004c6ab0d6e2a1a002c7d10f921b6493092e90151000e014883b0062003c05d800703fe007c122807f00820dbc00280090432) (ReplayFast.packedGroup 0 0x2000c3808005000e20ec3e1801104360c3c04a80351f61)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32128 : (runProg 6 (evenMask 217) (s32128,get4 s32128 0) p32128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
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
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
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
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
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
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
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
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h32 h46 h64 h78 h86 h91 h96 h109 h111 h112 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u22 := (R u86 Z1076 86)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32128 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1036 53),(R Z4654 u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1837 4),(R Z5366 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2726 53),Z6450,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3828,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1191 32),(R (R Z4793 u14 14) u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u111 Z2018 111),(R Z5543 u109 109),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2921 57),Z6734,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4022 u14 14) u78 78) u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u32 Z1401 32),(R (R Z4871 u14 14) u78 78),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2189,(R Z5780 u124 124),Z2189,Z2189⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7221,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z745,(R Z4314 u91 91),Z745,Z745⟩,⟨(R u32 Z1611 32),(R Z5016 u15 15),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6074,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3412,(R Z7666 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1107 86),(R Z4697 u124 124),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u53 Z1888 53),(R Z5405 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2745 117),(R Z6517 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3863,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2056,Z5657,Z2056,Z2056⟩,⟨(R u121 Z2942 121),Z6910,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4042 u14 14) u78 78),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1461,(R (R (R Z4887 u14 14) u78 78) u112 112),Z1461,Z1461⟩,⟨Z2230,(R Z5823 u109 109),Z2230,Z2230⟩,⟨Z3207,(R Z7342 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z859,Z4386,Z859,Z859⟩,⟨(R u65 Z1700 65),(R Z5045 u15 15),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,Z6142,Z2607,Z2607⟩,⟨Z3469,(R Z7704 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3732,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1127 86),(R (R (R Z4742 u14 14) u15 15) u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1952,(R (R Z5469 u91 91) u120 120),Z1952,Z1952⟩,⟨(R u117 Z2787 117),(R Z6567 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z321,Z3886,Z321,Z321⟩,⟨Z1319,(R (R Z4839 u14 14) u78 78),Z1319,Z1319⟩,⟨(R u121 Z2117 121),(R Z5704 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2978 121),(R Z7026 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4114 u15 15),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1500,(R Z4935 u15 15),Z1500,Z1500⟩,⟨Z2264,(R Z5860 u124 124),Z2264,Z2264⟩,⟨(R u111 Z3256 111),Z7520,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z935,(R Z4526 u112 112),Z935,Z935⟩,⟨Z1760,(R (R Z5219 u91 91) u124 124),Z1760,Z1760⟩,⟨Z2660,(R Z6230 u64 64),Z2660,Z2660⟩,⟨Z3540,(R Z7762 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3778,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1161,(R (R (R Z4776 u14 14) u78 78) u109 109),Z1161,Z1161⟩,⟨Z1974,(R (R Z5492 u91 91) u112 112),Z1974,Z1974⟩,⟨(R u117 Z2845 117),Z6666,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1343,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1343,Z1343⟩,⟨Z2169,(R Z5748 u120 120),Z2169,Z2169⟩,⟨(R u121 Z3036 121),(R Z7124 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4250,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1562 32),(R Z4977 u15 15),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2391,Z5990,Z2391,Z2391⟩,⟨Z3351,Z7599,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z984 4),Z4586,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,Z5283,Z1805,Z1805⟩,⟨Z2680,Z6362,Z2680,Z2680⟩,⟨Z3596,(R Z7817 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3671,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1043 53),(R Z4666 u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1853 68),Z5377,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),Z6486,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3833,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1209 86),(R (R Z4797 u14 14) u78 78),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2030,(R Z5555 u120 120),Z2030,Z2030⟩,⟨(R u57 Z2928 57),(R Z6828 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4027 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1412 32),(R (R Z4875 u14 14) u78 78),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2210 u47 47),(R Z5786 u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7242,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u111 Z749 111),(R Z4330 u91 91),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u32 (R u16 Z1618 16) 32),(R (R Z5025 u15 15) u120 120),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6086 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3418,(R Z7681 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1114 86),(R Z4714 u120 120),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u117 Z1907 117),(R Z5430 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),(R Z6530 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3874,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1294,(R (R Z4815 u14 14) u78 78),Z1294,Z1294⟩,⟨(R Z2078 u112 112),(R Z5664 u109 109),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z2946,(R Z6958 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4046 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1471,(R (R (R Z4891 u14 14) u78 78) u124 124),Z1471,Z1471⟩,⟨Z2239,(R (R Z5834 u109 109) u120 120),Z2239,Z2239⟩,⟨(R (R Z3232 u47 47) u64 64),Z7356,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z887 u22 22),Z4414,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1720,(R (R Z5052 u15 15) u120 120),Z1720,Z1720⟩,⟨Z2611,Z6162,Z2611,Z2611⟩,⟨Z3488,(R Z7722 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3738,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1131,(R (R (R Z4746 u14 14) u15 15) u78 78),Z1131,Z1131⟩,⟨Z1959,(R Z5475 u91 91),Z1959,Z1959⟩,⟨(R u53 Z2807 53),(R Z6586 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z330,(R (R (R Z3973 u14 14) u15 15) u78 78),Z330,Z330⟩,⟨Z1327,(R (R Z4843 u14 14) u78 78),Z1327,Z1327⟩,⟨(R Z2131 u109 109),Z5719,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2982 121),Z7042,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4198,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1513 32),(R (R Z4954 u15 15) u91 91),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2270,(R (R Z5869 u120 120) u124 124),Z2270,Z2270⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7545 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z942,(R Z4540 u120 120),Z942,Z942⟩,⟨Z1764,Z5234,Z1764,Z1764⟩,⟨Z2665,Z6246,Z2665,Z2665⟩,⟨Z3566,Z7782,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3786,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1167,(R (R (R Z4780 u14 14) u78 78) u120 120),Z1167,Z1167⟩,⟨Z1981,(R (R Z5504 u91 91) u120 120),Z1981,Z1981⟩,⟨(R Z2857 u120 120),(R Z6672 u64 64),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z3996 u14 14) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1349,(R (R Z4859 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2176,(R Z5757 u120 120),Z2176,Z2176⟩,⟨Z3072,Z7139,Z3072,Z3072⟩⟩,⟨⟨Z619,Z4272,Z619,Z619⟩,⟨Z1571,(R (R Z4994 u15 15) u109 109),Z1571,Z1571⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6010,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3357,Z7637,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z990 4),(R Z4606 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,Z5298,Z1815,Z1815⟩,⟨Z2690,(R Z6386 u46 46),Z2690,Z2690⟩,⟨Z3616,(R (R Z7829 u46 46) u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3680,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4681 u124 124),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u68 Z1860 68),(R (R Z5390 u109 109) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),(R Z6492 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3840,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1239 57),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2036,(R (R Z5568 u112 112) u120 120),Z2036,Z2036⟩,⟨(R u121 Z2932 121),(R Z6847 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4033 u14 14) u78 78) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2219,(R Z5812 u120 120),Z2219,Z2219⟩,⟨Z3197,Z7259,Z3197,Z3197⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z4350 u91 91),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1659,(R (R (R Z5033 u15 15) u109 109) u124 124),Z1659,Z1659⟩,⟨Z2560,Z6106,Z2560,Z2560⟩,⟨Z3425,Z7688,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1119 86),Z4730,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1924,(R Z5453 u91 91),Z1924,Z1924⟩,⟨(R u53 Z2755 53),Z6537,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3878,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1302,(R (R (R Z4819 u14 14) u78 78) u112 112),Z1302,Z1302⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5672 u109 109),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z2950 57),Z6976,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z493,(R Z4066 u15 15),Z493,Z493⟩,⟨Z1479,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1479,Z1479⟩,⟨Z2247,(R (R Z5843 u112 112) u120 120),Z2247,Z2247⟩,⟨(R Z3237 u47 47),(R Z7384 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u86 Z901 86),Z4490,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1735,(R Z5056 u15 15),Z1735,Z1735⟩,⟨Z2634,Z6182,Z2634,Z2634⟩,⟨Z3495,(R (R Z7729 u46 46) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3758,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1137,(R (R (R Z4750 u14 14) u15 15) u78 78),Z1137,Z1137⟩,⟨Z1965,(R Z5480 u91 91),Z1965,Z1965⟩,⟨(R u53 Z2817 53),(R Z6628 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z3982 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1331,(R (R Z4847 u14 14) u78 78),Z1331,Z1331⟩,⟨Z2145,(R Z5730 u109 109),Z2145,Z2145⟩,⟨(R u57 Z3002 57),Z7087,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4214,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u86 Z1544 86),(R (R Z4960 u15 15) u91 91),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R (R Z2291 u112 112) u124 124),Z5958,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),Z7567,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R Z968 u91 91),(R Z4562 u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1782,Z5257,Z1782,Z1782⟩,⟨Z2670,Z6270,Z2670,Z2670⟩,⟨Z3575,(R Z7790 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3799,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1175,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1175,Z1175⟩,⟨(R Z2001 u47 47),Z5521,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2883 u64 64),(R Z6694 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4007 u14 14) u78 78),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1364,(R (R Z4863 u14 14) u78 78),Z1364,Z1364⟩,⟨Z2181,(R Z5768 u112 112),Z2181,Z2181⟩,⟨(R Z3077 u64 64),(R Z7162 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z639,Z4296,Z639,Z639⟩,⟨Z1599,(R Z5001 u15 15),Z1599,Z1599⟩,⟨(R u111 Z2446 111),Z6030,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3375,(R Z7642 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z1006 68),Z4614,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),(R Z5311 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2716 u124 124),Z6406,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3632,(R (R Z7839 u46 46) u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1067 117),Z4686,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,(R Z5397 u112 112),Z1871,Z1871⟩,⟨(R u117 Z2741 117),Z6506,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3859,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1253 57),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2050,(R Z5585 u124 124),Z2050,Z2050⟩,⟨(R u121 Z2937 121),(R (R Z6880 u46 46) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z456,(R (R (R Z4038 u14 14) u78 78) u124 124),Z456,Z456⟩,⟨Z1447,(R (R (R Z4883 u14 14) u78 78) u112 112),Z1447,Z1447⟩,⟨Z2223,(R (R (R Z5819 u109 109) u112 112) u120 120),Z2223,Z2223⟩,⟨Z3203,(R Z7279 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R u1 Z817 1),(R Z4366 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),(R (R Z5040 u15 15) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6126,Z2585,Z2585⟩,⟨Z3441,Z7699,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3726,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1123 86),(R (R (R Z4737 u14 14) u15 15) u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z1945 u46 46),(R Z5463 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2761 53),Z6549,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3882,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1311,(R (R (R Z4823 u14 14) u78 78) u124 124),Z1311,Z1311⟩,⟨(R u57 Z2095 57),Z5693,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2954 57),(R Z7000 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4094 u15 15) u112 112),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1496,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1496,Z1496⟩,⟨Z2256,(R Z5854 u124 124),Z2256,Z2256⟩,⟨(R u111 Z3245 111),Z7495,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z917,Z4510,Z917,Z917⟩,⟨Z1744,(R Z5208 u91 91),Z1744,Z1744⟩,⟨Z2648,Z6210,Z2648,Z2648⟩,⟨Z3503,(R Z7747 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3762,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1153,(R (R Z4772 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1970,(R (R Z5486 u91 91) u109 109),Z1970,Z1970⟩,⟨(R u53 Z2821 53),Z6646,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z3987 u14 14) u78 78),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1337,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1337,Z1337⟩,⟨(R Z2161 u46 46),Z5738,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3012 57),Z7112,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4234,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1555 32),(R (R Z4965 u15 15) u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2316 u46 46) u47 47),Z5978,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3331,(R Z7584 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z976 4),(R Z4574 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1790,Z5266,Z1790,Z1790⟩,⟨Z2675,Z6350,Z2675,Z2675⟩,⟨Z3591,(R Z7802 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3806,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1179,(R (R Z4789 u14 14) u78 78),Z1179,Z1179⟩,⟨(R u111 Z2008 111),Z5531,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2916 57),(R Z6712 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4015 u14 14) u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1396,(R (R Z4867 u14 14) u78 78),Z1396,Z1396⟩,⟨Z2185,(R Z5773 u112 112),Z2185,Z2185⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7187 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4303 u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5009 u15 15) u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R (R u111 (R Z2450 u109 109) 111) u112 112),Z6050,(R (R u111 (R Z2450 u109 109) 111) u112 112),(R (R u111 (R Z2450 u109 109) 111) u112 112)⟩,⟨Z3385,Z7655,Z3385,Z3385⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4638 u109 109) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1831 4),(R Z5333 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2722 53),Z6426,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3639,(R (R Z7851 u46 46) u64 64),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1038 53),(R (R Z4658 u112 112) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1838 4),(R Z5369 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),Z6453,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3829,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1200 32),(R (R Z4794 u14 14) u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u111 Z2021 111),(R Z5544 u112 112),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2922 57),(R Z6747 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4023 u14 14) u78 78) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1404,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1404,Z1404⟩,⟨Z2193,(R (R Z5783 u120 120) u124 124),Z2193,Z2193⟩,⟨Z3158,(R Z7223 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u111 Z746 111),(R Z4322 u91 91),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R (R Z5017 u15 15) u120 120),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6077,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3413,(R Z7672 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1108 86),(R Z4698 u124 124),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u53 Z1891 53),(R Z5421 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2747 117),(R Z6518 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3866,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2057,(R Z5660 u124 124),Z2057,Z2057⟩,⟨(R u121 Z2943 121),(R Z6916 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z476,(R (R Z4043 u14 14) u78 78),Z476,Z476⟩,⟨Z1464,(R (R (R Z4888 u14 14) u78 78) u112 112),Z1464,Z1464⟩,⟨(R u111 Z2233 111),(R (R Z5824 u109 109) u120 120),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3208,Z7344,Z3208,Z3208⟩⟩,⟨⟨Z864,Z4398,Z864,Z864⟩,⟨(R u65 Z1703 65),(R (R Z5047 u15 15) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2608,Z6146,Z2608,Z2608⟩,⟨Z3470,(R Z7708 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3733,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1128 86),(R (R (R (R Z4743 u14 14) u15 15) u78 78) u109 109),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1954,(R (R Z5470 u91 91) u124 124),Z1954,Z1954⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6568 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z327,Z3950,Z327,Z327⟩,⟨Z1320,(R (R Z4840 u14 14) u78 78),Z1320,Z1320⟩,⟨(R u121 Z2119 121),(R Z5705 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2979 121),(R Z7030 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z546,(R Z4119 u15 15),Z546,Z546⟩,⟨(R u32 Z1501 32),(R (R Z4937 u15 15) u91 91),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2266,(R Z5864 u120 120),Z2266,Z2266⟩,⟨(R u111 Z3257 111),(R Z7521 u64 64),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z938,Z4529,Z938,Z938⟩,⟨Z1761,(R Z5220 u91 91),Z1761,Z1761⟩,⟨Z2661,(R Z6232 u64 64),Z2661,Z2661⟩,⟨Z3548,(R (R Z7765 u46 46) u64 64),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3780,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1163,(R (R (R Z4777 u14 14) u78 78) u112 112),Z1163,Z1163⟩,⟨Z1975,(R Z5494 u91 91),Z1975,Z1975⟩,⟨(R u117 Z2846 117),(R Z6669 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1344,(R (R (R Z4856 u14 14) u78 78) u124 124),Z1344,Z1344⟩,⟨Z2173,(R Z5749 u120 120),Z2173,Z2173⟩,⟨(R u121 Z3037 121),Z7126,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4254 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1564,(R Z4991 u15 15),Z1564,Z1564⟩,⟨(R (R Z2395 u109 109) u112 112),Z5994,(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3352,(R Z7601 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z986 4),(R Z4594 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,(R (R Z5289 u109 109) u124 124),Z1808,Z1808⟩,⟨Z2681,Z6377,Z2681,Z2681⟩,⟨Z3613,Z7821,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3672,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4674,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1854 68),(R Z5378 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2734 53),(R Z6489 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3835,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1211 86),(R (R Z4798 u14 14) u78 78),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2032,(R (R Z5559 u109 109) u112 112),Z2032,Z2032⟩,⟨(R u57 Z2929 57),Z6833,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4028 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1418,(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),Z1418,Z1418⟩,⟨(R Z2212 u47 47),(R Z5794 u109 109),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7244 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u111 Z750 111),(R Z4334 u91 91),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u32 (R u16 Z1620 16) 32),(R (R Z5026 u15 15) u124 124),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6094,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3420,(R Z7683 u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1116 86),(R Z4718 u120 120),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u117 Z1909 117),(R Z5444 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2752 117),(R Z6531 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z225,Z3875,Z225,Z225⟩,⟨Z1296,(R (R Z4816 u14 14) u78 78),Z1296,Z1296⟩,⟨(R Z2079 u120 120),(R Z5668 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2947 57),Z6964,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z490,(R (R Z4047 u14 14) u78 78),Z490,Z490⟩,⟨Z1473,(R (R Z4892 u14 14) u78 78),Z1473,Z1473⟩,⟨Z2242,(R (R Z5835 u109 109) u124 124),Z2242,Z2242⟩,⟨(R Z3233 u64 64),(R Z7361 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z888,Z4418,Z888,Z888⟩,⟨Z1726,(R (R Z5053 u15 15) u120 120),Z1726,Z1726⟩,⟨Z2613,(R Z6166 u64 64),Z2613,Z2613⟩,⟨Z3489,(R Z7723 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3739,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1132,(R (R (R (R Z4747 u14 14) u15 15) u78 78) u120 120),Z1132,Z1132⟩,⟨Z1961,(R (R Z5477 u91 91) u120 120),Z1961,Z1961⟩,⟨(R u53 Z2808 53),Z6594,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z332,(R (R (R Z3974 u14 14) u15 15) u78 78),Z332,Z332⟩,⟨Z1328,(R (R Z4844 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2136,(R Z5721 u120 120),Z2136,Z2136⟩,⟨Z2999,(R Z7052 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z555 4),Z4206,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u86 Z1531 86),(R (R Z4956 u15 15) u91 91),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2272,(R Z5871 u120 120),Z2272,Z2272⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7556 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R Z964 u91 91),(R Z4542 u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1765,Z5247,Z1765,Z1765⟩,⟨Z2666,Z6250,Z2666,Z2666⟩,⟨Z3570,(R Z7783 u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3787,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1169,(R (R (R Z4781 u14 14) u78 78) u124 124),Z1169,Z1169⟩,⟨Z1984,(R (R Z5505 u91 91) u120 120),Z1984,Z1984⟩,⟨Z2878,(R Z6673 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4001 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1358,(R (R (R Z4860 u14 14) u78 78) u109 109),Z1358,Z1358⟩,⟨Z2177,Z5759,Z2177,Z2177⟩,⟨(R Z3073 u64 64),(R Z7151 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4274,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1593,(R (R Z4995 u15 15) u112 112),Z1593,Z1593⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z6014 u46 46),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3359,Z7638,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z999 68),(R Z4609 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1816,(R Z5308 u120 120),Z1816,Z1816⟩,⟨(R (R Z2713 u120 120) u124 124),Z6394,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3617,(R Z7832 u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3682,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1062 117),(R Z4682 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1862 68),(R Z5392 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2738 117),Z6493,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3841,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2038,(R Z5570 u112 112),Z2038,Z2038⟩,⟨(R u121 Z2933 121),(R Z6862 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u111 Z2220 111),(R Z5813 u120 120),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3198,(R Z7261 u46 46),Z3198,Z3198⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R Z4354 u91 91) u120 120),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u1 Z1663 1),(R (R Z5034 u15 15) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6114,Z2576,Z2576⟩,⟨Z3427,Z7691,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3721,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1120 86),(R (R (R Z4734 u14 14) u15 15) u78 78),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1925,(R Z5454 u91 91),Z1925,Z1925⟩,⟨(R u53 Z2756 53),Z6541,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3879,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1305,(R (R Z4820 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2083,(R Z5687 u112 112),Z2083,Z2083⟩,⟨(R u57 Z2951 57),(R Z6981 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4078 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1481,(R (R Z4896 u14 14) u78 78),Z1481,Z1481⟩,⟨Z2248,(R Z5845 u112 112),Z2248,Z2248⟩,⟨Z3242,Z7386,Z3242,Z3242⟩⟩,⟨⟨(R u86 Z903 86),(R Z4498 u120 120),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1736,Z5198,Z1736,Z1736⟩,⟨Z2635,Z6190,Z2635,Z2635⟩,⟨Z3498,(R Z7732 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3759,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1143,(R (R Z4768 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1966,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1966,Z1966⟩,⟨(R u53 Z2818 53),Z6630,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z3984 u14 14) u78 78),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1334,(R (R Z4848 u14 14) u78 78),Z1334,Z1334⟩,⟨Z2151,(R Z5732 u112 112),Z2151,Z2151⟩,⟨(R u57 Z3003 57),(R Z7091 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z4215,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z4962 u15 15) u91 91) u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2292 u124 124),Z5962,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3317,Z7576,Z3317,Z3317⟩⟩,⟨⟨(R Z969 u91 91),Z4566,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1787,(R Z5261 u112 112),Z1787,Z1787⟩,⟨Z2671,Z6274,Z2671,Z2671⟩,⟨Z3577,(R (R Z7793 u46 46) u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3800,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1176,(R (R Z4785 u14 14) u78 78),Z1176,Z1176⟩,⟨(R Z2003 u47 47),(R Z5524 u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2884 u64 64),(R (R Z6697 u46 46) u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4008 u14 14) u78 78),Z387,Z387⟩,⟨Z1367,(R (R (R Z4864 u14 14) u78 78) u120 120),Z1367,Z1367⟩,⟨Z2182,(R Z5769 u112 112),Z2182,Z2182⟩,⟨(R Z3078 u64 64),(R (R Z7169 u46 46) u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4297 u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5002 u15 15),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u111 Z2447 111),Z6034,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3376,Z7646,Z3376,Z3376⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4622 u109 109) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),Z5312,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6409,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3633,(R Z7842 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1069 117),Z4690,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),(R (R Z5399 u112 112) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2742 117),Z6510,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3860,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2052,Z5586,Z2052,Z2052⟩,⟨(R u121 Z2938 121),(R Z6883 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4039 u14 14) u78 78) u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1450,(R (R (R Z4884 u14 14) u78 78) u112 112),Z1450,Z1450⟩,⟨Z2224,(R (R (R Z5820 u109 109) u112 112) u124 124),Z2224,Z2224⟩,⟨Z3204,(R Z7282 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z840 65),(R Z4367 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R (R Z5041 u15 15) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2601,Z6129,Z2601,Z2601⟩,⟨Z3443,Z7700,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3727,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1124 86),(R (R (R Z4739 u14 14) u15 15) u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z1948 u46 46),(R Z5464 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2784 117),(R Z6553 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z281,Z3883,Z281,Z281⟩,⟨Z1315,(R (R Z4824 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u57 Z2100 57),(R Z5698 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2955 57),(R Z7008 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4098 u15 15),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1497,(R (R (R Z4901 u14 14) u78 78) u124 124),Z1497,Z1497⟩,⟨Z2258,Z5855,Z2258,Z2258⟩,⟨Z3246,Z7506,Z3246,Z3246⟩⟩,⟨⟨Z922,Z4514,Z922,Z922⟩,⟨Z1746,(R Z5212 u91 91),Z1746,Z1746⟩,⟨Z2649,Z6214,Z2649,Z2649⟩,⟨Z3505,(R Z7753 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3763,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1157,(R (R Z4773 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1971,(R (R Z5487 u91 91) u109 109),Z1971,Z1971⟩,⟨(R u53 Z2822 53),Z6654,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3988 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1338,(R (R (R Z4852 u14 14) u78 78) u112 112),Z1338,Z1338⟩,⟨Z2163,(R Z5740 u124 124),Z2163,Z2163⟩,⟨(R u57 Z3013 57),(R Z7117 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4238 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1557 32),(R Z4967 u15 15),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2318 u46 46) u47 47),Z5982,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3337,Z7586,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z978 4),(R Z4578 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1799,(R Z5274 u124 124),Z1799,Z1799⟩,⟨Z2677,Z6354,Z2677,Z2677⟩,⟨Z3593,Z7806,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3823,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1180,(R (R Z4790 u14 14) u78 78),Z1180,Z1180⟩,⟨Z2010,(R Z5535 u112 112),Z2010,Z2010⟩,⟨(R u57 Z2917 57),Z6719,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4016 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1398,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1398,Z1398⟩,⟨Z2186,Z5774,Z2186,Z2186⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7214 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z742,Z4305,Z742,Z742⟩,⟨(R u32 Z1607 32),(R Z5010 u15 15),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R (R u111 (R Z2451 u109 109) 111) u112 112),Z6054,(R (R u111 (R Z2451 u109 109) 111) u112 112),(R (R u111 (R Z2451 u109 109) 111) u112 112)⟩,⟨Z3386,(R Z7656 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4642 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1833 4),(R Z5337 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2723 53),Z6430,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u53 Z1039 53),(R (R Z4662 u112 112) u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1848 68),(R Z5370 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),Z6470,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3830,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1202 32),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2022,Z5549,Z2022,Z2022⟩,⟨(R u57 Z2926 57),(R Z6763 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4024 u14 14) u78 78) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1405 32),(R (R (R Z4873 u14 14) u78 78) u124 124),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2197,(R Z5784 u120 120),Z2197,Z2197⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7226 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u111 Z747 111),(R Z4326 u91 91),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R (R Z5018 u15 15) u124 124),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6078,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3415,Z7676,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1110 86),(R Z4699 u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u117 Z1900 117),(R (R Z5424 u91 91) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2748 117),Z6526,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3868,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1282 u91 91),(R (R (R Z4812 u14 14) u78 78) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2060,Z5662,Z2060,Z2060⟩,⟨(R u121 Z2944 121),(R Z6931 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z482,(R (R Z4044 u14 14) u78 78),Z482,Z482⟩,⟨Z1469,(R (R Z4889 u14 14) u78 78),Z1469,Z1469⟩,⟨(R u111 Z2234 111),(R (R (R Z5832 u109 109) u120 120) u124 124),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3209,Z7351,Z3209,Z3209⟩⟩,⟨⟨Z879,(R Z4406 u120 120),Z879,Z879⟩,⟨Z1706,(R (R Z5048 u15 15) u124 124),Z1706,Z1706⟩,⟨Z2609,Z6150,Z2609,Z2609⟩,⟨Z3471,(R Z7711 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3735,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1129,(R (R (R (R Z4744 u14 14) u15 15) u78 78) u112 112),Z1129,Z1129⟩,⟨Z1955,(R Z5471 u91 91),Z1955,Z1955⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6578,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z328,Z3954,Z328,Z328⟩,⟨Z1325,(R (R (R Z4841 u14 14) u78 78) u109 109),Z1325,Z1325⟩,⟨(R u121 Z2123 121),Z5708,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2980 121),(R (R Z7033 u46 46) u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4190,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1504 32),(R (R Z4945 u15 15) u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2267,(R Z5865 u120 120),Z2267,Z2267⟩,⟨Z3259,(R Z7530 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z940,Z4530,Z940,Z940⟩,⟨Z1762,(R Z5221 u91 91),Z1762,Z1762⟩,⟨Z2662,Z6238,Z2662,Z2662⟩,⟨Z3550,(R Z7768 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3782,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1164,(R (R Z4778 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1976,(R (R Z5495 u91 91) u120 120),Z1976,Z1976⟩,⟨(R u117 Z2847 117),(R Z6670 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z3993 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1346,(R (R Z4857 u14 14) u78 78),Z1346,Z1346⟩,⟨Z2174,(R Z5750 u124 124),Z2174,Z2174⟩,⟨(R u121 Z3039 121),(R Z7127 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z599,Z4258,Z599,Z599⟩,⟨Z1566,(R Z4992 u15 15),Z1566,Z1566⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),Z6002,(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3353,(R Z7604 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z987 4),Z4598,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1813,(R (R Z5294 u112 112) u120 120),Z1813,Z1813⟩,⟨Z2683,Z6378,Z2683,Z2683⟩,⟨Z3614,(R Z7822 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3675,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4676,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1857 68),(R Z5382 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),(R Z6490 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z175,Z3837,Z175,Z175⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z4799 u14 14) u78 78) u91 91),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2033,(R (R Z5562 u109 109) u120 120),Z2033,Z2033⟩,⟨(R u121 Z2930 121),Z6837,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4029 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z4877 u14 14) u78 78) u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2213,Z5802,Z2213,Z2213⟩,⟨(R Z3183 u46 46),(R Z7247 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u111 Z751 111),(R (R Z4342 u91 91) u112 112),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z5027 u15 15),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6098 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3422,(R (R Z7684 u46 46) u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1117 86),(R Z4722 u124 124),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u117 Z1913 117),(R (R Z5446 u91 91) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2753,(R Z6532 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z228,Z3876,Z228,Z228⟩,⟨Z1299,(R (R Z4817 u14 14) u78 78),Z1299,Z1299⟩,⟨(R (R Z2080 u112 112) u120 120),Z5670,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z2948 57),Z6965,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4048 u14 14) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1474,(R (R Z4893 u14 14) u78 78),Z1474,Z1474⟩,⟨Z2243,(R Z5838 u112 112),Z2243,Z2243⟩,⟨(R (R Z3234 u47 47) u64 64),Z7364,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u86 Z895 86),Z4470,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1729,(R (R Z5054 u15 15) u124 124),Z1729,Z1729⟩,⟨Z2621,Z6170,Z2621,Z2621⟩,⟨Z3491,(R Z7726 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3741,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1134,(R (R (R (R Z4748 u14 14) u15 15) u78 78) u124 124),Z1134,Z1134⟩,⟨Z1963,(R (R Z5478 u91 91) u124 124),Z1963,Z1963⟩,⟨(R u53 Z2809 53),(R Z6600 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z333,(R (R (R Z3975 u14 14) u15 15) u78 78),Z333,Z333⟩,⟨Z1329,(R (R (R Z4845 u14 14) u78 78) u120 120),Z1329,Z1329⟩,⟨Z2138,(R Z5722 u124 124),Z2138,Z2138⟩,⟨(R u57 Z3000 57),Z7056,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z4210,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1533,(R (R (R Z4958 u15 15) u91 91) u109 109),Z1533,Z1533⟩,⟨(R (R Z2289 u112 112) u124 124),Z5914,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7560 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z966,Z4546,Z966,Z966⟩,⟨Z1770,Z5248,Z1770,Z1770⟩,⟨Z2667,Z6253,Z2667,Z2667⟩,⟨Z3572,(R Z7786 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3789,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1172,(R (R Z4782 u14 14) u78 78),Z1172,Z1172⟩,⟨(R Z1998 u47 47),(R (R Z5507 u91 91) u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2880 u64 64),Z6682,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4003 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1361,(R (R (R Z4861 u14 14) u78 78) u112 112),Z1361,Z1361⟩,⟨Z2178,(R (R Z5761 u109 109) u112 112),Z2178,Z2178⟩,⟨(R Z3074 u64 64),(R Z7159 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4290,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1594,(R (R Z4998 u15 15) u120 120),Z1594,Z1594⟩,⟨(R u111 Z2444 111),Z6022,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3372,(R Z7639 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4610 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1817,(R Z5309 u120 120),Z1817,Z1817⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6400 u64 64),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3619,(R Z7833 u46 46),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3683,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1064 117),(R Z4683 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1863 68),(R (R Z5393 u109 109) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2739 117),Z6494,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3854,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2044,(R Z5582 u120 120),Z2044,Z2044⟩,⟨(R u121 Z2934 121),(R Z6868 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z436,(R (R (R Z4035 u14 14) u78 78) u120 120),Z436,Z436⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z4881 u14 14) u78 78) u109 109),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2221 111),(R Z5814 u124 124),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3199,(R Z7271 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u16 (R (R Z780 u14 14) u15 15) 16),(R (R Z4358 u91 91) u124 124),(R u16 (R (R Z780 u14 14) u15 15) 16),(R u16 (R (R Z780 u14 14) u15 15) 16)⟩,⟨(R u1 Z1666 1),(R (R (R Z5038 u15 15) u112 112) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2581,Z6118,Z2581,Z2581⟩,⟨Z3428,Z7695,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1121 86),(R (R (R Z4735 u14 14) u15 15) u78 78),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1931,(R Z5458 u91 91),Z1931,Z1931⟩,⟨(R u53 Z2758 53),Z6545,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u86 Z264 86),Z3880,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1307,(R (R Z4821 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u57 Z2086 57),(R Z5691 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2952 57),Z6986,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4081 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1485,(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),Z1485,Z1485⟩,⟨Z2253,(R (R Z5850 u112 112) u124 124),Z2253,Z2253⟩,⟨(R u111 Z3243 111),(R Z7387 u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u86 Z908 86),(R Z4502 u124 124),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1738,(R Z5200 u109 109),Z1738,Z1738⟩,⟨Z2639,Z6193,Z2639,Z2639⟩,⟨Z3500,Z7735,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3760,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1146,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1146,Z1146⟩,⟨Z1968,(R (R Z5482 u91 91) u109 109),Z1968,Z1968⟩,⟨(R u53 Z2819 53),Z6634,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z3985 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1335,(R (R Z4849 u14 14) u78 78),Z1335,Z1335⟩,⟨(R Z2157 u46 46),(R (R Z5735 u112 112) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3010 57),Z7107,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4226 u112 112),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1553,(R (R (R Z4963 u15 15) u91 91) u124 124),Z1553,Z1553⟩,⟨(R (R Z2293 u112 112) u124 124),Z5966,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3319,(R Z7577 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z970,Z4567,Z970,Z970⟩,⟨Z1788,Z5263,Z1788,Z1788⟩,⟨Z2672,(R Z6278 u46 46),Z2672,Z2672⟩,⟨Z3586,(R Z7796 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3801,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1177,(R (R Z4787 u14 14) u78 78),Z1177,Z1177⟩,⟨(R u111 Z2005 111),(R Z5525 u112 112),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R Z2885 u64 64),(R (R Z6700 u46 46) u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4012 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,(R (R (R Z4865 u14 14) u78 78) u124 124),Z1394,Z1394⟩,⟨Z2183,(R (R Z5771 u112 112) u124 124),Z2183,Z2183⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7172 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4298 u120 120),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5005 u15 15) u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R u111 (R Z2448 u109 109) 111) u112 112),Z6038,(R (R u111 (R Z2448 u109 109) 111) u112 112),(R (R u111 (R Z2448 u109 109) 111) u112 112)⟩,⟨Z3382,(R Z7651 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4626 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),(R Z5318 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6422,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3635,(R Z7844 u46 46),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1104 86),Z4692,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u53 Z1879 53),(R Z5401 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2743 117),Z6513,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3861,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2053,Z5653,Z2053,Z2053⟩,⟨(R u121 Z2940 121),(R Z6900 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4040 u14 14) u78 78) u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1453,(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),Z1453,Z1453⟩,⟨Z2225,(R (R Z5821 u109 109) u112 112),Z2225,Z2225⟩,⟨Z3205,(R (R Z7289 u46 46) u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z845 65),Z4374,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z5042 u15 15),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,Z6130,Z2602,Z2602⟩,⟨Z3445,(R Z7701 u46 46),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3729,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1125 86),(R (R (R Z4740 u14 14) u15 15) u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z1949 u46 46),(R (R Z5465 u91 91) u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2785 117),Z6561,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3884,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1316,(R (R Z4825 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u57 Z2102 57),(R Z5699 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2956 57),(R Z7015 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z541,(R (R Z4106 u15 15) u120 120),Z541,Z541⟩,⟨Z1498,(R (R (R Z4902 u14 14) u78 78) u124 124),Z1498,Z1498⟩,⟨Z2259,Z5856,Z2259,Z2259⟩,⟨(R u111 Z3247 111),(R Z7511 u64 64),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z928,Z4518,Z928,Z928⟩,⟨Z1749,(R (R Z5214 u91 91) u109 109),Z1749,Z1749⟩,⟨Z2658,(R Z6218 u46 46),Z2658,Z2658⟩,⟨Z3536,Z7754,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3775,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1158,(R (R Z4774 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1972,(R (R Z5488 u91 91) u112 112),Z1972,Z1972⟩,⟨(R u117 Z2843 117),(R Z6657 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z3989 u14 14) u78 78) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1339,(R (R Z4853 u14 14) u78 78),Z1339,Z1339⟩,⟨Z2164,(R Z5744 u124 124),Z2164,Z2164⟩,⟨(R u57 Z3014 57),Z7119,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4242 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1558 32),(R Z4969 u15 15),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2319 u46 46) u47 47),Z5986,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3339,(R Z7587 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z980 4),(R Z4579 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1802,Z5275,Z1802,Z1802⟩,⟨Z2678,Z6358,Z2678,Z2678⟩,⟨Z3594,(R Z7807 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3826,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1181,(R (R (R Z4791 u14 14) u78 78) u109 109),Z1181,Z1181⟩,⟨(R u111 Z2012 111),(R Z5538 u120 120),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2918 57),Z6725,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1399 32),(R (R (R Z4869 u14 14) u78 78) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2187,(R Z5776 u124 124),Z2187,Z2187⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7215,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z743,Z4306,Z743,Z743⟩,⟨(R u32 Z1608 32),(R Z5012 u15 15),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u16 Z2472 16),Z6058,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3388,Z7658,Z3388,Z3388⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4649 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1834 4),Z5352,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2724 53),(R Z6434 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1041 53),(R (R Z4663 u112 112) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1851 68),Z5373,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2731 53),(R Z6478 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3831,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1205 u22 22),(R (R (R Z4796 u14 14) u78 78) u124 124),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2026,Z5553,Z2026,Z2026⟩,⟨(R u57 Z2927 57),(R Z6778 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4025 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1407 32),(R (R Z4874 u14 14) u78 78),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2198,(R Z5785 u120 120),Z2198,Z2198⟩,⟨(R Z3180 u64 64),(R Z7237 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z748,(R Z4329 u91 91),Z748,Z748⟩,⟨(R u32 Z1617 32),(R Z5019 u15 15),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6082,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3417,(R Z7677 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1113 86),Z4702,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u117 Z1903 117),(R (R Z5428 u91 91) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),(R Z6529 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3873,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1288,(R (R Z4814 u14 14) u78 78),Z1288,Z1288⟩,⟨(R (R Z2077 u112 112) u120 120),Z5663,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u121 Z2945 121),Z6953,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4045 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1470,(R (R (R Z4890 u14 14) u78 78) u120 120),Z1470,Z1470⟩,⟨Z2235,(R (R Z5833 u109 109) u120 120),Z2235,Z2235⟩,⟨Z3211,(R Z7352 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z885 u22 22),(R Z4410 u124 124),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1712,(R Z5050 u15 15),Z1712,Z1712⟩,⟨Z2610,(R Z6154 u46 46),Z2610,Z2610⟩,⟨Z3472,Z7718,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,⟨Z1130,(R (R (R Z4745 u14 14) u15 15) u78 78),Z1130,Z1130⟩,⟨Z1957,(R (R Z5474 u91 91) u112 112),Z1957,Z1957⟩,⟨Z2806,Z6581,Z2806,Z2806⟩⟩,⟨⟨Z329,(R Z3963 u124 124),Z329,Z329⟩,⟨Z1326,(R (R (R Z4842 u14 14) u78 78) u112 112),Z1326,Z1326⟩,⟨(R u121 Z2125 121),(R Z5714 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2981 121),(R Z7036 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4194 u91 91),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1507,(R (R Z4949 u15 15) u124 124),Z1507,Z1507⟩,⟨Z2268,(R Z5866 u124 124),Z2268,Z2268⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z7533,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z941,(R Z4538 u120 120),Z941,Z941⟩,⟨Z1763,(R Z5232 u124 124),Z1763,Z1763⟩,⟨Z2663,Z6242,Z2663,Z2663⟩,⟨Z3564,Z7770,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3784,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1165,(R (R Z4779 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1977,(R (R (R Z5503 u91 91) u120 120) u124 124),Z1977,Z1977⟩,⟨(R u117 Z2848 117),(R Z6671 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z3994 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1347,(R (R Z4858 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2175,(R Z5753 u109 109),Z2175,Z2175⟩,⟨Z3066,(R Z7136 u64 64),Z3066,Z3066⟩⟩,⟨⟨Z618,Z4266,Z618,Z618⟩,⟨Z1568,(R Z4993 u15 15),Z1568,Z1568⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z6006,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3355,(R Z7622 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z989 4),Z4599,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1814,(R Z5296 u112 112),Z1814,Z1814⟩,⟨Z2684,Z6379,Z2684,Z2684⟩,⟨Z3615,(R Z7826 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4678 u120 120),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1859 68),(R Z5383 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),(R Z6491 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3839,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1235,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1235,Z1235⟩,⟨Z2035,(R Z5566 u112 112),Z2035,Z2035⟩,⟨(R u121 Z2931 121),(R Z6838 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4032 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z4878 u14 14) u78 78) u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2216 111),(R Z5808 u124 124),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3196,(R Z7256 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R Z752 u80 80),(R Z4346 u91 91),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R (R Z5032 u15 15) u109 109) u120 120),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6100 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3424,(R Z7687 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1118 86),(R Z4726 u124 124),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z1919 u109 109),(R Z5452 u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2754 53),Z6533,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3877,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1300,(R (R (R Z4818 u14 14) u78 78) u109 109),Z1300,Z1300⟩,⟨(R (R Z2081 u112 112) u120 120),Z5671,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z2949 57),(R Z6970 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4062 u15 15) u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1476,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1476,Z1476⟩,⟨Z2245,(R (R Z5839 u112 112) u120 120),Z2245,Z2245⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7382 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u86 Z897 86),(R Z4486 u112 112),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1734,(R (R Z5055 u15 15) u124 124),Z1734,Z1734⟩,⟨Z2623,Z6178,Z2623,Z2623⟩,⟨Z3493,(R Z7728 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3756,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1135,(R (R (R Z4749 u14 14) u15 15) u78 78),Z1135,Z1135⟩,⟨Z1964,(R Z5479 u91 91),Z1964,Z1964⟩,⟨(R u53 Z2810 53),(R Z6626 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z334,(R (R (R Z3976 u14 14) u15 15) u78 78),Z334,Z334⟩,⟨Z1330,(R (R (R Z4846 u14 14) u78 78) u124 124),Z1330,Z1330⟩,⟨Z2140,(R (R Z5729 u109 109) u124 124),Z2140,Z2140⟩,⟨(R u57 Z3001 57),(R Z7067 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4213,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u86 Z1535 86),(R (R (R Z4959 u15 15) u91 91) u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2290 u112 112),Z5954,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R Z7566 u64 64),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R Z967 u91 91),Z4554,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1776,(R Z5251 u112 112),Z1776,Z1776⟩,⟨Z2668,Z6266,Z2668,Z2668⟩,⟨Z3574,(R Z7787 u46 46),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3797,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1174,(R (R Z4783 u14 14) u78 78),Z1174,Z1174⟩,⟨Z2000,(R Z5508 u91 91),Z2000,Z2000⟩,⟨(R Z2881 u64 64),(R Z6685 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4005 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1363,(R (R Z4862 u14 14) u78 78),Z1363,Z1363⟩,⟨Z2180,(R Z5766 u109 109),Z2180,Z2180⟩,⟨(R Z3075 u64 64),Z7161,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z637,Z4291,Z637,Z637⟩,⟨Z1595,(R (R Z4999 u15 15) u124 124),Z1595,Z1595⟩,⟨(R u111 Z2445 111),(R Z6028 u64 64),(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3373,Z7641,Z3373,Z3373⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4611 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,(R Z5310 u124 124),Z1818,Z1818⟩,⟨(R Z2715 u120 120),Z6402,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3620,(R Z7836 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3684,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1065 117),Z4685,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1864 68),(R Z5396 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2740 117),Z6497,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3858,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u57 Z1250 57),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2047,(R Z5583 u120 120),Z2047,Z2047⟩,⟨(R u121 Z2936 121),(R Z6873 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z440,(R (R (R Z4036 u14 14) u78 78) u120 120),Z440,Z440⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z4882 u14 14) u78 78) u109 109),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u111 Z2222 111),(R (R Z5817 u109 109) u112 112),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3200,(R Z7277 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z814 1),(R Z4362 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),(R (R (R Z5039 u15 15) u112 112) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2582,Z6122,Z2582,Z2582⟩,⟨Z3430,(R Z7696 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3725,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1122 86),(R (R (R (R Z4736 u14 14) u15 15) u78 78) u91 91),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1937,(R (R Z5461 u91 91) u124 124),Z1937,Z1937⟩,⟨(R u53 Z2759 53),Z6546,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u86 Z270 86),Z3881,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1310,(R (R (R Z4822 u14 14) u78 78) u120 120),Z1310,Z1310⟩,⟨(R u57 Z2089 57),(R Z5692 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2953 57),(R Z6991 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z517,(R Z4082 u15 15),Z517,Z517⟩,⟨Z1495,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1495,Z1495⟩,⟨Z2254,(R Z5852 u112 112),Z2254,Z2254⟩,⟨Z3244,(R Z7397 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z914,Z4506,Z914,Z914⟩,⟨Z1743,(R Z5201 u112 112),Z1743,Z1743⟩,⟨Z2645,Z6206,Z2645,Z2645⟩,⟨Z3501,(R Z7740 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3761,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1151,(R (R Z4770 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1969,(R (R (R Z5485 u91 91) u109 109) u124 124),Z1969,Z1969⟩,⟨(R u53 Z2820 53),(R Z6638 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z3986 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1336,(R (R Z4850 u14 14) u78 78),Z1336,Z1336⟩,⟨(R Z2159 u46 46),(R Z5737 u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3011 57),Z7109,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4230,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1554 32),(R (R Z4964 u15 15) u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2294 u112 112) u124 124),Z5974,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3323,Z7582,Z3323,Z3323⟩⟩,⟨⟨(R u4 Z973 4),Z4570,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,(R Z5265 u124 124),Z1789,Z1789⟩,⟨Z2673,Z6286,Z2673,Z2673⟩,⟨Z3589,Z7801,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3803,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1178,(R (R Z4788 u14 14) u78 78),Z1178,Z1178⟩,⟨Z2007,Z5530,Z2007,Z2007⟩,⟨(R u57 Z2914 57),(R Z6710 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4013 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1395 32),(R (R Z4866 u14 14) u78 78),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2184,(R Z5772 u112 112),Z2184,Z2184⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7176,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4302 u124 124),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5008 u15 15) u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R u111 (R Z2449 u109 109) 111) u112 112),Z6046,(R (R u111 (R Z2449 u109 109) 111) u112 112),(R (R u111 (R Z2449 u109 109) 111) u112 112)⟩,⟨Z3384,Z7654,Z3384,Z3384⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z4634 u109 109) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1828 4),(R (R Z5320 u91 91) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),Z6425,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3637,(R (R Z7845 u46 46) u64 64),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1105 86),(R Z4694 u120 120),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u53 Z1885 53),(R Z5402 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2744 117),Z6514,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3862,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1271 121),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2055,Z5654,Z2055,Z2055⟩,⟨(R u121 Z2941 121),Z6904,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z464,(R (R Z4041 u14 14) u78 78),Z464,Z464⟩,⟨Z1455,(R (R (R (R Z4886 u14 14) u78 78) u112 112) u124 124),Z1455,Z1455⟩,⟨(R u111 Z2228 111),(R (R Z5822 u109 109) u112 112),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3206,(R Z7292 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z851 65),Z4382,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R (R Z5044 u15 15) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2606,Z6140,Z2606,Z2606⟩,⟨Z3446,Z7703,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3730,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1126 86),(R (R (R Z4741 u14 14) u15 15) u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1951,(R (R Z5466 u91 91) u112 112),Z1951,Z1951⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6562,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3885,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1317,(R (R Z4838 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u121 Z2112 121),Z5701,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2977 121),(R Z7021 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4110 u15 15) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1499,(R (R Z4903 u14 14) u78 78),Z1499,Z1499⟩,⟨Z2261,(R Z5858 u120 120),Z2261,Z2261⟩,⟨(R u111 Z3254 111),Z7513,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z930,(R Z4522 u109 109),Z930,Z930⟩,⟨Z1755,(R (R Z5218 u91 91) u120 120),Z1755,Z1755⟩,⟨Z2659,Z6226,Z2659,Z2659⟩,⟨Z3538,(R Z7758 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3776,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1160,(R (R Z4775 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1973,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1973,Z1973⟩,⟨(R u117 Z2844 117),(R Z6658 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1340,(R (R Z4854 u14 14) u78 78),Z1340,Z1340⟩,⟨Z2166,(R (R Z5747 u120 120) u124 124),Z2166,Z2166⟩,⟨(R u57 Z3015 57),Z7122,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4246,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1560 32),(R Z4973 u15 15),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2320 u46 46),Z5989,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3341,(R Z7596 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z982 4),Z4582,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1803,(R Z5281 u120 120),Z1803,Z1803⟩,⟨Z2679,Z6361,Z2679,Z2679⟩,⟨Z3595,(R (R Z7814 u46 46) u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3827,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,(R (R (R Z4792 u14 14) u78 78) u112 112),Z1182,Z1182⟩,⟨Z2013,Z5542,Z2013,Z2013⟩,⟨(R u57 Z2920 57),(R Z6730 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u32 Z1400 32),(R (R Z4870 u14 14) u78 78),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2188,Z5777,Z2188,Z2188⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7220,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u111 Z744 111),Z4310,(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u32 (R u16 Z1609 16) 32),(R (R Z5014 u15 15) u112 112),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6061,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3390,(R Z7659 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z1023,(R Z4650 u112 112),Z1023,Z1023⟩,⟨(R u4 Z1836 4),(R Z5356 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),Z6442,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32128 ok32128)
