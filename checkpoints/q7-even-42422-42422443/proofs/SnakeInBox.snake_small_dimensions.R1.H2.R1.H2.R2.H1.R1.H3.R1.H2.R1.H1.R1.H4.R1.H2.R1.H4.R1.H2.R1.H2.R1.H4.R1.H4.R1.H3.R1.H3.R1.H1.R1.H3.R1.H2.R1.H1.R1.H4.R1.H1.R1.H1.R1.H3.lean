import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s35958 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227927) (lf 936839988267057190) (lf 90117)) (node (lf 1384489) (lf 1008919575289135182) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 9298239989218691383372) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041039229124) (lf 1022431477776384068) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7379454317793767374980) (lf 3227975) (lf 1044956072983199812) (lf 7379454317793767374980)) (node (lf 11879669927) (lf 112162266251316) (lf 11879669927) (lf 11879669927)) (node (lf 52232238784527) (lf 9371981935014948159574) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958091) (lf 990893082486964236) (lf 1958091) (lf 1958091))) (node (node (lf 3422773267) (lf 3441009) (lf 3422773267) (lf 3422773267)) (node (lf 134702859460757) (lf 126458467762266) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972369429) (lf 1022425976594284558) (lf 48933972369429) (lf 48933972369429)) (node (lf 16174948529) (lf 6789194534027151147028) (lf 16174948529) (lf 16174948529))) (node (node (lf 981886983751221386) (lf 15301927012) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 138551150149804) (lf 8043744285419708792884) (lf 138551150149804) (lf 138551150149804)) (node (lf 1126020317460381850) (lf 138003474546720) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007707) (lf 990893083426488346) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1204363) (lf 3162407) (lf 855780692532379696) (lf 1204363)) (node (lf 12416524453) (lf 1008923973335646294) (lf 12416524453) (lf 12416524453)) (node (lf 15638077641) (lf 9371954909019137376334) (lf 15638077641) (lf 15638077641)) (node (lf 128108608413863) (lf 124808529166416) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7453250302387237781643) (lf 3375445) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176731369614) (lf 119859250413626) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1712209) (lf 8855464099248444571744) (lf 1712209) (lf 1712209)) (node (lf 8389501005) (lf 936825694615896076) (lf 8389501005) (lf 8389501005))) (node (node (lf 83418980840614172431630340) (lf 3506553) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819259559) (lf 15436021862) (lf 12819259559) (lf 12819259559)) (node (lf 119311441748167) (lf 1022424877485293588) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056439) (lf 7969876226739257507860) (lf 2056439) (lf 2056439))) (node (node (lf 15033704600) (lf 17046757502) (lf 15033704600) (lf 15033704600)) (node (lf 4765294659) (lf 1035926878395613236) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451415) (lf 124807187578918) (lf 69825364451415) (lf 69825364451415)) (node (lf 9335178535360133824700) (lf 738678306127511584) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1105927) (lf 3391797) (lf 7969930289725995352120) (lf 1105927)) (node (lf 1400971) (lf 1026943867054456839) (lf 1400971) (lf 1400971)) (node (lf 14698537163) (lf 1144034160575987796) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642281) (lf 7305550241306580729868) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 3473755) (lf 1171471) (lf 1171471)) (node (lf 1080961228892078224) (lf 13691191372) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595533) (lf 1135033558257041510) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523751535) (lf 7969741115451901263886) (lf 8523751535) (lf 8523751535))) (node (node (lf 963853893275631750) (lf 3506559) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8120639529) (lf 927836086876094508) (lf 8120639529) (lf 8120639529)) (node (lf 66526963769431) (lf 1022431474689376278) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566565) (lf 720658410059857942) (lf 8389566565) (lf 8389566565))) (node (node (lf 55528894275619) (lf 1144008871808172039) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 1035930176930496570) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890961617) (lf 1022435874480783408) (lf 123709890961617) (lf 123709890961617)) (node (lf 17047716064) (lf 936852087324147744) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 598057) (lf 3408193) (lf 1044949475376562256) (lf 598057)) (node (lf 103915728511141) (lf 1144046255808168048) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323589) (lf 139646433427540) (lf 130306155323589) (lf 130306155323589)) (node (lf 909421) (lf 7969687071156861091852) (lf 909421) (lf 909421))) (node (node (lf 5436088337) (lf 3506533) (lf 5436088337) (lf 5436088337)) (node (lf 31339638579237) (lf 15301640276) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609906933904) (lf 1022431474018287628) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856913489) (lf 846759203250028564) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805780629) (lf 688133) (lf 10805780629) (lf 10805780629)) (node (lf 103916399583387) (lf 8855473077860397006892) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008925627905540248) (lf 1022435873004388378) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986798679) (lf 882787996645490710) (lf 7986798679) (lf 7986798679))) (node (node (lf 125906229502117) (lf 102263507550266) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 8412697194487219961932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876195) (lf 124808529936464) (lf 1876195) (lf 1876195)) (node (lf 3260681) (lf 936836689732173856) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 90119) (lf 3375389) (lf 828759094768107568) (lf 90119)) (node (lf 7046766631) (lf 113258624122958) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 1026933971449708622) (lf 7047028805) (lf 7047028805)) (node (lf 9003074083391570215076) (lf 124807723860036) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2885787659) (lf 3375437) (lf 120959567380550) (lf 2885787659)) (node (lf 11879637135) (lf 119858847760436) (lf 11879637135) (lf 11879637135)) (node (lf 114912858300559) (lf 9372081014206750490710) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056395) (lf 972880883000999948) (lf 2056395) (lf 2056395))) (node (node (lf 14161191059) (lf 3539313) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 139652607492186) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308436063486623764) (lf 138003474399246) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958515) (lf 846777894947979284) (lf 958515) (lf 958515))) (node (node (lf 1812111373) (lf 16107217008) (lf 1812111373) (lf 1812111373)) (node (lf 17114325179) (lf 9371909858729212428340) (lf 17114325179) (lf 17114325179)) (node (lf 139103322218701) (lf 1022413883442593828) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056411) (lf 103364428546074) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597587) (lf 3326247) (lf 990910677089189936) (lf 1597587)) (node (lf 15637881001) (lf 1080981567373705302) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 9371972923417646891086) (lf 5302231115) (lf 5302231115)) (node (lf 9076870067985174806694) (lf 118753900347480) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5167521805) (lf 3490133) (lf 5167521805) (lf 5167521805)) (node (lf 3288702993) (lf 131953878499386) (lf 3288702993) (lf 3288702993)) (node (lf 53331750395977) (lf 9371981940512506298464) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980517101) (lf 1044956069225103372) (lf 16980517101) (lf 16980517101))) (node (node (lf 810731505810817156) (lf 3375485) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577454247) (lf 138554572243056) (lf 16577454247) (lf 16577454247)) (node (lf 135804250415255) (lf 124809334915092) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056419) (lf 990906277163565076) (lf 2056419) (lf 2056419))) (node (node (lf 2617548835) (lf 927836090164428844) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1144013269855305780) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756520526) (lf 1130522264866586662) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 14093884496544902529086) (lf 7674638256163890004000) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 581639) (lf 3522869) (lf 120958627856440) (lf 581639)) (node (lf 26941055131685) (lf 1035953267547095140) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 1135030259721961556) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108807751488355205353373736) (lf 639588119208902668) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13892722831) (lf 3277151) (lf 13892722831) (lf 13892722831)) (node (lf 3959840787) (lf 117661569302606) (lf 3959840787) (lf 3959840787)) (node (lf 132505178595473) (lf 1022395190134030348) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523735119) (lf 990893082621181966) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825410071) (lf 139646903238663) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 1144008871808499756) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769417) (lf 124804636852246) (lf 66526963769417) (lf 66526963769417)) (node (lf 7852564533) (lf 990888685111476246) (lf 7852564533) (lf 7852564533))) (node (node (lf 88253503491431971867082756) (lf 927840488210939956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943860034904068) (lf 9372080998813587701818) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709890896033) (lf 124806381682736) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162371) (lf 1044938478381236256) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384583) (lf 3522881) (lf 14765490270) (lf 1384583)) (node (lf 130304812916909) (lf 113261241024556) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793800333) (lf 9298140915524447191126) (lf 121509793800333) (lf 121509793800333)) (node (lf 909387) (lf 846764700271378444) (lf 909387) (lf 909387))) (node (node (lf 11879456911) (lf 3424615) (lf 11879456911) (lf 11879456911)) (node (lf 11363716797751741530132) (lf 16912449620) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6107603027) (lf 124803965763596) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510992432) (lf 990874391325884436) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14563942553) (lf 14362001413) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150620029082) (lf 1144008871808794668) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696389844703002698) (lf 1044959918455324698) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16577781975) (lf 120956346155030) (lf 16577781975) (lf 16577781975))) (node (node (lf 8412526040113556504708) (lf 1135009369000722437) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 8486511192379956658252) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 138003206340696) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 120957017243680) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548883) (lf 3522845) (lf 891816092124102704) (lf 548883)) (node (lf 3825606697) (lf 123154228576340) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 8486466157483194499150) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798886) (lf 1022435875957178438) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403029131) (lf 3490125) (lf 120960238469200) (lf 10403029131)) (node (lf 11476983951) (lf 131953475846196) (lf 11476983951) (lf 11476983951)) (node (lf 113813078204559) (lf 9371972930014716657754) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 7969849200743446724620) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 3506547) (lf 12013756563) (lf 12013756563)) (node (lf 12819308723) (lf 15033368672) (lf 12819308723) (lf 12819308723)) (node (lf 1761367) (lf 1022401787740766228) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 855787293226024980) (lf 811059) (lf 811059))) (node (node (lf 156132396138508) (lf 983047) (lf 156132396138508) (lf 156132396138508)) (node (lf 4228325409) (lf 8412724202890844700724) (lf 4228325409) (lf 4228325409)) (node (lf 138553499295948) (lf 1022425978070679588) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436586065756268) (lf 990900780007997466) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 106501) (lf 3440941) (lf 972880885953790008) (lf 106501)) (node (lf 3959775243) (lf 1026940570734198874) (lf 3959775243) (lf 3959775243)) (node (lf 6107553867) (lf 1144027563506466894) (lf 6107553867) (lf 6107553867)) (node (lf 57731273498665) (lf 15235514462) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112709673787531) (lf 3178841) (lf 112709673787531) (lf 112709673787531)) (node (lf 11216124826914660876304) (lf 113263388508236) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192721) (lf 9298194966416557129828) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906676941) (lf 675618015739559950) (lf 15906676941) (lf 15906676941))) (node (node (lf 1252013892092182534) (lf 3473789) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1107989974287270054) (lf 139654889193596) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 972895731106496662) (lf 1022405086409916438) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1859763) (lf 1044956069761974292) (lf 1859763) (lf 1859763))) (node (node (lf 87650737709102135901454371) (lf 1026915281966759980) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161633475) (lf 8265105217603160948794) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 1044959919260631078) (lf 53332690018385) (lf 53332690018385)) (node (lf 17114783935) (lf 8560081971703559094304) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1630343) (lf 3359035) (lf 120959433932868) (lf 1630343)) (node (lf 11068532859376786292772) (lf 125352379449351) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12249124497688531386436) (lf 125352379449428) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789404873) (lf 7231790286609372577804) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1140973581) (lf 3408225) (lf 1140973581) (lf 1140973581)) (node (lf 12148170915) (lf 126457662455886) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556881) (lf 1022405085738827788) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974511) (lf 990900779202691086) (lf 1974511) (lf 1974511))) (node (node (lf 5972893717) (lf 12483338298) (lf 5972893717) (lf 5972893717)) (node (lf 11585104751532957909034) (lf 9371909854331165917228) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 103972048137830297584074776) (lf 1022407285701640218) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16443547829) (lf 990893083158052886) (lf 16443547829) (lf 16443547829))) (node (node (lf 95119098552483) (lf 1035926879268028468) (lf 95119098552483) (lf 95119098552483)) (node (lf 918844288368394372) (lf 1035940071327039564) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101272225) (lf 1022424879901212728) (lf 15101272225) (lf 15101272225)) (node (lf 3416479) (lf 7674728328156437577760) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384581) (lf 3178821) (lf 990910678028714046) (lf 1384581)) (node (lf 130303739076749) (lf 123156845821996) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 9371954913417183887446) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 614443) (lf 720652912501719052) (lf 614443) (lf 614443))) (node (node (lf 14026940557) (lf 3342697) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447589) (lf 125358687682646) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586627) (lf 1022401787338113038) (lf 6107586627) (lf 6107586627)) (node (lf 16175194321) (lf 693635712783958036) (lf 16175194321) (lf 16175194321))) (node (node (lf 3959644171) (lf 14630469637) (lf 3959644171) (lf 3959644171)) (node (lf 103916399665325) (lf 918833288083767348) (lf 103916399665325) (lf 103916399665325)) (node (lf 121510733439179) (lf 1022418281220735008) (lf 121510733439179) (lf 121510733439179)) (node (lf 66527500640313) (lf 7969714100451206758426) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10847144904496058220550) (lf 112159112495180) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023109831) (lf 8855464088253328293964) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678058756990325784612) (lf 15235252318) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3326223) (lf 846777896021721124) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 103365904941104) (lf 1204357)) (node (lf 11879653543) (lf 126450682986503) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 8265123242996786741326) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777095) (lf 1022435876628267088) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476787339) (lf 3244369) (lf 127558113624158) (lf 11476787339)) (node (lf 16040583311) (lf 112162668904506) (lf 16040583311) (lf 16040583311)) (node (lf 8781587041621250719886) (lf 1080983765390327898) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584194605) (lf 990899679556829196) (lf 7584194605) (lf 7584194605))) (node (node (lf 46730922074131) (lf 3408249) (lf 46730922074131) (lf 46730922074131)) (node (lf 16577454265) (lf 15301804132) (lf 16577454265) (lf 16577454265)) (node (lf 52232641372183) (lf 1022413882368851988) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056437) (lf 103364025892884) (lf 2056437) (lf 2056437))) (node (node (lf 270353) (lf 16912449543) (lf 270353) (lf 270353)) (node (lf 175926021652512) (lf 8855464075059188760628) (lf 175926021652512) (lf 175926021652512)) (node (lf 53332690001999) (lf 124805576376356) (lf 53332690001999) (lf 53332690001999)) (node (lf 16980549821) (lf 1044956070164627482) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1155205) (lf 3211569) (lf 7969849224932702535736) (lf 1155205)) (node (lf 12550774955) (lf 1080983766262743130) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 117655797940308) (lf 13758980291) (lf 13758980291)) (node (lf 62129454227529) (lf 5460875833932270125068) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 918813498284261508) (lf 3342681) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686377) (lf 123158993305676) (lf 16174686377) (lf 16174686377)) (node (lf 101553901350691461298487312) (lf 1135032458745413732) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 15906480301) (lf 7674566188674247294990) (lf 15906480301) (lf 15906480301))) (node (node (lf 10268893331) (lf 3383707) (lf 10268893331) (lf 10268893331)) (node (lf 1107989973884518550) (lf 9371783753541599313964) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1108003719927611542) (lf 138001326981142) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389599349) (lf 846764700942467094) (lf 8389599349) (lf 8389599349))) (node (node (lf 11476983971) (lf 94566926450732) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150531) (lf 8855446063959214129210) (lf 55530505150531) (lf 55530505150531)) (node (lf 1585320401457315920) (lf 1022421580829409328) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114833121) (lf 828750298675085344) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 335889) (lf 3506491) (lf 108864268386374) (lf 335889)) (node (lf 97318390292645) (lf 1135033558861054054) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 1144040757645852756) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855486620552901755048) (lf 846759202713157644) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2214731789) (lf 3375461) (lf 2214731789) (lf 2214731789)) (node (lf 1466515) (lf 139651802185806) (lf 1466515) (lf 1466515)) (node (lf 8855446076609906966728) (lf 1022418279878557708) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718415) (lf 972855591146553358) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268893333) (lf 13825064965) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 9371927868729675431980) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123159866687688) (lf 124807187480602) (lf 123159866687688) (lf 123159866687688)) (node (lf 8121147495) (lf 103364160110614) (lf 8121147495) (lf 8121147495))) (node (node (lf 125906229436579) (lf 1144013270325116980) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878649892996) (lf 963882478497087564) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 827491) (lf 1044959920468590648) (lf 827491) (lf 827491)) (node (lf 3383707) (lf 7674737335355692335136) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646737) (lf 3293509) (lf 8560226106682844512324) (lf 1646737)) (node (lf 8707655931444491223180) (lf 11543707692) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 9371972927815693402198) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941707) (lf 846773496364531724) (lf 1941707) (lf 1941707))) (node (node (lf 1204243) (lf 3539307) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 138552827412566) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698569923) (lf 1022413881966198798) (lf 14698569923) (lf 14698569923)) (node (lf 16175177905) (lf 720657310548230164) (lf 16175177905) (lf 16175177905))) (node (node (lf 102264984453258) (lf 15033475168) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916332548268) (lf 963869282075836468) (lf 103916332548268) (lf 103916332548268)) (node (lf 1126020867820241098) (lf 1022425977802244128) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 113643491687329514818043960) (lf 990883187821690906) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15503532199) (lf 1144026464464650316) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 1035940072535146572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134705812644037) (lf 1022424880303865918) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277077) (lf 846773498109362214) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 846777896827027504) (lf 155653)) (node (lf 2751782949) (lf 1026933973664432206) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 1144026463994839116) (lf 7047028807) (lf 7047028807)) (node (lf 9003074085041039229092) (lf 1022435875822960708) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1138699) (lf 3260743) (lf 990906280519008326) (lf 1138699)) (node (lf 12819243179) (lf 113261777895476) (lf 12819243179) (lf 12819243179)) (node (lf 52232104501263) (lf 1080981566367072342) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958059) (lf 855787292689154060) (lf 1958059) (lf 1958059))) (node (node (lf 10134659219) (lf 3457393) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 131956025983066) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 1022431474152505358) (lf 48933972254741) (lf 48933972254741)) (node (lf 8892402629997261095088) (lf 846773496901402644) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 981886983751221386) (lf 15436128358) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564735) (lf 8265105214304626065460) (lf 1564735) (lf 1564735)) (node (lf 123709890977997) (lf 124805307940896) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007675) (lf 936852086921494554) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1335435) (lf 3211559) (lf 990899681972748336) (lf 1335435)) (node (lf 15637749925) (lf 1026938371845161046) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 8486529207877977800782) (lf 15638143177) (lf 15638143177)) (node (lf 135805189808295) (lf 138002668699728) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155085) (lf 3391829) (lf 1155085) (lf 1155085)) (node (lf 1071961176731336846) (lf 123157785346106) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750412365) (lf 9371972933313251541088) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389500973) (lf 990910674673270796) (lf 8389500973) (lf 8389500973))) (node (node (lf 99516071190675) (lf 3539321) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819259543) (lf 138553901154406) (lf 12819259543) (lf 12819259543)) (node (lf 119311441748119) (lf 1022425976996937748) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023651) (lf 990899680093700116) (lf 2023651) (lf 2023651))) (node (node (lf 15033704592) (lf 810742499852582956) (lf 15033704592) (lf 15033704592)) (node (lf 5033746499) (lf 9371981916323250487348) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451407) (lf 138001327112230) (lf 69825364451407) (lf 69825364451407)) (node (lf 2089087) (lf 990883188224344096) (lf 2089087) (lf 2089087)))) (node (node (node (lf 122887) (lf 3424565) (lf 990906279579484216) (lf 122887)) (node (lf 12550758563) (lf 1035951066443415557) (lf 12550758563) (lf 12550758563)) (node (lf 13893197963) (lf 1026943867054456916) (lf 13893197963) (lf 13893197963)) (node (lf 108807456308923179341512744) (lf 7674485122781442850828) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1215980696489771014) (lf 3490139) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1466419) (lf 138552156323916) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 1144040757646000230) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211023) (lf 846773496498749454) (lf 7584211023) (lf 7584211023))) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 9371873825534146887724) (lf 8120639513) (lf 8120639513)) (node (lf 66526963769429) (lf 1130517865746268182) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389566549) (lf 738672808569372694) (lf 8389566549) (lf 8389566549))) (node (node (lf 55528357437477) (lf 1144008872412823596) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926090784102505085681668) (lf 1080966173204283450) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305049) (lf 1130522265537675312) (lf 15101305049) (lf 15101305049)) (node (lf 139654890127584) (lf 972880884343177248) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 79791760605869320014184452) (lf 3440961) (lf 120960776110168) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 98967589650476) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 1144052852273938516) (lf 114912724033677) (lf 114912724033677)) (node (lf 893003) (lf 990876589812301836) (lf 893003) (lf 893003))) (node (node (lf 5436219409) (lf 3539301) (lf 5436219409) (lf 5436219409)) (node (lf 31339638579221) (lf 15435874388) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609772716176) (lf 1022435872064864268) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129722695761) (lf 7010438369321756573716) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12416393365) (lf 1089620) (lf 12416393365) (lf 12416393365)) (node (lf 105015911276699) (lf 1035922480349102124) (lf 105015911276699) (lf 105015911276699)) (node (lf 123159866572952) (lf 124809334964250) (lf 123159866572952) (lf 123159866572952)) (node (lf 17114783975) (lf 8560172038198548529174) (lf 17114783975) (lf 17114783975))) (node (node (lf 6641602578041397330052) (lf 1026922978548154426) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 981896877006602316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892579) (lf 138002669469776) (lf 1892579) (lf 1892579)) (node (lf 3293449) (lf 8560226086891635212320) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3391773) (lf 8560118009296671146032) (lf 155659)) (node (lf 3288670245) (lf 1144027563506122759) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 8043744299713359953998) (lf 5973352521) (lf 5973352521)) (node (lf 1892455) (lf 138001863393348) (lf 1892455) (lf 1892455))) (node (node (lf 1812062219) (lf 3391821) (lf 990910679236673616) (lf 1812062219)) (node (lf 12819243151) (lf 123157382692916) (lf 12819243151) (lf 12819243151)) (node (lf 131405666967751) (lf 8412724223781565628506) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056363) (lf 120958896668684) (lf 2056363) (lf 2056363))) (node (node (lf 10403111059) (lf 3359091) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 125359358771296) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974708232082422267924) (lf 124804099981326) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974947) (lf 7969822183543728963604) (lf 974947) (lf 974947))) (node (node (lf 2214764557) (lf 16107233392) (lf 2214764557) (lf 2214764557)) (node (lf 17114325179) (lf 8265123228703135580212) (lf 17114325179) (lf 17114325179)) (node (lf 123160135155916) (lf 1022418281489170468) (lf 123160135155916) (lf 123160135155916)) (node (lf 2056379) (lf 1044938477978583066) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597603) (lf 3244331) (lf 8560262124484747264048) (lf 1597603)) (node (lf 1400875) (lf 117655797940229) (lf 1400875) (lf 1400875)) (node (lf 5167996995) (lf 8855473096552094679118) (lf 5167996995) (lf 5167996995)) (node (lf 1908841) (lf 124809066037336) (lf 1908841) (lf 1908841))) (node (node (lf 5167751181) (lf 3539285) (lf 5167751181) (lf 5167751181)) (node (lf 7583703085) (lf 12483231802) (lf 7583703085) (lf 7583703085)) (node (lf 62127843418185) (lf 1144037459111116896) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177933) (lf 990873291411587086) (lf 16175177933) (lf 16175177933))) (node (node (lf 98966046916740) (lf 3391869) (lf 98966046916740) (lf 98966046916740)) (node (lf 16577454231) (lf 139654083887216) (lf 16577454231) (lf 16577454231)) (node (lf 118211661586583) (lf 138003474448404) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 936830092662407188) (lf 2056403) (lf 2056403))) (node (node (lf 2885984291) (lf 94566926155820) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 8265060181606887161914) (lf 14161584323) (lf 14161584323)) (node (lf 12913288357932669026390) (lf 124809335062566) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 14093884496544902398014) (lf 7969786161343779700768) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1171591) (lf 3178809) (lf 1044956072177893432) (lf 1171591)) (node (lf 24741897609229) (lf 1035953267681312868) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 1144037459110920276) (lf 1679437) (lf 1679437)) (node (lf 132506789404901) (lf 6051198665889813790732) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13892706443) (lf 3318163) (lf 13892706443) (lf 13892706443)) (node (lf 11289668610479358230546) (lf 119860592590926) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 123709085556937) (lf 1022398488668962828) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194343) (lf 120958896685070) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972893719) (lf 11543814188) (lf 5972893719) (lf 5972893719)) (node (lf 101716906541208) (lf 8043744281021662281772) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526963769369) (lf 137998776385558) (lf 66526963769369) (lf 66526963769369)) (node (lf 7852433461) (lf 792716004097916950) (lf 7852433461) (lf 7852433461))) (node (node (lf 88255274378863047984037892) (lf 98964972666932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907571876035) (lf 9371873843126332932172) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101304993) (lf 1044959919931719728) (lf 15101304993) (lf 15101304993)) (node (lf 3195139) (lf 7969849211738563002400) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1646727) (lf 3547567) (lf 127558114312296) (lf 1646727)) (node (lf 130304007577741) (lf 11543412780) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 9371927891819419615318) (lf 130305886822541) (lf 130305886822541)) (node (lf 909355) (lf 7674566187574735667212) (lf 909355) (lf 909355))) (node (node (lf 14026940559) (lf 3457383) (lf 14026940559) (lf 14026940559)) (node (lf 11363716797751741415444) (lf 17046683732) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 5704933443) (lf 1044959917515800588) (lf 5704933443) (lf 5704933443)) (node (lf 13577312605488510795824) (lf 846761402273316884) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14564139161) (lf 14362386518) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150619963546) (lf 8264979113515059462196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696389844703002650) (lf 1022407286104293408) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2023655) (lf 1044956069896192022) (lf 2023655) (lf 2023655))) (node (node (lf 8412526040113757855876) (lf 1135009369000722439) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 118211393151171) (lf 1008918474770874444) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731139018789) (lf 14765490275) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162383) (lf 1044956070567280672) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548899) (lf 3359011) (lf 936852088397889584) (lf 548899)) (node (lf 7046832169) (lf 123151745449991) (lf 7046832169) (lf 7046832169)) (node (lf 14027399367) (lf 963883578008715342) (lf 14027399367) (lf 14027399367)) (node (lf 108202919607636519910162470) (lf 124809335324742) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 11476770955) (lf 3457359) (lf 1044956073788506192) (lf 11476770955)) (node (lf 12819193999) (lf 12080578612) (lf 12819193999) (lf 12819193999)) (node (lf 131405532684431) (lf 1035947769116541018) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194661) (lf 990896381021896716) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161240211) (lf 3539315) (lf 14161240211) (lf 14161240211)) (node (lf 12416606375) (lf 139653010145376) (lf 12416606375) (lf 12416606375)) (node (lf 52232775721031) (lf 1022405086275698708) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 882808890990297108) (lf 679987) (lf 679987))) (node (node (lf 156132798791692) (lf 1106040) (lf 156132798791692) (lf 156132798791692)) (node (lf 4228259873) (lf 8486511179185817124916) (lf 4228259873) (lf 4228259873)) (node (lf 53332690034775) (lf 1130522264732368932) (lf 53332690034775) (lf 53332690034775)) (node (lf 208915598884980) (lf 990906277566218266) (lf 208915598884980) (lf 208915598884980)))) (node (node (node (lf 172037) (lf 3457325) (lf 120958897029176) (lf 172037)) (node (lf 10994520700901422022666) (lf 1026940570868416602) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6107521091) (lf 1008923970718318676) (lf 6107521091) (lf 6107521091)) (node (lf 66528037642343) (lf 16846127198) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112711552835723) (lf 3227993) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686313) (lf 13690896460) (lf 11879686313) (lf 11879686313)) (node (lf 101553901350691461298487368) (lf 9371981942711529554020) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 15906676909) (lf 990876589946519566) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777027746147745798) (lf 3506557) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989974287270038) (lf 810742496564248620) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1108004270019068054) (lf 1022408384944848918) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1728691) (lf 7305604289999667413014) (lf 1728691) (lf 1728691))) (node (node (lf 11208532131) (lf 1035922481221517356) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 963872582892437562) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 1022418282294476848) (lf 53332690018337) (lf 53332690018337)) (node (lf 17114718399) (lf 846777895753285664) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 139271) (lf 3391803) (lf 107764756758596) (lf 139271)) (node (lf 11068532859376786292748) (lf 1144039658604183652) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12249124497688531386380) (lf 1144039658134208596) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132506789404841) (lf 7969660049559096819724) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2214731791) (lf 3473761) (lf 2214731791) (lf 2214731791)) (node (lf 12148170899) (lf 131955220676686) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579089) (lf 1022407284762116108) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718439) (lf 990906276760911886) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825475609) (lf 12483354682) (lf 3825475609) (lf 3825475609)) (node (lf 11585104751532957909018) (lf 8265123224305089069100) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 103972048137830297449857048) (lf 1022408385213284378) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 138554908639412) (lf 828744801116946454) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 125905424130211) (lf 1080962875541815348) (lf 125905424130211) (lf 125905424130211)) (node (lf 8412634141899923931268) (lf 112158239785036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101206689) (lf 1022435875017654328) (lf 15101206689) (lf 15101206689)) (node (lf 3449251) (lf 990899680899006496) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646725) (lf 3195205) (lf 120959030509630) (lf 1646725)) (node (lf 130304812884109) (lf 125355869110316) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707800064226900869260) (lf 8486529212276024311894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 109412288176133264657432618) (lf 990882087370522636) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879587985) (lf 3359083) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447573) (lf 126458199326806) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698602707) (lf 1022405085873045518) (lf 14698602707) (lf 14698602707)) (node (lf 16175194289) (lf 846764700808249364) (lf 16175194289) (lf 16175194289))) (node (node (lf 6107389979) (lf 14630821978) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021045) (lf 9371864822732938641460) (lf 139100906021045) (lf 139100906021045)) (node (lf 121510733439131) (lf 124807187529760) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872496543863466164312) (lf 990879889286758426) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1324114368224616454) (lf 1135019264605519877) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 7896134315035445444742) (lf 1026932873280389196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076771388835266596) (lf 16845865054) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178773) (lf 990893084097576996) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 1044938479454978096) (lf 1597573)) (node (lf 12416524455) (lf 131950321729620) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 981897976518230094) (lf 14564270277) (lf 14564270277)) (node (lf 131407277777063) (lf 1130522267685158992) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624270987) (lf 3260753) (lf 13624270987) (lf 13624270987)) (node (lf 855780697633505422) (lf 113262180548666) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1071971074416656526) (lf 1144034160576233562) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389501029) (lf 882782499087351820) (lf 8389501029) (lf 8389501029))) (node (node (lf 5704425491) (lf 3424633) (lf 5704425491) (lf 5704425491)) (node (lf 12416508055) (lf 138553766936676) (lf 12416508055) (lf 12416508055)) (node (lf 103367511432038939215151174) (lf 1022418280415428628) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007267) (lf 1044938477575929876) (lf 2007267) (lf 2007267))) (node (node (lf 794657) (lf 16912539772) (lf 794657) (lf 794657)) (node (lf 175926021586976) (lf 1026919679140855860) (lf 175926021586976) (lf 175926021586976)) (node (lf 69825498701911) (lf 1044959919126413348) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980484317) (lf 6493992592248802672672) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1220741) (lf 3309873) (lf 990896383974686776) (lf 1220741)) (node (lf 11611234443) (lf 1080983766396960858) (lf 11611234443) (lf 11611234443)) (node (lf 14698520779) (lf 1144031961552699476) (lf 14698520779) (lf 14698520779)) (node (lf 62129454227497) (lf 5903597691702104670220) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686353) (lf 125358016593996) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461298454544) (lf 1144039658134372452) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9298240007367613317292) (lf 990879888481452046) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118207768879251) (lf 3408255) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 8265060173910305767468) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1022424877619511318) (lf 1777753) (lf 1777753)) (node (lf 8121131109) (lf 7305631311597431685142) (lf 8121131109) (lf 8121131109))) (node (node (lf 8338730055520019054755) (lf 1135001673023848492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042021443) (lf 9371954898024021098554) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401457315872) (lf 1022424879364341808) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 17114734817) (lf 8560118000500578123808) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 598033) (lf 3522875) (lf 972891881338503248) (lf 598033)) (node (lf 97318390292621) (lf 1144040758115811430) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 131949449314388) (lf 114912724082829) (lf 114912724082829)) (node (lf 1049465172316979368) (lf 990874390789013516) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288473613) (lf 3391845) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 14362001492) (lf 12550824099) (lf 12550824099)) (node (lf 8265082710607389065360) (lf 124807187365900) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2089199) (lf 120955809284110) (lf 2089199) (lf 2089199))) (node (node (lf 10805780631) (lf 13825515598) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559987) (lf 9371954890327439704108) (lf 105016045559987) (lf 105016045559987)) (node (lf 1008925627905540248) (lf 1022424877887946778) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147479) (lf 1044938477710147606) (lf 8121147479) (lf 8121147479))) (node (node (lf 99517413531813) (lf 1144013269854748679) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 9298122895628379537484) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 124807321976894) (lf 843875) (lf 843875)) (node (lf 3178761) (lf 990900780410650656) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384601) (lf 3342661) (lf 972885277960503364) (lf 1384601)) (node (lf 8707709976289488486540) (lf 138550008840236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 8855473100950141190230) (lf 1695823) (lf 1695823)) (node (lf 1941675) (lf 7674638245168773726220) (lf 1941675) (lf 1941675))) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 139652339056726) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569875) (lf 1022418280012775438) (lf 14698569875) (lf 14698569875)) (node (lf 16175145169) (lf 6789140490831622602772) (lf 16175145169) (lf 16175145169))) (node (node (lf 119857170497674) (lf 15033491552) (lf 119857170497674) (lf 119857170497674)) (node (lf 138551150198964) (lf 1026919677798547508) (lf 138551150198964) (lf 138551150198964)) (node (lf 1126020867820241050) (lf 1022431475360464928) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 13872496542763149099064) (lf 846773497304055834) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1368227) (lf 1144026464598868044) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 9298194953222417596492) (lf 1646665) (lf 1646665)) (node (lf 134705812644005) (lf 124809335259198) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326229) (lf 990888686185218086) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 286725) (lf 3293463) (lf 7969822198936891752496) (lf 286725)) (node (lf 3288670247) (lf 1035941172919189582) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 963883575726997582) (lf 5436416069) (lf 5436416069)) (node (lf 8707908163813707907236) (lf 1130522266879852612) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1006739467) (lf 3293511) (lf 8560226107782356140102) (lf 1006739467)) (node (lf 11879669903) (lf 12080283700) (lf 11879669903) (lf 11879669903)) (node (lf 100949364581849158054887438) (lf 9372026971011221946454) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1859787) (lf 882808890453426188) (lf 1859787) (lf 1859787))) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 14630715482) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308436063486623812) (lf 1022435872199081998) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974965) (lf 990888684977258516) (lf 974965) (lf 974965))) (node (node (lf 2214813717) (lf 15435874311) (lf 2214813717) (lf 2214813717)) (node (lf 8523341883) (lf 8486466143189543338036) (lf 8523341883) (lf 8523341883)) (node (lf 139103322218715) (lf 1044959918857977888) (lf 139103322218715) (lf 139103322218715)) (node (lf 2072827) (lf 972880883940524058) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597579) (lf 3260711) (lf 8560181059691454447664) (lf 1597579)) (node (lf 12416589993) (lf 1035945570965700694) (lf 12416589993) (lf 12416589993)) (node (lf 8560262142083443769540) (lf 8855464089352839921742) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266394310) (lf 1044959922079203408) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5167489035) (lf 3424597) (lf 5167489035) (lf 5167489035)) (node (lf 1071961176328683662) (lf 125356808634426) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843434573) (lf 8855473106447699329120) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315497005) (lf 972854491634925580) (lf 7315497005) (lf 7315497005))) (node (node (lf 810731505810817156) (lf 3187075) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12013854871) (lf 139653412798566) (lf 12013854871) (lf 12013854871)) (node (lf 135804250415303) (lf 1022431474555158548) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023635) (lf 8560172037099036901396) (lf 2023635) (lf 2023635))) (node (node (lf 123156108083344) (lf 837764097616855084) (lf 123156108083344) (lf 123156108083344)) (node (lf 97322144410151951708749891) (lf 1080962874669400116) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 69825364418639) (lf 1022424878693253158) (lf 69825364418639) (lf 69825364418639)) (node (lf 69826438225983) (lf 6789194540624220913696) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 188423) (lf 3473717) (lf 990910677626060856) (lf 188423)) (node (lf 12550758539) (lf 1035951066443415559) (lf 12550758539) (lf 12550758539)) (node (lf 14698504387) (lf 1035951066443415636) (lf 14698504387) (lf 14698504387)) (node (lf 108807751456828358694338600) (lf 7969633027961332547596) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9961593089371192508422) (lf 3539291) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959857203) (lf 139651667968076) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353743) (lf 1135039055815180400) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523735143) (lf 990888684574605326) (lf 8523735143) (lf 8523735143))) (node (node (lf 1677910037) (lf 1089543) (lf 1677910037) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 1035922479140995116) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426865737) (lf 1022435872735952918) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389566517) (lf 747680007824130070) (lf 8389566517) (lf 8389566517))) (node (node (lf 55528894308389) (lf 837768495663366196) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 9298239979323086733370) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961569) (lf 124809335144496) (lf 123709890961569) (lf 123709890961569)) (node (lf 17047617760) (lf 120958896832544) (lf 17047617760) (lf 17047617760)))) (node (node (node (lf 1187975) (lf 3473729) (lf 118759873036376) (lf 1187975)) (node (lf 130304007577765) (lf 102266124582956) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301325) (lf 8265123247394833252438) (lf 121510062301325) (lf 121510062301325)) (node (lf 892971) (lf 693631314737446924) (lf 892971) (lf 892971))) (node (node (lf 9731956877) (lf 3359079) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 16107044948) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 124809334849548) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 7305586274501646270484) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563877013) (lf 688135) (lf 14563877013) (lf 14563877013)) (node (lf 105015911211163) (lf 9371981911925203976236) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 138003474497562) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 891795195900248086) (lf 17114783959) (lf 17114783959))) (node (node (lf 8412490009117514285188) (lf 1080966174076698682) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768226848774) (lf 9371927886321861476428) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859779) (lf 118759873077336) (lf 1859779) (lf 1859779)) (node (lf 3326217) (lf 990910676015448096) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548875) (lf 3440925) (lf 855787295105073200) (lf 548875)) (node (lf 3825541157) (lf 117653516222471) (lf 3825541157) (lf 3825541157)) (node (lf 7047094345) (lf 8265105228598277226574) (lf 7047094345) (lf 7047094345)) (node (lf 57731273252903) (lf 1044959921273897028) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5033385995) (lf 3440973) (lf 972891875030270032) (lf 5033385995)) (node (lf 16040468623) (lf 125356405981236) (lf 16040468623) (lf 16040468623)) (node (lf 114912858267791) (lf 9371954915616207143002) (lf 114912858267791) (lf 114912858267791)) (node (lf 1663147) (lf 103363489021964) (lf 1663147) (lf 1663147))) (node (node (lf 12013723795) (lf 3391859) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 126458870415456) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308434414017740820) (lf 1044959917650018318) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974931) (lf 990893083023835156) (lf 974931) (lf 974931))) (node (node (lf 156132798840852) (lf 983045) (lf 156132798840852) (lf 156132798840852)) (node (lf 2089151) (lf 8412697181293080428596) (lf 2089151) (lf 2089151)) (node (lf 138553499295962) (lf 124807187562532) (lf 138553499295962) (lf 138553499295962)) (node (lf 2072701) (lf 990896381961420826) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3375405) (lf 120958090985520) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 117656804851798) (lf 3959791659) (lf 3959791659)) (node (lf 6107537483) (lf 1035941172046774350) (lf 6107537483) (lf 6107537483)) (node (lf 62129454243941) (lf 1044959922616074328) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703081) (lf 138550948364346) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192781) (lf 9372081019704308629600) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177901) (lf 5903633721598635327502) (lf 16175177901) (lf 16175177901))) (node (node (lf 98966248267908) (lf 3416479) (lf 98966248267908) (lf 98966248267908)) (node (lf 16577257623) (lf 16912449656) (lf 16577257623) (lf 16577257623)) (node (lf 135804116066455) (lf 124804502634516) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056371) (lf 990910675210141716) (lf 2056371) (lf 2056371))) (node (node (lf 3422855203) (lf 94563637493767) (lf 3422855203) (lf 3422855203)) (node (lf 13624729795) (lf 927843785873408058) (lf 13624729795) (lf 13624729795)) (node (lf 12913288357932668993614) (lf 138003474595878) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 14093884496544365527102) (lf 990888685782564896) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1237127) (lf 3277113) (lf 972881985733853246) (lf 1237127)) (node (lf 26941055082509) (lf 1080989263820882020) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 1035953265466703956) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108608659657) (lf 6789068428839538032652) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 927820697673220230) (lf 3342687) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1482931) (lf 123159127523406) (lf 1482931) (lf 1482931)) (node (lf 132505178579145) (lf 1022399588180606988) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114734831) (lf 990896381156114446) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214797333) (lf 11543830572) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 8265105209906579554348) (lf 1531963) (lf 1531963)) (node (lf 103971162662587912732344344) (lf 1044959918186889238) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980549861) (lf 846777895082197014) (lf 16980549861) (lf 16980549861))) (node (node (lf 88255274414891845003001860) (lf 981883683739484212) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311491) (lf 1008918473160163404) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101272273) (lf 124807187726392) (lf 15101272273) (lf 15101272273)) (node (lf 3227907) (lf 990896382364074016) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1187973) (lf 3359043) (lf 127555966140510) (lf 1187973)) (node (lf 103915460010125) (lf 117659287601196) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629901) (lf 8412724221582542372950) (lf 130306960629901) (lf 130306960629901)) (node (lf 811083) (lf 7969714092754625363980) (lf 811083) (lf 811083))) (node (node (lf 10805715085) (lf 3228009) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740197) (lf 119861129461846) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933395) (lf 1022398488803180558) (lf 5704933395) (lf 5704933395)) (node (lf 13577312604388730732592) (lf 7969687075554907602964) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7969822190145161576596) (lf 14362001415) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224218816401005428890) (lf 9371783757939645825076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696388194831515674) (lf 1022408385615937568) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2023639) (lf 1044917583902130198) (lf 2023639) (lf 2023639))) (node (node (lf 1368103) (lf 1026932874152804428) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 9371954907919625748556) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304280644) (lf 15235514556) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244303) (lf 846773497975144484) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 972880885416919088) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 125353251864660) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 9298122896727891165262) (lf 14564270279) (lf 14564270279)) (node (lf 108203214755541699262988326) (lf 124807858077766) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 13624254603) (lf 3178833) (lf 120960775340120) (lf 13624254603)) (node (lf 12819161231) (lf 138550545711156) (lf 12819161231) (lf 12819161231)) (node (lf 1071971074416656582) (lf 9298194960918998990938) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8389533805) (lf 7674728317161321299980) (lf 8389533805) (lf 8389533805))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308711) (lf 126459138850916) (lf 12819308711) (lf 12819308711)) (node (lf 52232775720983) (lf 1022407285298987028) (lf 52232775720983) (lf 52232775720983)) (node (lf 111830139851395718072385586) (lf 972880883537870868) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1318945) (lf 16912449541) (lf 1318945) (lf 1318945)) (node (lf 3825606689) (lf 9371954894725486215220) (lf 3825606689) (lf 3825606689)) (node (lf 53332690034767) (lf 124809335046180) (lf 53332690034767) (lf 53332690034767)) (node (lf 208915598884972) (lf 990910675612794906) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 303109) (lf 3506477) (lf 103366441812024) (lf 303109)) (node (lf 1417387) (lf 1035947769988956250) (lf 1417387) (lf 1417387)) (node (lf 6107521035) (lf 1026938369496236116) (lf 6107521035) (lf 6107521035)) (node (lf 62129454243913) (lf 127558584336488) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112711552868493) (lf 3277145) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 117661435084876) (lf 11879686289) (lf 11879686289)) (node (lf 101553310987325458780586000) (lf 9298240002412830916708) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980484301) (lf 6493974567954688507918) (lf 16980484301) (lf 16980484301))) (node (node (lf 1252047977019793414) (lf 3539325) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1107986675349635222) (lf 9371756731943835041836) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076770979996205891734) (lf 1022413882503069718) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056518695862450) (lf 990876590483390486) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11476967587) (lf 1035922479140667399) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 8412724206189379584058) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 124807187660848) (lf 53332689952801) (lf 53332689952801)) (node (lf 1148555360443678910) (lf 7969822190140798730272) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 335879) (lf 3440955) (lf 1044942878306795588) (lf 335879)) (node (lf 11068532857727317475340) (lf 1144039658738401380) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249124496039062568972) (lf 1080990361923141716) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1080992019110461640) (lf 990873291277369356) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3288473615) (lf 3490145) (lf 3288473615) (lf 3288473615)) (node (lf 1532083) (lf 13825409102) (lf 1532083) (lf 1532083)) (node (lf 132506252353737) (lf 1022408384273760268) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040911055) (lf 8560226076996030562318) (lf 16040911055) (lf 16040911055))) (node (node (lf 5972959257) (lf 13691297868) (lf 5972959257) (lf 5972959257)) (node (lf 11585104751532957843482) (lf 8412697176895033917484) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709622509769) (lf 1022413882771505178) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023543) (lf 891816090379272214) (lf 2023543) (lf 2023543))) (node (node (lf 99517413499043) (lf 98964972961844) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026930679425286276) (lf 1135019264605585484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013430876934635680) (lf 124809335210040) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3514795) (lf 882793494203629600) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253521) (lf 3227973) (lf 8560181070686570725444) (lf 1253521)) (node (lf 6936768500368374268044) (lf 126455380754476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 8855464093750886432854) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958125) (lf 738667311011233804) (lf 1958125) (lf 1958125))) (node (node (lf 14027071633) (lf 3391851) (lf 14027071633) (lf 14027071633)) (node (lf 134702859493557) (lf 131955757547606) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134467) (lf 1022407284896333838) (lf 14430134467) (lf 14430134467)) (node (lf 16175177961) (lf 7969714097152671875092) (lf 16175177961) (lf 16175177961))) (node (node (lf 120409073868947) (lf 14630469639) (lf 120409073868947) (lf 120409073868947)) (node (lf 139100906021037) (lf 8265069185507607035956) (lf 139100906021037) (lf 139100906021037)) (node (lf 121510733373595) (lf 1022421579755667488) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872496543863466164280) (lf 720660609083113498) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11342766243) (lf 1135019265209892940) (lf 11342766243) (lf 11342766243)) (node (lf 8486430125394151096454) (lf 9371972922318135263308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307766132933) (lf 127555966140515) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195157) (lf 990899681167441956) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 7969849220534656024624) (lf 1138823)) (node (lf 15637749927) (lf 8926462036) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 9298140911126400680014) (lf 15638012101) (lf 15638012101)) (node (lf 135805324288199) (lf 124809335406672) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11476885643) (lf 3293521) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176731369638) (lf 12482936890) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1071971074416623758) (lf 9372081016405773746266) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7315693645) (lf 990900779068473356) (lf 7315693645) (lf 7315693645))) (node (node (lf 5704458261) (lf 3449251) (lf 5704458261) (lf 5704458261)) (node (lf 16577405095) (lf 139653278580836) (lf 16577405095) (lf 16577405095)) (node (lf 103367511432038939215151126) (lf 124807187431444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 7969849205141493235732) (lf 2007251) (lf 2007251))) (node (node (lf 10805772432) (lf 17046741118) (lf 10805772432) (lf 10805772432)) (node (lf 175925618933792) (lf 9371972909123995729972) (lf 175925618933792) (lf 175925618933792)) (node (lf 69825498701903) (lf 1022413883576811558) (lf 69825498701903) (lf 69825498701903)) (node (lf 16980484285) (lf 7231862355198526914592) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1351813) (lf 3227955) (lf 855785090578890808) (lf 1351813)) (node (lf 1400995) (lf 119855693889626) (lf 1400995) (lf 1400995)) (node (lf 13758980235) (lf 1008926169741606996) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738633) (lf 6493893502061884063756) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 918828891447050372) (lf 3391835) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030833321) (lf 126457528238156) (lf 132503030833321) (lf 132503030833321)) (node (lf 101553901350691461164236816) (lf 9298240003512342544486) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1957999) (lf 720654012013346830) (lf 1957999) (lf 1957999))) (node (node (lf 14429659287) (lf 3441023) (lf 14429659287) (lf 14429659287)) (node (lf 8120639541) (lf 918828890037256236) (lf 8120639541) (lf 8120639541)) (node (lf 53332287348821) (lf 1130511268676403222) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131093) (lf 7969714098252183502870) (lf 8121131093) (lf 8121131093))) (node (node (lf 1351717) (lf 1144008871808172037) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1026922977675739194) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457250336) (lf 1022425978875985968) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 16980517089) (lf 855787294031331360) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 335897) (lf 3350935) (lf 120960239239248) (lf 335897)) (node (lf 95119232770189) (lf 1144040757645852679) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1144046255204073556) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110232232) (lf 675616916227932172) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5435957261) (lf 3424613) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 14630469716) (lf 12550824083) (lf 12550824083)) (node (lf 8855378520966094717072) (lf 1022424876948422668) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1958095) (lf 1044956069359321102) (lf 1958095) (lf 1958095))) (node (node (lf 12416393367) (lf 13825064967) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559963) (lf 8855464070661142249516) (lf 105016045559963) (lf 105016045559963)) (node (lf 123159866687640) (lf 1022425977399590938) (lf 123159866687640) (lf 123159866687640)) (node (lf 8523800679) (lf 990896381692985366) (lf 8523800679) (lf 8523800679))) (node (node (lf 125905692598437) (lf 918836587491065914) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630687948871) (lf 9371909871923351961676) (lf 56630687948871) (lf 56630687948871)) (node (lf 811075) (lf 124807724630084) (lf 811075) (lf 811075)) (node (lf 3211529) (lf 891800693458386976) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646745) (lf 3162439) (lf 8560262135479863541828) (lf 1646745)) (node (lf 8707709974640019669132) (lf 139649520484396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784583) (lf 1035945570093285462) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958115) (lf 990888684440387596) (lf 1958115) (lf 1958115))) (node (node (lf 1812127763) (lf 3375473) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 123159932829786) (lf 103915996881045) (lf 103915996881045)) (node (lf 981902380672499858) (lf 124807187382286) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175145137) (lf 846766899831537684) (lf 16175145137) (lf 16175145137))) (node (node (lf 119859250946194) (lf 15301640197) (lf 119859250946194) (lf 119859250946194)) (node (lf 138551150198956) (lf 98964100251700) (lf 138551150198956) (lf 138551150198956)) (node (lf 1126020867820175514) (lf 1022435873407041568) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1024123) (lf 990888685379911706) (lf 1024123) (lf 1024123))) (node (node (lf 15503515811) (lf 113255335444487) (lf 15503515811) (lf 15503515811)) (node (lf 4899528773) (lf 9371981929517390020684) (lf 4899528773) (lf 4899528773)) (node (lf 128108474179749) (lf 138003474792510) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162391) (lf 990893084231794726) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 548869) (lf 3326231) (lf 990893084902883376) (lf 548869)) (node (lf 3825541159) (lf 1080977169192976462) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 1008919572671791182) (lf 5973286981) (lf 5973286981)) (node (lf 9003056068993060733092) (lf 124809335308356) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812045835) (lf 3342663) (lf 972886377472131142) (lf 1812045835)) (node (lf 12819243175) (lf 117659824472116) (lf 12819243175) (lf 12819243175)) (node (lf 114912858300615) (lf 1144031961552978006) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859755) (lf 936852085981970444) (lf 1859755) (lf 1859755))) (node (node (lf 12013707411) (lf 3506545) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 138553095848026) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544182333624451366932) (lf 124809334865934) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 958547) (lf 792714904586289172) (lf 958547) (lf 958547))) (node (node (lf 2214813709) (lf 15436144742) (lf 2214813709) (lf 2214813709)) (node (lf 1564859) (lf 963869284357554228) (lf 1564859) (lf 1564859)) (node (lf 139103053766861) (lf 1022408385884373028) (lf 139103053766861) (lf 139103053766861)) (node (lf 2089211) (lf 120958896783386) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335443) (lf 3309863) (lf 990906279042613296) (lf 1335443)) (node (lf 15637815465) (lf 1035945571099918422) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 1026933972792016974) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 124809335472216) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3020038157) (lf 3473749) (lf 3020038157) (lf 3020038157)) (node (lf 1450033) (lf 126456320278586) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 1035951067651424352) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 120955675066380) (lf 16175177957) (lf 16175177957))) (node (node (lf 83572884127876) (lf 3219847) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819161239) (lf 16107110512) (lf 12819161239) (lf 12819161239)) (node (lf 119311441649815) (lf 1022435872601735188) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023603) (lf 990900779605344276) (lf 2023603) (lf 2023603))) (node (node (lf 123156108083344) (lf 918828890909671468) (lf 123156108083344) (lf 123156108083344)) (node (lf 13356277955) (lf 9372026952319524274228) (lf 13356277955) (lf 13356277955)) (node (lf 105785658228184424664186958) (lf 1022425978204897318) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 14093884496544902529118) (lf 846773497706709024) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 319495) (lf 3506485) (lf 8560262128882793775160) (lf 319495)) (node (lf 1417261) (lf 1080987063388209159) (lf 1417261) (lf 1417261)) (node (lf 14698504331) (lf 123153356161108) (lf 14698504331) (lf 14698504331)) (node (lf 108807751488355205487591464) (lf 990869992742436876) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1216014781417381894) (lf 3244383) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 3959840803) (lf 13825114190) (lf 3959840803) (lf 3959840803)) (node (lf 123709085573265) (lf 1144046255204139120) (lf 123709085573265) (lf 123709085573265)) (node (lf 7449927759) (lf 8560081961807954444302) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797335) (lf 126452763508743) (lf 2214797335) (lf 2214797335)) (node (lf 12416622761) (lf 94566053740588) (lf 12416622761) (lf 12416622761)) (node (lf 66526426865689) (lf 124809334931478) (lf 66526426865689) (lf 66526426865689)) (node (lf 7852564565) (lf 846773497035620374) (lf 7852564565) (lf 7852564565))) (node (node (lf 55528894341157) (lf 918833288956182580) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 1144016568390189114) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305041) (lf 138003474677808) (lf 15101305041) (lf 15101305041)) (node (lf 16913400032) (lf 103364831199264) (lf 16913400032) (lf 16913400032)))) (node (node (node (lf 1253511) (lf 3506497) (lf 1044953873423073368) (lf 1253511)) (node (lf 103915728511117) (lf 112161729380396) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 981902374564741206) (lf 130306155323533) (lf 130306155323533)) (node (lf 909411) (lf 6493974566855176880140) (lf 909411) (lf 909411))) (node (node (lf 10805715087) (lf 3408231) (lf 10805715087) (lf 10805715087)) (node (lf 11363716797751741530148) (lf 983124) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 5839167571) (lf 138003474382860) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992464) (lf 7969669061156398088212) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416458905) (lf 1106004) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029098) (lf 9372026947921477763116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909840411) (lf 124804905287706) (lf 52232909840411) (lf 52232909840411)) (node (lf 2089207) (lf 936831192174034966) (lf 2089207) (lf 2089207))) (node (node (lf 8412526037914533249156) (lf 102263507845178) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118211393167559) (lf 8412724216084984234060) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859747) (lf 124809066807384) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 972865486751203360) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286739) (lf 3490077) (lf 882808892869345328) (lf 286739)) (node (lf 7046766629) (lf 123151745449989) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 8412679181188222074958) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798918) (lf 1022431477910601798) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9597722763) (lf 3457357) (lf 8560262142076933308496) (lf 9597722763)) (node (lf 12819194023) (lf 126455917625396) (lf 12819194023) (lf 12819194023)) (node (lf 131405666967695) (lf 1026940569861783642) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224444023323630321834) (lf 1044938477039058956) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161207443) (lf 3424627) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 131956428636256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308436063486509076) (lf 1022399588717477908) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974899) (lf 8560117993903508357140) (lf 974899) (lf 974899))) (node (node (lf 156132798840844) (lf 1089656) (lf 156132798840844) (lf 156132798840844)) (node (lf 4228325425) (lf 9371927873127721943092) (lf 4228325425) (lf 4228325425)) (node (lf 138553297944780) (lf 1022424878559035428) (lf 138553297944780) (lf 138553297944780)) (node (lf 1711436586065756268) (lf 990899680496353306) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1089541) (lf 3391789) (lf 1044956071641022512) (lf 1089541)) (node (lf 3959775267) (lf 1144031962022789206) (lf 3959775267) (lf 3959775267)) (node (lf 5167996939) (lf 9371981930616901648462) (lf 5167996939) (lf 5167996939)) (node (lf 66527500755045) (lf 1130531064315183192) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95117487743115) (lf 3424599) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703057) (lf 139650460008506) (lf 7583703057) (lf 7583703057)) (node (lf 62127843418129) (lf 1035953266674679908) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980484325) (lf 990874390923231246) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (node (lf 855785096216887446) (lf 17046683768) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1108004270019068102) (lf 1044959918052671508) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1859795) (lf 120956211937300) (lf 1859795) (lf 1859795))) (node (node (lf 2886000675) (lf 981879285692973100) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 102262635135034) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 124805710594086) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 792721501656055840) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1368199) (lf 3326265) (lf 972885284268736580) (lf 1368199)) (node (lf 11068262641749675245580) (lf 125353252028516) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388872717) (lf 1080989262411497556) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608659625) (lf 846758103201513484) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1187857) (lf 3375457) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 125358150811726) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353741) (lf 1022401787203895308) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194319) (lf 990899679691046926) (lf 16175194319) (lf 16175194319))) (node (node (lf 3825410069) (lf 12080685108) (lf 3825410069) (lf 3825410069)) (node (lf 34638576050203) (lf 9298122878036193493036) (lf 34638576050203) (lf 34638576050203)) (node (lf 103972048106303450790821912) (lf 1022405086678351898) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980549813) (lf 7969822184643240591382) (lf 16980549813) (lf 16980549813))) (node (node (lf 88255274414894044227608580) (lf 1026919680013271092) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 125907840344261) (lf 1026932871938080844) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709622460577) (lf 1022421581366280248) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326211) (lf 855771896439357472) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1253509) (lf 3424579) (lf 990906279982137406) (lf 1253509)) (node (lf 130304812884133) (lf 119858310889516) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 8855446079352376918102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811051) (lf 990879888347234316) (lf 811051) (lf 811051))) (node (node (lf 11879456909) (lf 3309929) (lf 11879456909) (lf 11879456909)) (node (lf 103915996995749) (lf 123159664394326) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107619411) (lf 1022399588314824718) (lf 6107619411) (lf 6107619411)) (node (lf 16175194345) (lf 990876590349172756) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269787) (lf 14362402902) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 8265060178308352278580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825607806998102042) (lf 1022413883174158368) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 66528440164409) (lf 846764701210902554) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1324080283297005574) (lf 1035940073407561804) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 127008023044291) (lf 8486529206778466173004) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280612) (lf 16846127292) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260687) (lf 990888686051000356) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 120958896963632) (lf 1138821)) (node (lf 11342766245) (lf 126452763508820) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 9371909873022863589454) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563297027211302) (lf 1044959921408114758) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403045515) (lf 3211601) (lf 1044956074325377112) (lf 10403045515)) (node (lf 16040386703) (lf 139650057355316) (lf 16040386703) (lf 16040386703)) (node (lf 936862535504150670) (lf 9371981937213971415130) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584194637) (lf 7969876222341210996748) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220629) (lf 3375481) (lf 1220629) (lf 1220629)) (node (lf 12819308695) (lf 131956697071716) (lf 12819308695) (lf 12819308695)) (node (lf 48934106488855) (lf 1022408384810631188) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 120958896734228) (lf 2023669) (lf 2023669))) (node (node (lf 270361) (lf 16912523388) (lf 270361) (lf 270361)) (node (lf 175926021652528) (lf 8486529193584326639668) (lf 175926021652528) (lf 175926021652528)) (node (lf 69825498701915) (lf 138003474579492) (lf 69825498701915) (lf 69825498701915)) (node (lf 16980549853) (lf 120956614590490) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 565253) (lf 3522861) (lf 1044938479991849016) (lf 565253)) (node (lf 11611234467) (lf 1035947770123173978) (lf 11611234467) (lf 11611234467)) (node (lf 13893214411) (lf 1035945568885194836) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642341) (lf 127558583386206) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 774698310208405636) (lf 3293529) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174686381) (lf 119860458373196) (lf 16174686381) (lf 16174686381)) (node (lf 101553901283135817486237712) (lf 9372026978707803340900) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980484269) (lf 6789122473134578204686) (lf 16980484269) (lf 16980484269))) (node (node (lf 1252047976952643590) (lf 3359103) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1107989974287171734) (lf 8264979109117012951084) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1108004270018969750) (lf 124807187447830) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2007157) (lf 6789122477532624715798) (lf 2007157) (lf 2007157))) (node (node (lf 12013838499) (lf 1080958477495304236) (lf 12013838499) (lf 12013838499)) (node (lf 46734412128323) (lf 8486511182484352008250) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332287299617) (lf 138001327194160) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114833137) (lf 990893083829141536) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 204817) (lf 3473723) (lf 972886383780364358) (lf 204817)) (node (lf 11068532859376786243596) (lf 1080990363332509798) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12249124497688531337228) (lf 126451891093588) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1080992019110461608) (lf 666609716973174796) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5435957263) (lf 3514795) (lf 5435957263) (lf 5435957263)) (node (lf 1466531) (lf 138552290541646) (lf 1466531) (lf 1466531)) (node (lf 132506252353681) (lf 1022413881831981068) (lf 132506252353681) (lf 132506252353681)) (node (lf 1958119) (lf 990910674807488526) (lf 1958119) (lf 1958119))) (node (node (lf 5973155865) (lf 13691314252) (lf 5973155865) (lf 5973155865)) (node (lf 11585104749883086422042) (lf 8486484153190006341676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709622509721) (lf 1022418280818081818) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523817079) (lf 972880883672088598) (lf 8523817079) (lf 8523817079))) (node (node (lf 125905692565667) (lf 1144013269854748677) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878448541828) (lf 8486466156383682871372) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859683) (lf 138003474743352) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 8560172043696106668064) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384593) (lf 3260741) (lf 7969930296323065118788) (lf 1384593)) (node (lf 8707709976289488486564) (lf 131952938975276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 1026938370838528086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941731) (lf 990883186882166796) (lf 1941731) (lf 1941731))) (node (node (lf 14027202705) (lf 3457387) (lf 14027202705) (lf 14027202705)) (node (lf 101716973625493) (lf 14362280022) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 1022408384407977998) (lf 14430134419) (lf 14430134419)) (node (lf 16175177937) (lf 990879888884105236) (lf 16175177937) (lf 16175177937))) (node (node (lf 120409073868939) (lf 14630838362) (lf 120409073868939) (lf 120409073868939)) (node (lf 139100905971885) (lf 9371873829932193398836) (lf 139100905971885) (lf 139100905971885)) (node (lf 120410684874907) (lf 1022424878290599968) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872496543863466033208) (lf 990882088310046746) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1384615) (lf 1135019264605519879) (lf 1384615) (lf 1384615)) (node (lf 8486466154191170060422) (lf 8855473095452583051340) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307766132901) (lf 127558584074344) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227925) (lf 1044956070835716132) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 990896383437815856) (lf 1204359)) (node (lf 11879653541) (lf 1008923970718318597) (lf 11879653541) (lf 11879653541)) (node (lf 14564335817) (lf 9371927887421373104206) (lf 14564335817) (lf 14564335817)) (node (lf 135805324288167) (lf 138003474939984) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13624369291) (lf 3342673) (lf 13624369291) (lf 13624369291)) (node (lf 1071953479747289230) (lf 117660227125306) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1071970524325265550) (lf 8486529217773582450784) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7315693613) (lf 990906276626694156) (lf 7315693613) (lf 7315693613))) (node (node (lf 5704687637) (lf 3473785) (lf 5704687637) (lf 5704687637)) (node (lf 16577405079) (lf 131956831289446) (lf 16577405079) (lf 16577405079)) (node (lf 103367511405016791359471638) (lf 138001326964756) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007219) (lf 990896381558767636) (lf 2007219) (lf 2007219))) (node (node (lf 123156108083344) (lf 17046683655) (lf 123156108083344) (lf 123156108083344)) (node (lf 1597507) (lf 8855473082258443518004) (lf 1597507) (lf 1597507)) (node (lf 52232909938767) (lf 1022418281623388198) (lf 52232909938767) (lf 52232909938767)) (node (lf 16980353213) (lf 990882088712699936) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1613957) (lf 3375413) (lf 990899682509619256) (lf 1613957)) (node (lf 1532075) (lf 119855828107354) (lf 1532075) (lf 1532075)) (node (lf 13893198019) (lf 119854821228628) (lf 13893198019) (lf 13893198019)) (node (lf 66527500738601) (lf 7231763265011608305676) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 918828891648401540) (lf 3440987) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030833297) (lf 131955086458956) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573325) (lf 9372026979807314968678) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584211047) (lf 990882087504740366) (lf 7584211047) (lf 7584211047))) (node (node (lf 14429642899) (lf 3473791) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119913) (lf 9371864818334892130348) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426882133) (lf 1022425977131155478) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131061) (lf 990879889018322966) (lf 8121131061) (lf 8121131061))) (node (node (lf 55528357404707) (lf 1144008872278605868) (lf 55528357404707) (lf 55528357404707)) (node (lf 55531042054213) (lf 9371972912422530613306) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401054597152) (lf 1022431476434206768) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 17047716080) (lf 882808891795603488) (lf 17047716080) (lf 17047716080)))) (node (node (node (lf 598041) (lf 3375425) (lf 114361826525264) (lf 598041)) (node (lf 103915460059277) (lf 1144046255673950320) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301381) (lf 138546787582036) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080992018976014504) (lf 846761401736445964) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 3288604689) (lf 3457381) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 15033172052) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966672) (lf 1022425976460066828) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1974385) (lf 5903633724897170210836) (lf 1974385) (lf 1974385))) (node (node (lf 14563877015) (lf 13825531982) (lf 14563877015) (lf 14563877015)) (node (lf 103916399648923) (lf 9371972904725949218860) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311374549144) (lf 1022431474957811738) (lf 119311374549144) (lf 119311374549144)) (node (lf 8523800663) (lf 855766398881218582) (lf 8523800663) (lf 8523800663))) (node (node (lf 125906229469349) (lf 927843786745823290) (lf 125906229469349) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 8265123241897275113548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811043) (lf 124807858847814) (lf 811043) (lf 811043)) (node (lf 3227913) (lf 990906277968871456) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646761) (lf 3211591) (lf 120959433162820) (lf 1646761)) (node (lf 8707709976289488437388) (lf 102266661453876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523106831) (lf 9298194958719975735382) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056431) (lf 792710506539778060) (lf 2056431) (lf 2056431))) (node (node (lf 5570224147) (lf 3408241) (lf 5570224147) (lf 5570224147)) (node (lf 134702859460773) (lf 125358956118106) (lf 134702859460773) (lf 134702859460773)) (node (lf 48933972369477) (lf 1022424877082640398) (lf 48933972369477) (lf 48933972369477)) (node (lf 132506789224625) (lf 990882087907393556) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 119859250946186) (lf 15301910628) (lf 119859250946186) (lf 119859250946186)) (node (lf 1135011022429913260) (lf 1144013269855010868) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9224362949183415074970) (lf 124809335013408) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1040507) (lf 846777895350632474) (lf 1040507) (lf 1040507))) (node (node (lf 1892519) (lf 963883579015348302) (lf 1892519) (lf 1892519)) (node (lf 5436416071) (lf 1080976068808933452) (lf 5436416071) (lf 5436416071)) (node (lf 134705543946405) (lf 1022425980218163268) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211543) (lf 882796792738512934) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p35958 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ca610cc210b2616542cb8c1698433194610859f18e131962d085a31819306660c85a518c9307e6358599183d302e2cd859d1815474626b808098d301340278338921f24744878714908324b442048b3922a22ca3f5c9250fd5307660e91d118d130762d085a51839225e44b87e7924e1f9a8f3c0f301014796026804f0669478e07a8080a3c30ed42824a33946628c404051df80c6072c8eec1a50fb9476e2e481a6a3b3154c3f0c0630fc222d28ebc7df122a226240cc915103129565298a55010147560758080a14f429c1cb51d382d60202461c7890f1605f20bfc75f0b4213bc2b588c311ae21644a083550cd61eba0bec17f004205f28e8c5a31829473e133837ca39b08b41aa51cb856e472636882a08f1f42a43a186630f1d471e1aa885b0add471627983af07e5470e19c8331021605740a051b78f1215f42bd8681236d47068d3857f0d1e13ec27c823b046e00b28dfc6a30f29216e42d886b11891eb63c085970f5922be48e88aea1cf1e0c0b990e6a37b21ac42d48eb920a23aa49bc6790cea12542e685308f5b0e143d64851926e21443d4c77f0f521c3c1a851bba1ba24a28dcc6e9054e0a728dbc7250f6946d627785930ad146ce03f82c0a363454434751418d3245028d7c92d11a146b63ae86c50f4d46ae0ff829ea35303a406651a78d0a1cbc2bf51a587ba183a86cc6a5015643628d1c657234308941a5519f81560f0422a519d898212628cdc43708dd466620e8080a32f1aa43e251958fc2018a84fc78b0d1a090c122909ea327188432d47d98fb21e9a8c8c6c10f4d23de47b8672a2c31ab4220917ea26b1e2c39982db05ba45842c047d18fa224aa45ec4a50dd51f663c0893712761f643e88929117a44d43318794a31f08fc347518d8f1608fc1c586db06ce1c9c3da48bb927222ea8c5c79f1fd146263bf87aca30f01e403e819ea30b0fc40d151838d921eb246ac6cf22111f563ea88d4a17b1e2c85e455d8a7a14722acc55900fa15728c0c78b0712426a29bc76d067114c629b87250a6145fe367868ea2fb110c21f802ca2f71dfc3c79179a27645de3bf875d0d8a1ea28bac2270cb5185e2ed8616a2e7178c36a83f10ed218a28b8c21d042e180a479c7d911e619ca8b7c6ad056e09da8b6c7d5118545ae2d1877f22d21e3c49487d9117624dc86751698b4610c4364877f0e0a1c1c3d384df0ad1459e49688bca2cb111c8b05163813e05d48b0c4450059457e21e8439005945763d384df89be22f28adc02902f5456639a83b1813e0ec4089802ca2af0dd435b8276a2ab0aac374515391d224f28a8c5e50bce00b28a7c75f0b4a1e9a8a6c931111f2414447514b8d32129421480ab08a5452685288fca28f1ae488451458d82450e3bf87a8a2830aac375513f8bc21d343578602a27b17843599108a27744b449b513986ea3f5a474c91d11d123d647a8672a26f128437551358f0215a43838792a26719f433a91328f4f1dfc3d351338e9a180a898c16b069544be45d912d927224a2895c10302511f8647d87e0a2530b6439a810f0665449e1d383f4861f00f410b81b303cd0c16182871f061d449607981a6816f00e413380b6a24713cc2bd51218212041c39a511f859e0d9a88ec76d0281446e36880bf016e1aac88cc09504821a3a88bc2cd0665049601d82cd05b204920d1c76b03453e9688b8fa5042a3ec288bc21104263eea7ecc40108163f6288ac03b02c60202889c1b303ca078c3a88308a22306cc0f2510f86120c143a882230cb53f8e02883ad086e0fca7ebc219042e09da7e8cfd11fae10147f1510d9af20ffc6bd4fd1881a10247e8510b8822104c23751098f1608e43475107886e1a3a87bc23521ed09c601c827108ce02ea7cdc213041e3e6a882c04f04360202881c105024944060828163024943fe11a86b921fb10ec34750fb82ce067287cc6fb09c543de36b829ea1eb014420b8080a1e7099c16050f184da205a877c81701721ae413b50ed81da0672875c4210df6197240bc039016d06964938816801b059c0d24001801a0024000806307be1f6c43ec92510f943a62658080a1cf0d5c389856ca1cb071c12a50e388420202870c90f123a2152862c10302551f4e3c490c484ab0f043a380ab0bb217cc46e87d31062223412a867108a9437e36e849ea16713cc3c490b30b0211141fa50dd9272214286dd0cb0b71137e3e8893a89b3136403c84dea1b3128c2148452a13b42742c045bd894616f212ac6a504a942ee2ec87490d3e42ea86bc2cf061918062f08600a1ab200448a87eca1a71db439a50d18f1210ec2bf50cf8efe1b2421887a70e1a15a277ec7850d6a10ec3d0871d0afd21a608f8efc8faf1f5c43450cd85aa1cd2865d0a5119d43263ca866506a1431e3c484f3218b11042bc50c38f1242ca860c78b05aa0d9a85cc3530e1242e285fc93b10a724b442942558156095285ec2d5047e0d9a85dc1c70be542e61aa86650f2142de20e865ca16b1dfc45d88bd0fb21f44494893b0f1e19843d350b3888213cc2c050b18ce624ec47ac92d11e942be39c86a10f2142b62a0875b21571cfc19e8776a1531e042748568a14f217c852c939126d428e0558e68a14302ac0c7509f8afe427627c84fb0059068e2f186d703fe18a20d0c1a100ea068a84dc7670f69195e03a807b0581195632a807f0cad) (ReplayFast.packedGroup 6 0x497619d8306a48f1abc923525b8fa2246292cc16b0ac5495e39d862f0ee94956114865ca4a708fc1b35251858a0d4a927c62f22731a7489c524d83c20c1a3c7d1670fa21e3a925c13324931ff43e752478e9a1802922c0972351490e04b80cca48312fc21b849491df10b4477523f8bda141491ec8a911c148c63508790a3cf1a848f39225a25e1e428fdc4410b0a15e28f9c0f5033d479e277842d0ad147361ed860ea38f160c2bc51c3843e07aa8e0c2270cb146fe2188568a36b1cf42a18772a34b13cc2bc5139878217b2896c2270cb9446e457851a892f1a0424b5113874e0fda879c62f0ee543be3e487cea1cf14fc3b950a9885a42a2867c049247943263c491c0a1731e0c8e350b38efa432284ec5e12449319621690e6927331a48e1417f8f0605fa3c7c77d0f1d24b601c911a924f1e2484e4925807a444a48ec03921dd246e3be90b8922b1d848d2491380a242ca12ac6a504a924462d190ce9217176c91849058f1647ea481c04518c923ee2ed91f291f308948f348f78efe44b2478c783239923be3c091b491db1df48df48e58d6e44e246ec0ef21e518562ed86148c27176c30943558f060d522f6c5d90bd9183e2ed860e839700d40e541cd806a07320e4c03503910f1601b83c4878700dc1e143c7806e0f1a056c031015904ce0228132826f011409b4135808a04d2098c0450261048601981208187010c06140c580860312063c043018d07c602381f083df011c0f743c9806e0f220e7c035039d07ce02381f287c301241f043e380920f8a1efc04907bd0f9602483e48f571dfc3d546118bb61842417c92d105d202e496880a911724b444548a3925a228a46dc92d11b51f9649c87e48fc724e43f141b1927206c246bc93911c922b649c88ac90ef23ec43b482591f6209240dc8fb10351fbe47d87ee913723ec44d488391f6220a165c91505951f3648a87cc910324544764875922a21d2400c91510011fde48a87f690d72454440484990d6212241bc86b106d204643588109153235c454489191ae2242407c8d7101d233648288f69197241448143a5923a0e9245cc91d1235210e48e8842914b2474452489f923a237242ec85d119921ee42e887a910f2174478487390ba22e2437c85d113d21b642e8886907b232c477483b919620ea413c8cb104d2076465881c8f97249c3e5482b924e21ca3e4c9250f91208649288208e2b244c38a481392221c523f2c90b0e2919ce47c8672874b21bc1d247e390da0e92165c83d059508ce41582328363204c0d840638fca018a3eec7e300c51f6e3ee80628f9f1f6c03140158f9e00523e6c7cd00291f2e3e58014a3071dfc8c143518f060d421acc78306b10d4e3c1835286af1e0c1ab47958efa1e52857c77d215d1ebe3bf87ae8adf1e042b745698f0215a22b5c7810ad515b63c0856c8bdf17642f745f18bb217c22f9c5d90be5439635290e4a45f0144917522d809648b28d4c04b235147de2f191f6a43b130490e520f8d56483a8e2c0512389472e11a91caa23b013488e40b781de02da8b8c5e122e144ae01d912aa24f014489351578472455a8a7c6c9229d448e3c49122a23f1e2c88f5111842e4442880c03b2201440e01d910284e303c413850eb845243aa1fbc05107ed0fe602883f887eb01441fa43f380a20fca3dac7870f69426e3c3909a83cb00f40f2457d8f1215f22bdc7890af50dbe3c5836e8b031e242c045798f1215e22bfc7890afd3bf62c38efc817b00e405e40b9807202e20ddc5e703750ece2f283b2825700ec09541278076049a314c5e30c51431601d90c4828301340a040cd8096033205dc039017502fe01c80be825300ec094412d807604b2301c5e10c05181e2f086068c4f178c31346258bc618920f1c03d03c507ae01e81ea83cf00f40f341e9807a07a21e9c03f07a50f4601f83d087af00fc1eb43d5807e0f521ecc03f07b10d9e3c5836686d31e2c1b4436b8f160daa1b6c78b06d918162f086048c13178430447a18f0a1e82244c04b0911480e3569202a34f1e248d347c98f92005291ec0e307fe47c291dc09b0d1d48e61fb85e5075e1cd2919c735022a48ca91bc687048a090c39a923589ea13dc01652338d0e1a140509150a4631b14308448981d61224916522f875a0fd2916c09b01990a061418281066148ae025804f053d48a656b85a515f1489e0288530a44b179c34381e704f1488e7498f1f03163f32910c169034d487e0c2818b1cc5487636784370935486e797818b1d4d48661e09214a42f007400f817aa42b3c8c7c781891d3146be85288d8925746bc49548518efa2142909c7410d361e463be8790a4232114419c9051065483e01c803f099e11e2906c4312151482e0c48d4ea4131b3c262849c8f271df43c9512d89de16842b548518f2244b44284893920a224a903c5a10f4d481672f8e6903123dba72fc1850316397a290c5210e690b9e16282e691bf0b9c46f89051089480e01c803d056e08d413c5201884e12528ffc37b04f943868708714a3fb080c6d851fb850a0a2c1b751f98da208fc1c382a4a3ef1b2c31351f5920a237a8f9c6c50c1d1f7e48a87df00c547c625d91d7a3ae018a8eec06323ba07228f7c8dd123a24ba8f6c15d010147ae45887fd924a1ff28f3c16723cd2436496890d0e2947a628b89fe8feb249c3fa4c6581f6)) (q (ReplayFast.packedGroup 6 0x88c013912106064dd62fd81e6a6e717f432f53718b9a158a9b7c105024d0c961928734a6db1e7c7de536b8bfa0f529b4c76d0a654d9e22f83d091931fbc464536587ea192c2705363812202e29b0c09d02f54d7e4108814a6bb1fcc41081f0a6b71ff4099535985b200b225cc4b90fd94cce2fc83d4a66304cc4029199904e07ca702c08f01ca03323d4d0a521ba1ea26f4c7310e460cd2388c7830e16233442b893f0f511c2e38587111bc7450c6d1d0bf06a1024e0498d3981e202e268fc21f03cd322611081e4970b00fc8cc4011a32a018c401886d026600441ef4875881616dc07091f08d171b3c36f84c10d5610dc24a849b26661c0c20b8e0510ea0fb4325868b01920f54239889d811e205a345c229062a1a2c20b8051086e4cc444e8349170a43d4072827a913b1e2c3c28317089611ec1bd889c970b08a41a482f121ea039413c489d8d1609ec69c8de91bc6368c6db80e5008a052c20580e3040a44548eb80331a3d21d626086cf0d564ccc3818e050f0a08a418b87210e5614cc3458719086e125420b805109363224225847b0dbe196c88983f708e6182401280e5102e44540f0889d04da21d45c28c37023e347a451c8a312314d5e45c87749c0b1b3c260843709361aac7029340a16b168485a53558e8e1d2439d8b7ca6a31d6c2a085930a354d3e832905b0b6a3f0a99dc7810efe326a935c7e5122d38be38783509c47058c179834a9c37022c06244b9900204c2259c4b300b612e2705c76b0c51381621b84c10d9e178c2f08e050452196c20b84949c0b130435586cf26761c0a6e1c40b1c4936a60d481f09913130421b86cf191212526c9c17d0229350e40e87dc8c9320f43244c898d56130421b860b1912144488984730d9e126c0479351269e112c23d86df102e4d5c44e887526a934f66a085151c4121d628891130452105c32d831707ee17a42f0839f0d1e1e1c3e085af1a86102c259889910ea0f1470585151a79350e71185151a85227635584c1086e444c23993512662112c367889d054e1c0c1148417062a43d432d83f7028617a42f0839f0d1e386c7028da901c600dc20283c5008e0814935489d848e1aac2608437222611cc22586cf08f61b7c9ac868f0f0e386c7028dc30f82101437e831504c616bc7178da91b2612cc10485eb0352072c40e889ca6b31304367933b1b814d5e355860b0a221e1434785e507ee105c9aac28b0e054d4e655862f19454d4621b84c10d9e039424d534f898210dc367829309354d3603b80750695322630584370d56130436793330e0608a420b865b0bc2126c644878726814d2e35193498e861e42644c4c10d9e1aac9998703086e182c20b82290cb6126c2f08c890f0a4d029a3d34717521d2c63053478e7a1cfc5bf4c898c1608a420b865b062e0c641c183db0c564cfc21b849b0bc20cec64493410e5614cc64387390eb21dd492d8792a68b16b442e8806a68748d4299527d8e8a49f2644c38307b64cfc64485330e564d06149868ea67f1d748bb915311f54cf63998532a66710dc26086cf2665444e2089112a67710dc9995339917224f299bc1a903914cd613181e4a6670a2c24d5331807e00e4239532f8f160b54869532d82ca04b2995c71f06d94c5e16a931685bb0b741b65329a2761e4a993c0ed017d4c9636a81fd0c514c8e36a868ea643039405f531f90860ba298ec11f05d14c6e39c8792a6331a749755317870e08fc1b75315885a1152989c11f0a19202645d8808a6231d5c3d5530f83fe0ce244bc89701594c363508794a617042c0a053098e1a19a42b45307823e0642982c075024d4c0e0de85eea6031b543b483f10c494bfe0e387490bdd4bf63d5866b0e1e0d6297dc7430f254be63ac890ea5ef08d413d52f5846a0a82979c7510e694bc611a868ea5df13a42b552ed8db60e2c3da52eb878217ca974c1e106194b9e1679237223d4b962f483c4a5c70d7c39a52e1a2fa1a3a926c75124994b7e3c8913b0f554b763b48734a5b712fc21b929f8daa4a7a96cc7510c014b5e047802c82ff05cc0bf52d58e8a1e42969c53f0a094b460f08602a59f0b3c1b452cd8fbe1fb2965c07f00f6158a2aec4e70ab94b260768472a58f01dc03d819ea58b18ac30151b182ee05d41b291b0a2b31ecc3d8915922114b0e03a84e2a5830b3c18452bf86ba05f295ec5d30b9a3f9a934c4e724d14aee3fa87daa57307843598608a56f1ac41ea52b58cc61e42959c3730f414ac636e868ea55f139c28252ad84720d9a955c2cf0e690b8e45288b9121e14241718776a553103410a91d7a3ae12da85ac7570e7242d2953c239223d4a960498816a54713a494551c78876471a950c3db0a5d4a7e1f88494a53b1d0c3af853d11a216ea94dc3ab07a14a660b7836ea52f1a8c3c850b5a16a15a43318669252b1e4489d87a6a5171d0c3c790b50ad224ec94552938a8216ea435c86b1131234646888cf0fa24294948c791251f19843d3528da14a15a4945c6690f4d4a2631583db0c494a1e8b6856aa50b18ac941c53b0ee54a0689d8790a4ff06dc0f1527d823e14343c8927b915224ca93cc3a707e549de3c891bb06a549d63148625043a197a939c10b223949c68b38568a4df0f6c24a526d878649ae43d8062a4d314fc28d52678e7617b2932c91524c71dcc930c8d7122d497e35883cf0c01) (ReplayFast.packedGroup 6 0x1ef4a3794710ee24cb46be54719a9e17842f1947102e62f045de862d1785513e1bb879f289e358ca37c1050255513e0c3948f19c94d4e9a9948aa257179c18781e700f644ac6f453538c7a17842f187bd0ca937ee23e91d68c7b18f40d08a4699431e7c6ea4bb9883251da523c79f1afd29162f085e30452196c03e834a8c7b2ee4a37837506ee291c522863d193f17842f39454948b51bc5238a4506ee1e7c0ca9427290d291ea27948a948b513c5dc946f06ea0ddc13682672932522c31ec79f0c79290e5218c9f0c6e3292521c62f0c66328231ec5e10c7a18bc3198bb519421edc9a98385148d18f62f085e3176e290c5228c9f172618dc31e863f032e066465287dd0f6e209c65483851b2a37ec0e0831503e236aaa4cc1950f3e5172a27c3770bc2178ca4c865b00fa0d2c3cf85e30bc2195437e944ea9331e7c1138229289d525e01080b8a92b17ac6bb5493828e04caa48c8771005523e133945ca91b01240228d3ea9171e7c71a54898bc2178c37d8654a9070574a364c378bc2178c61b862f186951b6391872f0a652ee6a3783770bc2178c35b9483177251b484e9221034e01f403d865b0f3e38d4a43ce270ee23752a42c4230cb5520e3cf946aa90335fca3fce1d0b6e389aa3ec3570ce215b291fc69d078248faa3dcd770a0635f2a3cc4ef0ad551de2f085e507a951be3cf946ea8eb117c20c83d2a8e70874198546fa8de2c42a38c6850e5e15fc582546f834251aa8f2c7230e624792a26c03b289951b6036806f034d51ae0cd8d7ea8d3058c0965467870a2a72a32c93b10a60d4aa31cce5031634a2a30cdd9072a372aa2fc5e10bca106c1ea545d9afe513e6ea83951b89509e6bf8ce50316061c69494271ac52ee6a27816700da069a5c8c5e10bc62edc5da862d1771291e342872f0bc2178c5da8b91193e45dc49d885324a205bc0b9857f191529062f085e3148229143168a46a72b03c49ca545b82d60204112822104f1516607884daa8af2bbc2d28acca8ab08840f35453927a45da60cc7a318423062a28ce151c56145c6a4544fa13a0032a26c1050122454284ec07701e603b484e544b918a46f41a954498e9a1e82a23c6c10eae450a968c75125a1464e20b91928fc31f842a65445881616c423e83df288721ac25a544188020e8428183e30a9e50fe44188b4a87b1acc300543b82be50e629384150abd464e10e919294a31dc42f58a50a86f0e9c1ea543590ee22d288ec441093514b60a0852b8a5614b439a4325a23a0c92a19c1b303c550c60778816a6a313bc9a8542f85aa1dac199542d85b6090c1b3542b8c12088c30054298d7209f2a13c16522054f1e39d93c6a59303d496450cb8a861d5c86585baa84b15647f354238876160c2be51358e6644d2a10c68d04860914493541f81e64882a0ec16706954a2e27485a32515506e21b84c1253d4efe9df8916a4bb18bc92e49158bb62452a0cd12f0ad9505e3c8912f237d50563cf8fe4a39b473424a54138f22504692d8772a81f183c3b983db0a7614ba0e5c20f039550361ed84a10929499636185db0c664992a05d25b0eed502636c909a91af235c49454079262232c37351358b02111c89a54058eca1b6486183630f69500e279852ea8030fc43b4852ea40f1d7c90353ff8c6e1dca866c78b21994ff685291aca7f746f44a19142a7f3110424a53cb8d3e0cf40e393caa7ef18b435f915490731db419942b185621f9c41c53f5a4c2183a9f9c2d322420c329f8d14327df19ac1a84501908622e448782e90a021dda9f6c77527d722e448053e985560942173c33d05cd455634c9154a7cf1dc428253e5a672450a9f1d1f511814f8622a93df912223821ecc41d07b14f7636083850e214f6e3c3876726ed241e4488906a7b31b0434b84ad0dcd4f5e1168350a33712fc8cd525d927e24f48fa88b90bde1dd40de925ca7ab4f0449f53d3859e435c1838163024d4f4634a8794a79f236c47f5357a6ae24f29e6c637279717bc9e4d3c50ee94f1e31b85eca78b236c48c5303a3ea4c0a9e1c27f04f6075411d802ca783232c37453bfa14a1e9a865d0cb0f4d4ef68a487a6a5a31acc96852e78f164b9a9bdd37b07a14eee013802102764d0a991c3f707e63f8c99153b9821e043439a53b7811e039440b80b91c0a4ed621b86dd27214ece43687f0a7631b5c14e53af81ce06729d6d38d0f9d4eae28180fb024111e623c867908e14ea616d824306d94e9e0b08126905318340f883e510da20a2883c3d507a21ac488353a5806203743e745f58bea11841e953a38c3a14941fb53a18846196c9d08608838b07141e353a18cba1a9c32d539f8ea218229cec06100ba11fc1ef8135273721b4403449d8a060e841e14497892e12729ccc5cb03413d9602480451ec920ee36987b48c6b1f7441d82b08397011c01a81a90c6a07c441088150f9e18e40e553978a2a2bda9cac46509c54e4e33a868108e94e4635c92f090f721ec3fd538f8c5a31f28efc85f073118d601a86350c5a477a9c6c82103dd240e3fe8902a71701fc03b84e0a713040c093538788061f7a9c2c76b0dae07fc31353838cf21a3413b53818d6e1d3c3d0445b88b6119c3474337841a00d4022814923290cbe19b8727065d4dfe0a880fb26fb145c099537b8ab612fc1f9537982221cd29bbc2cd0e6906de0db81e68607))) (q (q (ReplayFast.packedGroup 6 0x18d2345c367015e178c2f082290cb6107421186b70bae195484e86870dfa09dc17b827b082e01e4039806b21d61cbc3918731295a02449b191510896042c19c85350d16377a1b3c72f015e178c2f082290cb61c6c35b85d70caa427434386fd04ee0bdc13d807900e601ac3d087310636527c18a808f06ce364a6efcddf1a3234946918d211a4e34b406f83a12889377e6f08ddd1bce377c6f88bc38a062f0aa41c465017102be35b86870bae1c6c3d0863d1ae6520c35b871b0bae1a1c3d0863d015e19f4a5782b70e0552de2f085e5295152d610782091b0d350e6a181cea96700dc01a8d8ea96310342048e00a3bb06a48ee54af8d0e1c0423280f104ee4d8c64f82f7295b34740c28d58a94f058c9b754838d6e175c343827d0e361e8431e8c9f05ee4d525c8c0d901c2338231ec1670b96069c07980ed04f502be35b871b0bae1e8434385e10bca18f4057827704fa0894a5381632952520c2c48587024e04145c854838d6e1c6c2eb87a10d0e02bc13e863d04ee0894a53816301de520aa55c021024d52a623483d6a94f1cc42f085e50e360c3484e834b02d60574a52846907a55296391872f0a6a1784a528d231a5e343c6908d271a2a145c2f58c0518ee18cc63a54a58e5e1c8c29a8df71bbe34dc6ee8de70a2e528e2818c37986e30e2057c63d0d6e1c6c2eb87a10cfa1a1464f82f7015e171c9aa846501e2136405c808f093d52863f680c4a8f700cc01b8d20815f327c17b85d7015e098c9aacd732577336c0c58d1c815f327c17b803d0c7a1adc38d85d70f421cbc343873104f602bc95d804f062a0c6ca4f836701ca023c6c9c0b922a2161c6c952bb8bc632946c28d7b1af235b46b7860d0dca2c7a652cde11b42178c6fb8db51bbe1b94306819b194902be35b86870bae09ec64f82f70c7a1c6c3d085e10bca16242e183d71482516c6f080e1084a31f46f38c9f05ee088401e834901020394a4f8d17006630fc057915101f20b7c0aa93550216523495d947aa93f19f4a4ec31525e951ee0aa81210a063772a2dc01d00ca02e268bc67d0d0a125468b53558cfa1a1424a8c9f05ee0b7c110803d0e5e1cc41a48081019e0394057915101f2045418d9453187e4d5468bcd171a594d5601991950ff24d540904a418e461cbc297867d0d0a12546898d7b1af235f4a3d8bc31b0518f635b871b0bae1e843438a410c7a516c13b949b85ee327aa2dc6b70bae1c6c3d08a410c7a058c343822506960bdc13e80ef28b61624a41d497024d516e391867d0f8a322e1c687b4972335cc0cd8df70e621a1c1b685e1172237746ac8d8d0bd605cc6454a4180a21a1c2f185e50b8e104c1fb939504fa09ec01e822101ee516ca4180808c7b1adc2eb867d0d0e18f4520827b29360c5470292f4a9371adc34385d7148209ec31e867d26a5514e023804319ed4d56281933aa6a7381414f4a418e5e178c2f2863d07ea105438d807907f2175c391867d0d0e1cc484e830d04c629049a980cd012e4d529a9c2a5062e14ca520c31b0a6518f633e86850c7a2904144849a94831adc34385d7062a1c6c3d087230cfa09ec97a808f01921ed405c85890f8918f623d86b70e36175c3d0867d0d0a1a1c398863d26a629042c48585093603a4065828b01720d9c0be93559ae6397c68e4a41948235cc6f08df71a3a10340708033029a062c0c28cdb1b423564077820926c61f7c225889909694d4e6b98de10b6a37c231ec6b70e36175c3d086870c7a09ea6cecde10b6e379a63ecde1081a102c7164c3f987e372c1028db0987f084c1048d9c9483011c5208db08c7b00e402887230cfa1a143978731093603940479151017216242c3863c985730ac6be8d830b6235ea615cc2b1c3216cc7104c2b8b6e16d47154bc19a4e16dc692463d8f8a46043da83171b25175e33e86850d0e17842f185e50d6e0ddc31e85af0bae2f0461f816b0f3e1ef42e68a45213a4d341a5806900e20804112821b28b651a461583f509360f54047846f017130ae71886850cfa125468b8e131c6a37142018c7d1af61b946154c7d809200cc0a68c7d01be465407d8519219f200c0994c2b88fa00cc2f18c2b1ada36740a690ce9a2f178c6978d251a32345c3728d23185711f43068c2aa67735dc0c28d5a994335ec0c28d5e987f2f042eb83770e461cbc2f185e50f3e30fc84e83f7194214ca84ec07d00fe0d2a650c12f18fa35fa64cc6e51b8931f663e910128c600e40488d47009a042c8a84c7d9ac6351c0c290c51a5130fe1bb85d70f3e18f43de8a451c4e1c8c397852f1c2638c42898e35180a2bdc3198af4980b17842f18c7318fa18dc63d4bc18bae0ddc35b8167178206725e1c47d0a2630122ebc63d26a617442eb4bc180da42725d7cc3f02e62eba2ebcca126a618f41ba83770d0a1cbc3cf87bd0f7215e471385e30bc219540ca85d71c692e960b0812c8baf175c2f187712932526c9aa8ba517822e846618c93058a05cc08f838506a606344078858974b4cec3168c99174a2f0c66384e9058a0e143ae890f28a5526e99d85d70bc2178c5de8caf1736323c65d82c502e61d2c27483850eba43841a954998bc2178c62d8c5798a218b462b548f97a62f443178bcea91704cca38d1eb0a9951162899444a6a7328452393530f3e523ca31544f8c5a2e929a9d3530c7a0dd41bb944f0f3e) (ReplayFast.packedGroup 6 0x4eaca91900eaa53548480b55278402009c0f181e70d66549430055218312548473c55258042548e0c281891f4e39e480b952181da546e23480b8863f546c18f551d82d65472a8dcdb51b6e0c0c781802905be0bb41a484f726d6403ca8d90152a3b108c2af551b82723d1c02e80f92a334eac3f984b78ffa04c218fcdb51b6e0c0c78182d90402009c0f385fb0e6a044c7bd831f02ce0cb60c28fa6863f08041a54139840236d46db813920060c6c18f8ff90412080c80d95151fd904e609c8db51b6e081c10682151ff23fb480d832d096d478e00f80190832478aa69c44b201b03b405c44b7a9a64ee209cc201020654641828027021a0c243a881e5048e00a4a8e901b26d6403c80182071ff20b7c7818139064e403425b83911f4d12de1038ff923264044100951b003e0064040865f112e039c07a86df1cf23b0c809847f096d5466a8e901b2a3208046da8db706361dac7fc951504063fb2a8cd5192036547610482151ff20c6c801551985be040c781806100ba080407c80211b6a36dca8e93b90ea2546432d551f819a3b0aa8ec103021a1c5c18f8308aa37018402e80f90042546603c84170842108c20e901120264054807850302421fe443b849d2a2f112c22780b91cf15456087802727720bb49ba55138a060f448075511859a4bcaa87c3a708220f42a6cc76529b154361ff83deaa170214a84c0d10189541e191832b0e69541620a83f2aa074edc7615501811e039405c54ff82060502188c31906221cd2a7ec22321e926864d0899d010153ee114834aa9f3024448e54cb820a532a9c3c049270d53de00c801f010153d600b801d010153ce890812685db0be41768734a9e30ffc23e84b4a9df01d403c8562a9db11a41e854eb80920e8493650f98842171c87c54e98452196aa73c6d50c4d44061799100a9cb1204062536b883a4daaa19c2172865538e23f80c4a9c30e8430683e0a9bf057c98554dd81ca205a44bc03901da020225bc40501ae113c0428897096d536e1fe83a107be0f0c415887ea9b31b643da54d78e721e423d4c385045a1ea29c0c3772701124e1d583d6851b1244249868e850b0a14146868ea9ab0fec03c8871093a112c05c4257849a02b2127c24f0cca095a9b9c41d26e5534e2fd830ea9a306a4a6853ad808e4eb2a68c82703dd533e41381f0a99b043c0a054cb82ca049aa64c20303520732a63c2290442180aa62c883232a001c1ef54c38d5611da871c0f721c54b9621084dd0cb2112c97254c1806e101c8ca536788324d9aa5ac08b018552ce17d94689cbf397c72754b18e9e1d340f354a584ee09f407780b8a9330a1c199547b9c5a16cc71b544f812e45428fecd610b6e357a6f8c58b0f4137366f88dcc9b27034c681463d8c7a364c1844fd7a14a1eaa6efc6e51af536868928d309b3b344c0a88d7c9a8718cc6264d37828a03ec0984d1d8bc63474a4c83c117fe2fe63168bf89a3b18dc3178bf7078231525cdc5e10bc62e5c5cd8633173133f6a588e0d080a389263ed4b523fa366a2ebc6fd0ca905b60aa814d1a4d02be2eb80af289e52fc63e87310bae05b42f285e10e36350c1ea94c1289e02bc1318307295a37349968df71b1a37746f385eb194b1dc458c4c7d82da513c2eb89039ab2061c66d416d8bae1a1c35b816d120609f410f827a92071adc34385d702da3f5c100807b00ee01a42f285e10e361e846a183d52982513ca5e867d0bc602449b1944d22a2112c2c4846528f6042c2b18903043e1c0c6f08da118fa367407080471a3a05343ef8899096a11ec1fa8ca492071a1c391872f0bc6179413b82bd294a14cc1fb416d8d6e1c6c2eb87a1015e05b4032890326c6320e2c392169207019c00f86b70e36175c34387310bc2179c13e938f03cd05b62f086b70e36175c05786870e62179c641816d00ea03bca61416d8d6e175c0578c830bca178438d87a11a860f54a60944f032a1a1ca5e8081028633f40489363289a45442c4810b02da1564288936308ca098ca59944d1b9a37dc68e8ddd1a6e378410a8409008a038448187ce99fb050c35b85d7015e17942f0871b1a860f54a60944f0d0e52f439885e704fa079c16f8309020a05948a880971b9a37dc6ee8cdb1bce33f42078215006e03643b880431bbd52f601e803904f9350ea60944f015e1adc38d85d70f4201ac039807900fa01fc1fd8d432979530e13e81e726de0c226a1cc83048e37dc6e6821502a6530c131809126c651346c6915108d21194a3d8df1021637746f08d370bd603840228d42a9874dbc95d4c838d0e1cc42f085e70e3609ec13b944d190552f6a2780af0bae3734a5e85d7289e52b403e80af0e361cc46ac818719b6098c183812ca983513c05785d70bc2178c32a86fd297f3734a5ec3951b6952ee2f085e71a3d52e60b28562a71f049c184538981c603546814c838612079a63bc5e10bc6320c9c78c76a24b05649c44d939b260584892827aa89f1adc38d85d7289e1e82a57c0f3293f05840d3544fa73235ca5d0d44f174143ae0ad8de89be334741728d8c9bbf465442683449b27172c0b080ed034d1a2e03d81db02590d9e2e39394815f1adc38d85d70f421a1c2f085e3048e18f405790eb0452195432d86df0dfa0fec2118417083a427413b82f728f60d9c3458d7b1ade35f46bc8d131ada038c0a88049040a)) (q (ReplayFast.packedGroup 6 0xe84210901307f601e4010851700c221f4a86827188f611fca8f4139806601740108db51b6e042c7bd81891cf24edc05c8ec30896131a091cf0300660174010801f1b6a36dc0918f4702163dec09c82711f4e056c1e3848b031239e480b889701da4edc05c84652a42105c761844b2026403c80884c781ae53aa245c15b00524dac8078503202a405c21184878b8a158a1e3cdb51b6e05440a7901520065454294951c84e33c0c09181c59e8e042ca9b413982463d1c01483fb038a404409c900f080e101480a901302be149ca7b83f3098e156a091cf0300ba00a40a281232022105c09c900f078e101480985f7100a209c1388ec3091a0fd4305862103e63fe2138c145080e405401484052026105c2fd8fa721f217dc40187ef2746016c01080271b6a36dc0c58e7904e2443c23d84870916386c3478f7b04ba044c08881e325e60792887c01921ea105c013802907e60fd42ab861926ca136c0f2825d08b543e6202901301e2062c73c45fb82d203d4a7b43c7824640447818145008a00cc02e83c7221e17ea438c7cf0ffa17da2fdc145008a00cc02e801921ea05a47d385f7100606648ca45f781f204c21e3c123202204e48078f03004e40541e385fb03c64b942fb85e90a06105c0a280f9004200a46da8db721f20f2443887fd25ee097405c93230a2204ca87cc021089602e473c844f202e43e480952e5828a0114019805d221f03e40678877896e1f3a2fdc3c70bf617a47818123202204e48078503028a0114019805d0042006416f82d303c24eac18487f910ee46541e480cf089643d405d81671cf203647d343c78272403c781814501f2009c0f382df2a310c0e0a280f9004e0e8428187f327560b7c0f385e9078e0c0c43847f381f21fcc181c7fd26f9048e09181c587fa04e480741239e0605140198123202a04e480781c50742108c022805d01f2007c00c81332a661ffc401860b1056220c8ca83df019e11ec04081691f4e038480986fb25c9071628c9018827300a49b54123804e00a4a97937f0ffe1fd40a29441275617a416f81e680c30514022805d0042108420e9013201e4e94a6a8e7880bb04e47a381c52006085480d8123082e404421190150a2e107480783a10842404c03c806100ba03e4010813310064e744418ec307be11ec0664123838a400c10a901b041a3fb41038ff902723d1c030805d00b2080407c8027005236d46db910f020a0c0c7bd861f0eda196c1fb85e90bee17f4808900f074204c43ff880310561fbc1e294b508963b0c14895011cf209ec22781e32026048c07594f6a21f07148018215203608347f68201004e00a46da8db71e064dac807910f03ce4dd42f493f305b254d4a9c87350eda53eaa9cc1c52006081c7fc81391e8e017402c80f91b6a36dc392811322523dec14a8ec3097252d2a9ac1c52006009c10a901b02723d1c0308021003e0064014901528824044a919491a46a4da2a20c50307424dfca4883c6a7e700a40e29003041a3fb410a901b26d6403c78182071ff204e47a3805d0c1618848089535202a4fcc28b833f288154d601481c5200608347f6821520364dac80782071ff2188480883a1004e0804887861f0c164dd47818db51b6e54d42af81691f4e54e439a81132a6d54e60889537830a3deaa9ac1391e8e018402e80f90a2254ce1f1886d100e04caa95c169112d443e01481c5200608347f6821520364dac8078f03040e3fe409c8f4705be0b4c184910f0e2e1c74310901127e6405429c94fb8ab2170c80b461b8c361b4432e54358bfa196a9f9c3a100c201749f993ab0a0617a43fc8877078d4fce28b806100ba4eac28187f30ff21fec43e887710e64fcc2a645ff8042205a18fd4350a990716010801f0032009c0148db51b6e0c7c7f68203041e3fe480d831d038a1884a919235232654442ff816b29f517fe6db8db5063e3fb41018ff9063a0b6401080270032007c014820f203607143109523246a1cd48c985f9201e1d342f480f902723d1c02e85110bfe04ca0e2d011063e3fb41018ff9063a083c80d82d902723d1c030805d040203e4010801f0032009c0148db51b6e07140b584232a3a144491a81330e6a200c9998883201e0e841f1860b0cb65444a7d41c5a022071480a53f380c208041d083df07c60f0c30584a30cb6108480941c581f204e47a3805d0a2e04cc3ff882b0fea0c7c7f682031ff20c74107901b05b24fcca99900f074254ac030805d2756140c0e25533805236d46db841d07aa17e489087351e06044ca92d5251ef554c60c48e78a7e70c7c7f682031ff20c74107901b02723d1c02e80291b6a36dc16f93f30ea20bec78193ab201e54b620e83d4863f04e47a3805d01f200a418f876b063a1db47fc82092036547480a95232022145c09987ff0fea20aca9682df05ee3c0c9d5952fa6d6403aa96c0610402009c0f385e90bfa403c1d083c70a0654aea348f02aa47105c1fb45ffaa56405218fcdb71b6a0b6418f95230e6a080417681391e8e017407c9131202a04c4013820103ce17fc80785e9296254ae80b880710e61ffc41581391e8e018402e94b31e06140c1e4844b0b2216bc80c85150a99548e38e810909ee044c7818f7b2a4640542ac81851f4e171480b543d83c650f40f355278836157aa91c05d02723d1c07c81310ffe1fd4010952705be) (q (ReplayFast.packedGroup 6 0x404212ec03101c2051c30f41c59b6a36dc202840b201e0f2480a406180020424083801f005236d46db8161038a404c03094f7112e39e412e840d080a102c1ff901b201e405480883c9a6664e8c39a425d820a3dec0818f4701ce3b0c0438031019e011402e83c92022538c3f690170fbe052c12e9014879304147bd81031e8e00c4022805d01f200a41e4901502961f3c3f587fd08bf386c099847b0a220fca1e4d01704bb1714a5c406180f200040b081a700c2174480a406187f60714809800102063d1c03090110822403c12e832d8a2a406212ec03702063d1c0a5804500ba03e409988030bf24652030c001038a404c12e900f02063d1c28b814b07f601e4022805d004201849d290f884bb040c7a3851707f601e401083a104ba21f413883de84bb00dc0818f470296011402e8db51b6e17ea0e2c00102c203d48ed901680c300040818f4701f24d6a000c0211e0607140858f7b065a000480a80610a0654a48074061865a117c0e2810b1ef6018480d8001202a103c12e8f030066017407c8021004e36d46db848b031201e473c9017201a4edca8d844b1d86403c02191950fb61fe441583c902410cb60e2810b1ef60cb4781445f838a3c0c24584c700fa117c80880cf038a042c7bd80612036000480a840f1e06008420c900f0742062473c94d510fa153c1ef847b019a3b0c069819d1f4d153e000901508be14a680885132031131e6da8db70bee404a22fc1c502163dec7818db51b6e06242458e79276e104c2944425882612341f9430388be405a0e2cf47008a018480d8001202a103c12e8f030066017407c81c52022145c2128fa70606403c26380cf24950c0e000901500c2406c2078f0306063fb42f59440898f018480d8001202a103c12e8f0300ba00a4263901323c610640b390030ee2405c2e4845f2a26138c1e9854f0dbe17a432488b6a21f118c05c44c78042131c87cce7910e3546c80b44c780c2406c0009015008a103c12e805d01f24d6c9d24425a03640542078021031611b42638e79202e109403c951a838b3d1c01081c500f2104c2089013201e545c2fc8001202a3c0c281804500c2406c207825d0066017401391950fb61fe441593ab07930f2416f85e90bd6079c7f647f38b5e067a2fccdb51b6e17de06e85f8838b0004010801f0032009ca4881c4898f00cc02e8021005206140c5846d1ef639e480b9013098e0f1c2db87e0838b3d1c0e2802907e60114030901b00024054207825d1e0600cc02e8021003e00644018807232a21cc0678081203214542fb9013091a3b0c0688e79017218f623290168bef103c07085b11f4e15440b38771200514a680980d71d8507167a3825d0bed000612e806120363c0c019805d01f200047d381c520221054294901301c21034245861f1e8d188602e80f90c3f011443b452980423c0c000846d1f4d07160108f0300023e9c0e2901308db062c73c901704ff03c4a4141c59e0600047d381c500920174030901b08060974781803301c221c2000d0190a5240442368f47008a018480d827f202610340b4825d1e0600cc02e8db51b6e146423e80010836403c1d083df10fa17ee3e793a50bf3035ca818e78800311f428c804500ba007c00c8897010239e406780e7274a000476187eb29c514a62368f47008a018480d827f202610340b4825d00ba007c00c8415112e020473c80cf01ce4e9476187eb010a539480c446d9e060be60858f7b2a6205a407690170b8a067a12ecf03028a3d1c0858f7b04ba54c213fc41f0bf5097678181451e8e04340a7900302a240540a68fa700ae017c0a180612036008400f802701da225c20a841b083e40448079013074209c4a69827f10fe21f44158895078a12d42f485eb0b5e3fb480b81e703ca403423682f904ba18f213fd4e106363fe20d2c503201e405c20e94ec82471234066411da77214a42af406182463fb4781827f023a047c31087f31cf206247bd90170216044c0888f4700c2069480a85c502d2158a0d2c061008a00cc02e80291b6a36dc2819513201e117c1ea90130bd217e406e840b0e6a46543ed8803034a53247fc861f0eda4dfca9190108fe7008400f80ed01721fcc80a8503201e2dc623490168fe7108ca954621823a00cc02e80f9004200a47d3818503163dec73c90170216131c7a3804500c20f1c80a94ed201e121c8098405232a200ca4985110b861562243c0f108ca024c48e43c78a06544c234900e84ff048c7f68f0300420f1c2458f4704fe3e9c0c2818b1ef639e480b8487202a131c310840b080e404c807845f1a7118860a280450066017443844c7819e03849b184652025121e0a280f9090e17dc0b587ff20061fd41728120890f170c2b1427f9e060f1c2458f4702463fb480b827f29ee131c2439014898f03d480980cf028a0114019805d01f2102c8ca87f902420b7c172941d200509fe7818123078e122c7a384c71cf2405c0a280451fda00cc02e80f902d2059c80a9003060a0b9409087f9103609fc0e793370bd23fe43f99193202109fe02e80a701564654a60840b201e404c22f85c916de15245b8427584ea19ec13f44c7804203b440b82351239122e00f810b1ef606140c48fa71cf2056c44b43c780f20fec20b8421084610748089013202a403c0a8806102723d1a030c423202a107480784172022) (ReplayFast.packedGroup 6 0x126a6dbc5fd03cd30e6356870296e303bc0d248f38d061a3424f487f81e211949b14871872a3d32415c3a907a120a611390e29037027c04e868e8ff703c488747f985a200b23b0c0eb09b51a2e36784370c931aac347463d924e18860ba802c87871a842168450863f0c7c1e1461f8f164aaa303c6ab086e0a1490e45fb885211422fbc5e50bc61cbc391852f0a53104c1fa44c795f62b642cf8b08854705840ce429b85461a0c14d44878bb61afc47944718d5e5122233d11f0e9e19ec3d043c78f12119c04891a72231017e02f846e86cf075c0dd4305a56e11d2181c47108ea1ac4a1b42fb804a00a427c81790afd0be638f8332838b03b40d2c091102d04e63b0853f24c9047639c9294821b02cc11d80a080c33b64846847f210d017e35c881708f1017636586248027465445a85508003000403f807b002614442fd80611e8e040c781810b1ef6000403f802900ba405c1e3953080bb004c294801300520174000807f0a220fdc0fc800100fe00a4009851107ee1dac2fb405d805201847a3800100fe004c28883f70c16017c0818f0300ba03e410e822304523fe47f6900303520b949ae81208027017c0308f4702063c0c019800100fe017407c80132022043409c901b043a088c114811d1ff23fb48019015008e0b940d281210ff21fec8ca88730a9a40642d785b12026405c37d8367271639e424680d11d85069609c901b0026404408e901500c23d1c0818f0302163dec01481a52a6104e609c81c5201d09c63538602838b01847a381031e06042ca92413980c23d1c09f8139202a01847a381031e06140c1da862b00264044000807f005207142fb871718721dc480182211fda181c2f58c34838b04e480a80611e8e040c78180010436085c8018fed060a1dc41728b868273004c08e9010821b01847a3810d021e000403d807f0052071480981392036103c2049015201e149c9bd4139805201847a3810f021a0714809805f02063c0c0858f7b000201dc02e80f90042087411182291ff23fb480182e5023a405417d81210ff2206c99b82470312101c73c900f08c602ea08ec06128763d1a009c0611e8e000403d807f005236d46db801308020ff42019015201e406c999811c8027017c0308f4702063c0c0858f7b000201dc01080131ff2085c0c281891f4e405c73c9521090e403c80981390a060be480a401380263b0c0308f4702063c0c0858f7b1b6a36dc0c493b71cf104de8cc8884802701847a381031e06042c7bd800100ee0084009827120260614181401380c23d1c024805f02063c0c019805d098e004c1ef887d0f9e034c06b8fa7026e404a263c04900be01847a381031e0600cc0858f7b000201dc02e80210c420f941ef860d0742406c807822304523fb4801861f0fba207426395308c3f000403b802101ae034430f462180c23d1c0858f7b0116012402f81031e0600cc000807700ba03e4010887f10fa1f2c3e783a101ae0344807861fa026443c73c405f80c23d1c0818f0302163dec000807b00ee01fc02e802100be015c0a8814f202a400c10d9439044208a47fc90111fda406c30681a90abe144480c81071d86022c24180c527660f92083c0cd08f620a2030c061000201fc288807b020e17ee2af9014896f0d1425b884a8bf30b6408a45f787e6539c1fb432d82264de2083c32d00c3041c03083039f4e04de2e9813685f7000403f80290a06544c181900e826f4b1c0004107a026041c0a28f030292400c0308fa705f603e409b42fb800208a480d82211fda086c7fc807f0052201440e82fb201e17aca6482df17490bee5d283d107aa0bec0e6c6b10c05041e022800100ee017407c8021005207347818107021207142fc813310061ff48ca93a5006a39e440b868b1fd9153e1d0950c88db11f4a8641cd80660114000805d005211b440d85f908be4654807840d2036087411182291ff23fb480181a905ca07342f4952c898f0b9499b8247102d11b640180f902650186022805d01f200a40a380611ef6044c08881051e0600cc236901301c20714925446d80c23dec0828f03004211b2030c147008a03e4a498061100512e60d481ee8917116c05c445f806e10148ca4061800201dc02e8021005206140c38f031cf2405c083810910e202e48078465006e404c07081c52329000600081051ef601847d3848b2026117c80a84c701e2061c73c445f8bee01847d3854f1d86034c24590130002040c7a38147020a3dec022805d01f200a425c9011202e4d9c8078037080e53043e788030fd6117a25cc0611f4e153c76180d30002040c7a38147008a017407c937d1006530425c900e8bef01847d3854f1d86034c24590130002040c7a38147008a017407c8413083e10648089015201e4df4a6088028a9f122c809854f1cf218f4a80454f800201847d38105030e3dea263c01f0032059420f80808973122c809802926ce405a245c0611f4e00040818f470212041c02e80f9004200a40e2825d1cf2122c01b900f0972039443844b9800201847d380e102063d1c0a381051ef603e476184c7202212e41e444c7891600dc807802908220f442458037201e03e402e800102063d1c0308fa70052041c08481c504ba2dc473c448b805200040838109038a01847d380e102063d1c0a386208793022ca7141c587f610341ff901b038a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1e14e829b0dba490a291c2d507063b1c2e893172a8a3ec43b683330a4604fc997817b0122509a7d8c655268e0e0ca9e94df2a420cbc3ac81ed196e544c319838f07223ec284cc633239940963c5876b285e44a40af81409d8f0b549a383830f164c3c3b68333066204fc0f6823f262e07fc0fb817b0caa025ca6e952105421d6433e86dd0a5632dc319951321320cf41c78b771d8e120c81254ddaa520b0407b85d4a61f0e0c3c5823f262e51bca9a930f2a524ec4a9094dd0caa18cc19e838f2a4a40aaa94c6572a3303cc0ce54dda8de4d1c9d895210caa537431995130dba37640f69518a61f51bca9a83830baa4c3c32b80f7058207dc985832ea61f3eaca94930ea76307fc9d8553d8cae54f42af54dda9ba1d64a905545834650eca175543844e0b02a9acba7190a047c29f8f2ca61f3eac29f953516a132fe3b5930e996f2e9c5b38cb7197e18bc3a4550daa262e8c5b28cb30c6e1d227d5d50d071e0e447d553d5a7aa15e2aa0c633196554fe04f809108e954f603c91b2aa7741147868503207d543680283931f691936326950caa7313a42b6552f84f6540497a551faa1e180420b91329147228c3b954dda9ba54bc5d454ddaa624d1c31994dd2a3e2e2484e9255023e3cc2a8fd4dd1712547c5a8552faa5e2da2a9bc0f7058154d61559006aa6332fc5b28ba32a5f047c1558f04aa57326c618859f190d54a619e95258a7e2e22a90ccbf16ca2e8ca8fc2ab067a401aa6ec6bf0c6614fc09c877329ba2d0a326c3830c9a42f2a69c29d23520a9216dc2db27160dba326c37506e61e7c357874d07061e2c16a823f262e534c9eb864d0e4a1dac8fd8579238e1a04a15807900fe545491682c12a2f07ec14f54d38d5e1d342f0938b242e545427e876d0ed6534ca8c9517065e042c0a0817b0cae025c14d55198d1e027c0bd810b053a468c19754d383ee50cca39c65d0c0550ae1e89133a8561974300464d8d5e1d342f0873509e615dc49c868f286644cca39864d0c3513f6357874d29a600fca8a85e10e6a0cb41d883ab0d1e13f4a8c83312866186c89955198e9a1abca8a94c703c60d2c899813d0c360ce2a8ad4d300fe1074a8a55178d5e1d3484e94c724aa078c899551583c6180aa89c7590d7e18cc30892610ee9544634c8252aa1b1efca81c6db230153fe3c084e9121953ee8b894ed8c0642dc30454eb8d6609843018609083a44b2a72d09d24a951ce3018609083a42dc92a9472a9c74fac3b954e181d20b0209cc73d027153769f59154a9ab508489a836ea9a71824a1581e2a9a30b5498b84f302ee13e449c81fb0059531635586cf086e487424a933325ee11caa60c4370d56487499984748ce710b433988cd237a23046325271a40e13bc2d092711275435e9c590d6a71f024405e50118b124042981c6370e761a4c9d99447054e24fc9818276a1af0b3c9c7810521ae3224184538f859e4f4c0f2807b04424e3aa59c4170cbd524616681d5287d520e0ae8140a89307fc3b59385066218aca20c33b0ee950fe11e81fb037550e6909892921ba42943a0869b24ee0d5438794378cd6450aa1acbd301562d1aa0ec69b0e8217ba9fdc43b0af945960c3839a85a71ccc16991650b014fce223802ca7db07f40dd53d789f211142bc51478876451a9eac72f0d1d43a626890e8a7971b3c24d53a9a7164ea29e3c63727774d5ca234c5f8e761d0462f53b98452197a9d9c6c10d26511c31b93d4a3731b5c9c281ff0c5646e28f1c9290cd6478a9d5c23921814e8e11a86ad0d1d4e860d19385082e0fca46ac6ad088223529cec4f3238d347e35c94291a3e09ea9c5c023004e05ea9bfd3ed0dd14a069409142a3a313548e8537d858a4f5a6a1c6371a8546c63c591b0a1631dfc85852f38d124bca001c40100050c7e203831ea6f70834a6844b7829212da9bcc04929891d263a493ca90eb055443a52378f1648da91cc05124714b1e3a892c6a55f1d0c957411d8eae047212ec0fd04b94dd603793ba924b08a49d0470b8cce1c2a10bc21712493fe60a58ff88023100400843c788ca0f1a1e4c0d70791095e06d8256a6e7035ca72536b881253829b3c5e12a21186e10e861aa4af052c9be42fb888a0bea24ec40109391f8e0a593aa8bbf1d6492b45dd8bba1f8a0d8c5df03610e962ee83a484c703bc131500f8446403a6dbc2231b6d17d621085f488cf0dcc233536584464dd2086c43d021905660ac94fea6bb088c9b9533784064cda9adc693278d24563638914a64b1dac9925335843e4cd2485c75d121523ee3ae88fa91cb08e447248dd844a2372999c08f29b94bde208943690771d8c41d52b98ea24ae293cc41124f1449e2089126a22300f488850b18bb642c48bb52f3865a027c0c152e5871243023fcc2d30ff14b1e0f092b908d250a295bd16d0ad90b9e39f82e6a5574e4422e8278a4cb07b4198523b856e4bda8f1d0dd06a1474e1859125066946661c2817327f60d526f1c6610cca378a887c4230ac543e611291d284c7087c13182c0a01b058c80650e387a207341ea50cf8816038c3e7501381e202fa808c6b50f41403e20e9434a01b52cca794ff98a2e03f40994fed8dba38127a6c5130b620044a1f854c8023144c23e83de8007012428b8011298a000c8674ed9808a052c3ef4ec383c64b640f2429784820a5c91d4e1b8cf2) (ReplayFast.packedGroup 6 0xd5aad1c6930bde4f3446c870f28fb22ec86e947c996f0c34a5594a4937b18ac9c28cb689275584ab782ab092629f2117c6930bb226f44e08783233656445a18b590d8610c427481730ada230446291f511962334408935b0dce08bc118818f031a0eec1df93a502361f221d7d59b0dbe412c6ea959f0caa466c3b581a303fe1cd41d783350a564e82ad0d53f0305567e1da8b5f25ee4d6c0d191f516ca247c2ef559d88de11e4346868126660a7c18a82a0ab3718ac319938516c95666387875906a60d5c5b2838304564ec2acac44f1e513c6e9cf830b076a045c2864809967e1b7c40448e1967e1b7c238880996be0f049e7935b16862384454880916cf2d640b98b6690131cf48fd90c709ca4b4c5a84493854e0b3436f87bf0e9e1e1435b80af27020ddc2c485850b96556caca81bd0926076c1848117224a48f440486371e36558e1ca8fc8901320249c28395196e3f2291ec6550cbe1dac03e94f29e371a4c39e86370bde47d448f93cd0bbe1c343aa923d066a07fc5fe44938e9e0a9c35b8377270216242c286df0f0a556caca81bd015e1cf419d82f710124f3478d875509260bb2404c2a70e7a32445fa823502e610b434b827b2a1a028c46088bf1012223c45c845308aa1b94ab14f1b86761b7c39e86930c6e17bc8fa891f0ef63c6c32a93b9a772105c0d1559782e6543278dcf1b0a064152acac23504ed564e36e84948a171cf4301830b0c56045c2855591887611dc23780f1034a508aa8ed39d08760d1c1a482f121d24e7c3018475079e547444b85d4a1cf1d6c87348298c121804131882908f1563e38782e8ab1b180c30482272a1e068c85b558b83163faaac4c73d0c0240bc1da93e6816302c446e88f9287e395423a8e6f0762487a058ce7d112e02c40c18fb0aafb3754abe904aab0f3394754957daafa53caac2cdc5205e19543b594f300fa560e03d865eaa873a04803904b01de550aac0c6990bde238c44f88371202094433586e8aaff20cc129557d8ed61952451d5530cd2228aabdcf05244639521e5c2f1083a4e7c30183cb075649543b5936691470f049f0935a8a17228c28548df8d32071c31b93cd0bde1c3c46f4809aa1a20240c85579a02e488c74555778d2618dc3735575a13a51a49dc8f30a47b1cf41e0935b247a1432ab9c4a50dcd4f3e36186370d260f04252935b279e1b9aab8d03328d23c5aab7d5610a462abaaadc2cd25724b44aad924d298e1dac85b485f8b9a174c7f24857855608b4478885710aa437441988a510be5444284818b073544de4168837117624242b684270cd244dc23a556d9f0251bc786556b82e62c22ab4c1890a19559e0f6833b0661559629f850886b31e0c45f88c5121e46f433783588a031cf428055638a061deaa92c4e9086215b2955c4372a490ea611a83a90d7208d42f092b903c24aaa1d4c5e10d664ae41d49558a68310dc9a09524aac31b6c1c6909aaabf00940158445124d113622686ea883b4e7c20e8602aabb00940148178aab74ae4968936707561072265c4cb07a9556695c92d1083b10741e85557897e555621b847483070cb40c152e98ea24ba2aa9c3c1261d43f635590fcaaa31da48fb554fa69a43eaaa6c80f0321552e34585e12989552605586a504a5551e78b8e8b03163f12291c5230f761ef4598554583aa09f2291d5030a4554d610d834aaa6308e4167837106d94a9e1b892a6917b1b0c45e55298c661ba2a92c4bf093544d67d385cb202d3316a10913506d932f636c9180996b331465a862f1979548631b8cc0aa273c147be81891cf911ae22e846b0d1d5436274942e8a47148ca138b30a9bf3e047db81871d014f3634993cca9bb32445fa942f885a15b2a13c37521794fd688c80b8a7c74e740bd5347a94a024413e530f8d2618dc9ad93cf0dd10ea61d4868ea44703bc05f51cd8cea1a0423750d7a1ae0db28e1c3a907ad468e35a919a96cf2d7c5b38b6916b22cfc3a386930c6e13a41e0842d0bda4f8c2b6515b9232210417445238a4642f61c390bca25300948ad45238a460dcc598500b80c621bc25a45238a460e04815900aa10f01e4823c07d03394106601833d16e540ae597833d152d40965c7833d1935402e3cf931706ba51bc81d934d21f6069491150058eb614fc3bb4fb19f5a3c140c28f7c9e173c347c081891d01148e29183832179331e0b28128996f18dcaa04523aa06148a642c53f20512ea607881a4974f0f748434a61a7ea1dd2291c5231661297e88889d9a24a0c2a326c6930c5a4fdc9e792fe8a4719343cc87b90f3e0dcc1ba8523165e0e0c11f931702ee05d44ec934d23464f5c763804f043607ec1a5806f005927661c18ba9262e51bc0ba817713b22e9c5308a5f190a0cf408f91510eb614fc7859025196d27661c1931702ea05dc11f82d5268e331ca6f954527ae0ccc197875503da013c0fd950d005a0cf44ec4cc78706331c32b8141065e07dca6e4cc787064ec432a8cc70a7e3eac2e98fb1067a0e3c5ce863720553ec680290470dca4102663cc7917122d4431b833d0556402a5d4c4f30af21a14997452386ea0dcc3cf87b90a462ea46638b6919760aac0e3811f1f62195c09691c31dfd3ec67828fef0256009c0f445238f720dcc9a383750f3e1e743cc83830a460cec9a69469234608fc98b93b12a621d6465b950d03da)) (q (ReplayFast.packedGroup 6 0x98e4de86df07824f3c8408b770caa0cf47ad903e845f26f436f822f16e641041318be4845f26f436f822f03622e74648833d04c7047c0b995752ad908be39e88d911c622ec4249597171e40940e741df8dba110434741cf858a4c720d8c3c126b505c60b7912281e7180c3048c6524a902c619e903720650006ab795610dbe1efc39e85230e9e0b3424988a3016216242c285cb0f361e7c07981710d3208b4404800106120c1c89281bd2ab609444168837117624248aa86bf17fa565c64b4001845a0cec1a48001244656340de82f704a220c44168833117243744328775073a1c3c1ab816f030e397a000c0011f4e049c7818001030a062c7bd8e79012206020b8c73d167e2d6434b959702e6230445f88c5119622e48de959b0dd219ac35f835506ae2d9408dc3830e1e5122079c2cd0f061b7c39e8b670d3208b44de80f306120c1c89281bd2ab6470c32a8bf5192232cc6fa86bf0ce503ce4de82cd0dbe0cec1a48f5b0caa06c40b994dd1f1606f49b7830c81635584ab7849311461b7c3df874f0f061e14291811b0d6a404411780f30d3208b405881710cae073c01e81bd03be098c12882c1105a0194268882908ea17f4213843b270a121c64b84e902e644da0e7d39f079e0eba0b8c0b1045a178439e900702e20d0481781cf0bd20b3416f939f06163fbc892955b216e07dc7fd94c9035203fe9c6881481631784166834706920bc4179943f273e180c01f83cf216e1dac0d1936700a243d4a8e90e90162028c23a843d246a3f8a079d5612ade124c08d822f0dbe1efc35a874f2022228c3c28523138626fcacd833701fe195c41483cf075e0bf40ef826326ba0b040798f30875f17841668603061644b43b594f281ff148cab086df0f7e1e14ab7874f0926228c08d86b5202208bc19b959b0bc20b3481780ff05fa4d74782959120462d64281817320523df42e684232b421dac89940ffa00e0d0c1a085e901fd0cde4df89c30bc20b341a3834905e20bcca8e90e9273e180c5ac83cf170a42dc0b9876b26ce56840588f7d1dde062c47c8f72845f1b7c3df874f2022228c3c289bd045e0ebc1e5833704c6087c0f282c1005601e4268841c866f195c166830b224a55f4093955b0686008407c8655016e38d47fb8f6b2b0e53cc053876d026254f440190970a8a0cda1d7c9bd0dbe5602117c9bd0dbe1efc35a874f2022228c1668785138626fc1df83af06820d0c1e58657045e0c2c131821f03ca0b04874802b00f210761ea8478845f2d7c4de86df224a049c9b7955b004219545b280b71f321afc754930f030e0ed411743cb859a5614817830b0caa088ca5981a2877f26fc4e186df06760d1c1a4959f21d2567446e8478839f06f417e935d04a23c14ac890231062140c45c90290ee617342e887552b423ec20b8c22d0c56180c0de82f104a2401c418882d0ee2229486e90292b1217443898fad07220d4207fc2df1fde0c2c0e79125102a3d243fe8131026a03fc3ad853f02e10ede0ff8330850318ac3199385164906c66488cb7192d05c69cf83b50a15046eab0956f0926228c16686df0f7e1d3c3c2873d0a46419c3ce83bf0bc20f2c2968699045a202408d89f913f606c48aa86bd0d7e1b0c0b88bfd179656343b5955b03b24d9c140810f25c106c648088ff114a20bc12881bd1e36107427482fb17c905c635f86c317fa2f2c0d1955b07e250ec6428bdc823708b434c82cd0dbe1cf405595492a8620c44168835106e0d041a188b921ba224448491550dda19a435f84af095611541da8037076e4e7c0de82fd2af6046c28187730e1e1d541ab835102e20e0c19881ed03fe06c452e90ee901308b434c862b0c66180c3009385037a0ed4a878bfd04a202ac41a88912296115422b8c2f084e1284ac9452d8dbe0f2c2f082cd167e566c34b88090cae56340ef82c100f24ee437488ff22ce565c5ac82fb28561dac0d1955b26ce043c29653b9859a1afc3618b6516861dac0d1955b07e253349b34809ab362cfc39e902f101239f49dc890111fe22e48b388532b2e2d6417d841d05fa17f478290230312140cacc8772a7732cfc34b86e90dda1afc2278b6520463196a8781a2901302fc99380bd00ea008404881271f610efe83382cd0e9e1e1436f89bd2b02202434c822d077e2fd4aa4882d106a20dc45d90dd11222424632914b0dda1ba46488c2909421af435f91fb088232cc39293d5093607fc1498330877f26f416686df0e7a470c0df81c3277206f401a865724460c2cabe812726de561c8928343005203e4aad83d70caa42047cc8f6b077e0eec04380450f96029c3ed5581868e0bcc7ad8655205e3cc446e82c101e73aa4079958aaab71dac0ff8334a7730b3436f8637238656140de830aa0cf0b343a786df08e2419c18389bd202e087c83582c100f2197a8e1c6372b01419e23886df137a40de7ad865520d53d6e9dc9384996f4fdc9f585de91470b3436f87bf0e9e1e1435b80af27020ddc2e185890b0a172c2e3955b11460c24183912503b648f44de901b20c23f248338f5b206e098c0cb853f0a8a011409a83411d1e1ff49d248a38dbe556c166833b069208d44de8cb7037a0bdca6e8be519221a5caa988a307821af434791c31f7e062c78954dd8e7a13a40b995a317ea537434b88c1117e231446588b9237a1ba43ba866b0e1e) (q (ReplayFast.packedGroup 6 0x3f1c2e5906886d70dbc1b582cf0701275e1ac9006878b17ac1e249c3881a1f7a4dec9bd1f9926fe0c48e6e937b0d747e24923a03e0d7480b49098c560ed430048f984ea09ec0de86b325d62e72471c00111c31e3446ed5610f7d228e21488cc912305cca92488b8ee613fc9ad4865a1ba22ec2748173095d218e315938490c305bc478485b809e0144314482583de209440148478d7e54a2422c5df0c5e0cec9328610907f0f04286483782de4c5a1acc359203d20d634a934890631afc31987590c2120a61178b4a90171acc3024809852a189a3bdc77b0b96171c7f0477ba122174c7f446e1871e0e547e646c7806600dc28646738c661d643ba45fd84724b922d5c39103190006ab08001165d169e890812a8a5b0b5ca1f4523888215f21f7c241047a00b21ecc4a50bf50efe1968178877b0f043a385d9085a1a5c8fa888f119a44e43708450875f40a42e88fac86b30e447d643378a063f9217bc69f0bd9073e19e81ce855f08b4aa480ab11e20e4c0c74281a7be4c52000d56100020a043de8b2a850355845984251845a5522118c5051152204a0b8c11f2ae104e636388cc823705ccacb885b06a902c6279873480031cf4ab086df0f7e55bc00080b10b1216143cd879f0272046c19e82c50462047c0b882e90cca19ac9e0884482e30b1439e811f05d220fc86e956b06ad046e5b9811b171d04e639e82a7055604e419e8171046a094413b8b090ce206f427482e7107e22ec131c1730ad905c61628b3f02e22d62128c2c5046a09dc58481bd05ce20fc86e817306ad08c619b83ee82e3565c08f931f117d04e61558b730a5a2cd411a8358816355bc09c85232ac21b7c3df800101622a5c0b883bf2ade148cab086df0f7e00040588a97067a0b143c2873d015e4ed41d74171858a0cf435a87850c5626f49c285e10e9a0abc0b8939d276a0bdc11841718c56566c3018699037a05c2117c73d21cd05c6116825124220b9a079d4e322a902c600095610dbe1efc291817101e60de423889bd016103ceab0956f000204e40b880f3158a1b7c3df87850d6e08d405781df058a0cf439e811f05d255c4421879910c60e5c1c1828107b2098a079d5610dbe1efcab78001027205c435b833d045e0fbc5f2811f02e655c4ab68799213a51a4aba80f304c23c12117d5610dbe1efcab78001027205c435b8235058a0cf434b8337077a0e0c117874d08e20f661ec82612b190f66817900727625392131c33d0dbe098c08f83d92aea412a1dec39710ca2184465885327de1ba219bc9bd0e9a0cda0b8c139000255bcab0852316e605c459a8379015655e20b8c11b171e1a5c29689db13ae1b7c3df87850b5e1adc057823503be2ddc36193cf094a10a43748b9d120223fc3a684711172214c44585fb08a60ed41de80a90c1209840b8902706820d0c2e68063205240b442e853f0b55046e34b852d0e7a565c0b988c1117e231446588b9237a1ba433586bf06ae0d545d182c302350e761c1944882730004ab795610dbe1efc29182ab073a04e459a959b077f0de423880b082731ad43c2873d015e08d49da8139067a0b141d7c3af077e2c2217bc4e9058a1cf43158633270a30bc08f817308620ba417b856c875f1cf417d939d27420abc08f82e91092248c24387750eb23202157c73d0c66320408f915b090d08c63158633270a325a09cc44b055e0ab415582a70e7a275c4ed8139171e13a40b98b77086215b445f88c5117220448de83af0a5a1dd43b98343071e0e542a28355031e1f6c11887e7015914b63158633270a2e8a285d16710a612be2b684ab8ce20d5209cc2fb273a077c5c493a102722dda243c73d20090f2e27392d2873b0aac000956f2ac21b7c3df8523073a0de4470439daac255bc00082a70dbe1efc3c2873d0a461adc0578235045e1d341ce82fb03be0f2c5b99041058a047c174884912460fbc3bd87750a7e1d645ee8bfd224613cc9d8816f062255b21f7c62b0c664e145fe43cb855e0ab439e869707960fbc19e82c5023e0ba442288471092232c45489230ef61dd429f85450a8e1c342868037090e124e3619572890f15942d78a0b182e018c891885d28de169c79743ef8d2e0a9c5bb86c3094a10a4373890111fe22e4429888b101617ec2298171072a0fbc0c6816f22464e845c4813982722e8a1f7c73d0a0606241d7877282e31cf43bd87750a7e0ebc0b88b8887971a5c31586330dca180c3009385037a0ed45d18c2f05ce17ec4488846873b1cf41ce8b7320822f9416283bf823e13a40b982e9074b51f441f439d8dbe1efc3a68235015e1adc15387850e7a0cdc1ac833d058a047c174883f109222ec49195970ef61dd429f875918d60e7464b43598d2e0abc15682a70e7a275c4ed8b8f09d205cc2169597118222fc46288eb119622e440891bd075e1dd43b98343071e0e5429f854506b20d540c680630f9e0b1c164866b0462140c43688210f921b9c0f783a5094a18441f243af8e1e1d641a98ba307064ec21cec6d7034607fc1f790f70d1e0fc404d8448866f18ac3198603270a06f45d18c9705ce565c17bc8bb107d08be11a95610dbe1efc05786b7000255bc3c28523137a08bc17d81df07ae098c5b990410162047c3cc95751e1a412c096807b2479098e4de873d0d2e098c5ce8c29067a0b1408f86c3094a0ba437388cb1089) (ReplayFast.packedGroup 6 0x224c2e185c70aea15cc38193a30c56178c2f08723045e32cc63c92a10c1d224e000874311c61eec18092fb126247d449788a5090a1c4c60182c302de0cf419d82350da20adc91592030d4205c4499880f11720d343c4878d05f623e41d4889318f2217e29f822f0c5630e42e6885f072a40a2449c4f3218e4694223889291f30dec47c901701460e540c74893973a1db4a48802d0216556c9a185390aaa48ba242c23511c61b4415b922b24061ab400086a1060205c43dd92fb126a1f5c49788b9108624c444791f50f121d0c2438845073212140b7955f1126170c2e3870316e618ac3aa8759227227e4640864b18f127e60b784f3218614bc20b83f50c962c72449c16f090e08d491587892246432421381cf030e2e2422a83a9078231e2422c2b7046a1ab4368834d0f1a0e0c8e5952f2a020dec13c83a9037a2112242c6ad048e24d43eb892921ba24bc45c88a51262224c36f8743072e0e641aa927701be19ac33887130e1e1b1c3bb877516e615142a382130942131431a804900861214505489189ce14fc28481851f8504e65a88c17190208b42148138886b08d497a94d31c0a2cfa1d7c76d20190c0647187bb155e238c36881710f1208fc5f28301099e1aac2c1843b2b2243f423a85e50bc2469ca968b710e050c0698b800111c605c45f283af11220cec2e585c3047e1b443c4878d271e15d42b982d5217a0e1c1c083010d1e1c6c2f08723222e297c1984301870e42f419d80010e86238c3dd8435125e229449888eb23ea08fc36886770df21a9c9d8829d03da2b1418084e70a7e142408b89f886030c0430acc79249e3202180c33b0eda4cbc297830107b627e43b8876f2272185465949f99f563a447e5818b1e39224698b83af0b8600043a188e30f762f9421a8933101e24bc45c823f0da205c43c4816f271e15d4517868f0bca178c2f083d7112227e40558ce30322140c66e4a2f80021d0c47187bb17ca10d449788b9047e1be4353838727622c742ef8b2493f32fd42ef8bfc91232d7c2ef8b64875f4c5c44880010e86238c3dd8be5086a24c48fa823f0da205c43c68177217a0e1c1c083af145e1104a69804f03f607fc0fb916300e600fc01e806d00de27e452d939f249e2952517c78927a90ebe0b888e30f7600043a186790df21a9c8d283af0a7e1dc463c913917b92246000874311c61eec5f28435125e22e40b8848711222f940b888e30f761b4411f80010e8610d449788b9090e32dc6fa844708821e3485e83870702534c529804f03f628bc8b14a53859e15dc2208447047e1e241c3876d29a631a49b381fb03fe458c52d85df14a537d63c491a50d1e2f745a891a701564e3c6724cb780021d0c47187bb086a24bc45c848702e219e437a86a7234a31e42ef938519013216a6981fb22c52f964718171170b08fc36882b72456480c3c48387262e0a740bb817503f645448b193a2967f06cc13c499f8d56160c491c43b08e90ebe1d78391072a248a1d7c3af071e26f42e8906306ba41c2448d12315f521163a18ac5163a1a8497544b3aafe24c221ad297215e2cfa0b8c171108a238a0b8c8e30f762cbc000874302e21e4c497884311c61eec21a81cf152d10d6000874302e213a43c9892f114a1b1c49488e3170a133c22587bb0dbe16bc5f2834d0f1a0df486e88bb09d205f453e899f045a05cc44883570ada3e0c16382c9086610d4259886f00292f963a1879312521aac26786d1056e1c0c65b86d1056e1c0c3158235059a1d0c3c98929125e22e445284e9190a2f943a881e10eb2510478d4cb7846a17a4642c8bb09d221941c1817311220a742b68ad923264802635c13f09ee04525c2c8e30f762e145844c03a2720f049f34be5963a2c945d1c64b27092e3e2ed92f8921314fc11789090a092e16000874302e2238c3dd8793125222ecacb8ac496e724d43eb892f11720e5c5c2877496d318ac38148458f762c220b8c8e30f762c2447187bb155e00043c6884502e22ce61c090bc82e305c442280010e86238c3dd8793125222ec59c8ad9106e549259cc23905aa1e2c26786cf0d161c8c1c39317056e472c04b817b1872042c5228332908b05c44229316966b1db491b484580021d0c3c98929117624bc45c893111d60b3c3c584e911c61aac26787bb02de15b4a9284270cd21b4485e823f070e1a3c1b8954b0bc617843918c31185e30a43ac884485d72cd419e8b6882e3238c3dd80010e861e3459c817118062f945b9904109d21e4c49788a5108622e42c7811f05d60ba4ab8850d037a1c3c1c083b50eea1ab431585eb0c0a2fd20b8cb390002238c3dd87430f1a1a843c8892f108622e40b88c9b204a2e3c2c7811f05d60ba4ab881bd0e261c3c1c0927d0eea1ab41da83c10c5618146484b6d82ba46820b8c00111c61eec59c878d18d62f1c5b6833d0b1e0dec0b84b3991c61eec56288e30f762c2400086a10e86238c3dd87930f1a163c6358bcb07822e8c6428bbf0dea1bbc59c837d0bc202ac6f78e8b223202f25e5c92911765434274892f114a24c44478bca990b0ed41e092b9177d31ae0008c658e861e4c49488bb106e54325e5d56926292e8e1da83c1177e1a9c96c4b858c560a9c38144cb88ea132c23b4b778d0a1cd25b3c40f00252d2e25f85d485a708e41c042d185a20b4a52ec7f90e6927ee9eb93a093b7)))) (q (q (ReplayFast.packedGroup 6 0xe94659942719593dae2c59380996732cc7b584fd1122162c5458a71023e37960558de49ed74c5c1d24df18d8a42c26f2d46f271e3952659ccad19661e8c1d284fd06e61d3c6f84cad995a32ca5c5c53f1d452d4e8cb87a0874b0e945514b3ba2ba42a240ac7a30f890e961d28757070a1c2c7d38b3b102a3dac5c54815902a0e947d38b3b070a1d5c1bb8de516a63dae27481730236142c3358f7a9bcb0e14116811b15f906c6a2391af036120561d28fa71ed61e8c6f242c785920b1c3e4881503912f7e34e83c10d521e1436882b7075e08d4213938304f606f405193e125d52cee38583850eae13f45b78bdf09d23efc1bb8b3b02e608b4478919910b219a495b4fbf89fa1c2c5b7874f0f4637c63e286a91be13e9e1d28cad8f461f02448c4fd15710e9627e8cad2ac22fb46468bbb1f4e0e941bb889116b53e9e64683a51bcb1f1435484fd0e9e37c2656c4fd0e7a55845f68c8d177632b43c989291176565a5e5c3c1179532a61e08b0a9233168c906490d8b0e1e82420c6cf09821c0a38ac77f0e291e0e250914085cf0b143c1833d0eb614fc273873d090e2464420890d05ce17642ed8de5037a328c65487c50f32192c3014f8b8b424a8a7bfc8b928913dee49d9142945f469c517857e94ab1dac8fb44fd89fa2954424caef09ce14fc4248a8a9ed73c6c5514a5596be1ad427e85590e9e32cc52a83730f42161c5778f5b0b422bf27adc53f20c92956ab087c515de55845fe8757154605fc57e858708761e1436883af14e2295421d87ab1276214c478816f0af9295652a94569e3b17843a690cc9e371c2c54544fd89fa13cc21d8b5f0b0e15e2748c6c10d2a4a0273cc33d0731397e0bb817518d225e48a84c818f121b4487f4bfd97ca2a8a27ece5f17fa0b545af87850eda32041c18a0b18d22a2c538811f262e42f411f946f271613f40f48b0b038e39a63cf8efe9903397c5fe8b5f1516047c6404e5f97fa37d65af8deb86e642f2640c387262e42f4a378c8097fb2ff4ab08cb78dbe1f12659d561162532063cf8f1e8e170e143ab877f067a0b14385850118f3215463c47158e161c5448791bd18f324f49f8470b8cde1c2a60bc62f0bbe49844854bfdaac22c4c5518be5161e558457e84e902e6142c49d931122ee2b34a0d8b0c97eb1e7c7b743a5874a2e525f2c38516252b365898afd0b462b325eec6d1231d2e7635192809713021406880ac96e71b449d14b658836158a5afd5610f812d4609e910e87df14cc298872b0e5e13dc27a805107dd2c9640d83be85a70b4c1b74a5f89f605e252dc3610d1d295626094c094a7192c3814a2f89f213ec1f7c3ef0d1d27e635584c12aa9237e260843708e522ae09789f890931cf419e811f0a1222ac45488491242237a1d2c17309d21cf416283a5039d282e1ba93aa93f30cec88b48f9860e403418641839036060a471c3732319237eac7877691270b541c48375255922460b99597118223144198811237a0aba42fc37308e24e043a78373059e1e8433d90d6908b0cf446f470fa21e108cac146158eb649ac11743af8d6e02bc97843a98942125a079c6bf0c661d64079434f8d5e1822180c03f007a18220b8c595241904e684e92588003000447187bb165d00060b888e30f76000409c84cf0b061aac21d846f076a1d0c97d892f114a0f2c9ce8afa8273238c3dd813915890bae27395648273000418088e302e21eec97d892921ba24bc452893110660d343c683a906fa0d3c17581390b86172c2e383af0e1e0e3c1c886151f4d1c3e1a6878d06fa1d0c387889115f51c3e7c288f10a7e2d421d7c4f30b02111c05e876d0a5e543c1d7839504a229f21d7ce691f82113c7df413985d60d3c180834d00021e341d4837d0d42238c0b887bb25f624bc45289310efa04e429f92af20c617342e8905d1f8a113c1ca957885d70d3c180834d00021e341d4837d11c605c43dd92fb1252437449788a5126247d43c4816f271e0ebc2e185cb0b8e15cc38788f105d62d4429f92af20b6113c744470f871e0e4489a86159f861bf4242c7711f910ebe1a78301069a00043c683a906fa238c3dd92fb12524374242838f0722405c7e286fd0ba241ac3b8906285d71a843a188f124ee0bac389876d18064d9c5af434f86020d34000878d07520df435088e302e21eec97d8933101e24a486e892f117224c441987430efa121c30a81390b96171c57d8933101e24c4419878909e616043428447017a1c3c90283af069e29f405595490726064a1d7cf7f075e3baa387c6790da224a486e8b730e1e0d441168a7c82730d3417d8523224637ac9d081388c2b238c3dd816f055e29f2242c8f114f90ea600086a10602238c0b887bb25f61b4449788b9126247d43c487430d5a480c11a82b72456121419e88451126557c30a85c30b8e1c0c315822f2272217c5c483a918f1217e11a86d1056e48ac90187890f1a13cc861876d0b0227e429785330d0a111c93b8417027e0b0c1fa802d0a56192ca4887528c2b2114449848511c60adc36880010f764bec49788b9126247d40b887430a46448c42f833d0f122e244fd83a90c2921164718001060205c43dd92fb126247d43c48844912705bc24288e3056e1ab400086a10da21eec18092fb1252437449788b9114a24c447591f502e21e243a1835524ee19ac389870f1806) (ReplayFast.packedGroup 6 0x317e3a38c5ea31f0b5c9f6515d8ba2507a8acc78b22b10b8e39f82e2820f0824083515b80ee197a89bc69f0c5e4bfc9e285de9d2f0f0474b45fb8d3a17ea89ad21b1fd113062608494a25b128423a4b998c6618bc5cc451f8092011428f511b914a22e448443018d5e0c022fdc3c10bf543fe3178be5278a46d23e4c4f30882431ca0085c1253d19463e486508bf7128c2fd50f78d7e1b9a873c3b50c56491a870cb230c662ca245ec6971179435e36184a72aed3fee3b48ffaa1930adc61c50b78052049a858c59d15ad42be2508702a1371e242f186d721fd16f62ce85bc94a71b2c52950818d9e4b82835c14b2915228e35088a2a0cf11042c0505b8d0211da40fc873103d410639d93fea07f16748c143af8f0a0eba81cc6dd25e940de11a86d1056e0a72812d1bd128621648b684ef0b421ebc334856ea04708d41bc5005869a0de27fdc3f10a71189e11a829e84cb1da436b862684b30964132868e8ca31ba437390cf0ee50fa632887690d960fa431242318bb20f041184fc98d821b2456943cd8d62457c1e6802c9f7f449429943cd879a11ba484c73d12113d6e3e8879290bf162c42f4e8581563a1278dcde325010ebe36e83ae9947178c6514e5fa276484a6f3c0ab1c9d0bae39e82ea9bb719d49c9847708321382659c2cf061a04149e94ca9823e3cba1d9c3eb076521b62b18534802b21b400a4ca389e64b72638c43b0b0e24345fec71d0af12fb6013817897cf13cc2c09123087616425f2c73d249d2f7e319860e97771d5c8c848f791ee137c9034bb78e9e0dcc9734bb58d82481a5d8c81b03012eae26094c48c2b1cf427386149213139c4844b9582820cba486c6b512192e4e365876b05cd2e2e279932e9707206c0bc42e18c6e1a4c3ab873d127e24f444591f5117217bc1708774911718dc2ec87570efe1cf449f893d23ea22e4445890e8cdb3dec34091a489fb559c339435789d2047c39e82c502e613f42b686710cda43841ab4b75a23624f25b7c6a70c012d7e356827896b71a8c08e4b0da24a0cba55cd3d727e615e2551d0a521ba4fc2449c1fb29a5215e317890a90274c0494294008edf1ab413d466f8d8a185a28dc5a115dd14268b387d1256a54e227ec2c50e7a22fc462916d114a210c8de850905d20d5c3b7866f10250e9621d91a485cf1d6c29f84e7115e22e428d9289045d0a0e0f1951528e5073e14182e7284e073a141c7c1039e0b9c449828305cf2a8cab088570ab2073c5af86b7074a1c2c1738c70874b073c05786b709fa0e945ca8b830eae139c29f8789046a077c5ba85a5229e24f4457851b07b60f740d18b9290af55843b683a509e62d7c42b87c5039e0e940578789046a1b4415b9203075e48ac222844711221e6439a489185ae4d6242bc3a5039e13f43e280af0d6e1e2411a81df0da20adc1d7922b04ee09ec42b830f26a5215e05786b70f121d340eb873505b2215a27ed56116be073c1bb87c509fa2ae444881cf0e7a2f7c5854ab9859a556492692e900520d2409348578d1a111422394bd0059212627987890f3e1e649719122839f073c42b8848839f0e940e7885707020de43b684f305aa1e7c3cc932f234e0d7472f4a718eca1cd2500c7890eca46948918685088e0efa42bc857039e0dcc14187c0905b1ea44164857839e0df43cf88570f462ff45008aa3157205bc53888f110aa46f445c894315de45dc117886316192ae6538855915de13f429f8ab9074a469c3d181cf06fa1e243ce87c501563f247514a01839e0df450083a490af2dbc5ad8b13039e0df43cf8a71039e0df43db83a51402156427e938f02de215c5d58bb101562e2a42bcaef0a7e139c39e8857161d2806500868523492dbeab08bfc96b72d6c5894b6b8f3e3dca5adc1cf06fa1e7c1d2838d236d2d4e8dd88f0966f3eac81c48158a7210549174501815614fc74441cfa17a073a141c3891965073e1418b3709fa2d7c0e785010ab22ec429f8b37175602ac74480bf017a4e3c993807500423e147e18127030a3c52280c7a317fa13f41d28b5316d61d5c19e876d09e62eac3bf8789102a43945da85e10e9a2e8c39a8bb70586176c8bb850112792d4e3b684f317561e2450093670bca3efc5da428394e2073c3d182830f8928063c484f30eda2dba141c1cf0e162a2c27e81cf16be1aa45ad88910da22f941c2822d0d4a2f9c2ac87a3074a1e243a782cd16a64e645f48bed08822bbc29f8fc30506379c5dd81df09f213ec120823d0526280401642838f121c8c18c81df050640541ca903097db1564a2b8f5b18192fa601e803b06192806028849f14012f960e78385045a2d7c3548b5b11221a945f38559074a1e2427e8ddb209a14fc60686cf08821a3c12080bd01563a0a5adcb5f0e7a13f41d28789039e0e1438584f30eda2d6c5dd8be497cf1b24214871097cb3c6c0e74bbb8f124d9c5b785e507ae32a46ee4b6f8e9e4dda5adc75716de1d3c16693670e6a2f9c2f1869f17d249748bb41cf839e55845f241cf96be0e943c484fd2ac22fb45dd8b5b039e2e543a78b530156328c2ac8c710a7e1f143cd8de71d123f2605e86d12231328e3c484f30eda328a0e7c73d26fa215442181ce99472fb43a782cd26ce1cd465185e51f7f0f041eb8ddc9f4f1b6c7bdc7650f6932ce3e386cd213532b63e386cd0f692f965f28bba874b)) (q (ReplayFast.packedGroup 6 0xe143d5418f831e1e3c9a943b7870a19aa129d13b2311046622b8253081a038c25d91f111321f3427681190a1909460be9363047209ea125c67125e9063e1288aab031e0f645ff85090d36092c3a887370e361df43678ae7242624a445d83b715ce2eac5e58ac08f5b0fc47fd929f264a04fc8be46478b462b520c7c18f16090aa60558e98831f09445558ae70496207c22583d90a122ffc909893123ea46840de87ad0e6e1a6c9ba820f078224cc4078833111e1b7c38e8a790156115422b8671084e10a42069549055212ec2c0889902de22040c78647072645ea40fcac10e3a207a3d6c2390f590ede3569531221205bc213953884a31e3c1288b11076e2cba335d1890f5619ac71743b787b214241c29439069a2ebc1ec8509242624a485288bb076e2c144888ad4876f092c36883d90a12484c49891f5070a1a6c39b917b0e361c645909385230a18ac9ba85ed076e2d8c355934096c72f8c7c58bd8876f1c7c65f83b717c2056417a904d0a063c4241fc68d09220a92128c3d90f1e142434d87370e3a09446558c47070a45eca1c8ca702de4e14315937525fe2faa128c3d90a121a6c12587370e3a2ffc1c2917b2872484c0b78931111e20cc7428581107e0a9c15b90af04a22d8a857c6fd270920fe368883f15cd3a1638e8abb15812ffe3c78b2e907f109c33c869b07824dd4228862b215d1eb6356953106e24d1a3c7c38d04961b3438b87b48c7713a441f43bd87823a12125cae704962c141de8ad50e3a2ffc8e38b110c762c9c360850907b21eb45ff843b242624c446588eb0d36166c57b878f164218b437388fb09420f6cac952758c5a2c825ffcb27158214241ec9197126247d489c862d0c564e1459043bd8c761eb42ce83d9164e1c7428483bd1582207e8e38b108f5b1d3c5968509242618ec59386c1125242948c4863b235a0e1440f43bd8d260f041de91968f1f1b5422087510e3a1c5c1f8929f2802107c93a424b964e18ec125878f0b2e2c423c7cae704962c441ec863b0d821e3c49d92a30eba1eb440fcaab23622c82125c74f165a18ec2d7850905be1cdc34d8ae724263e2c40f8bff04962b025ffcbcb17fd207e9be881f164e142490992db1262232c38d8719276a2c849fb8a78a6fb18ec98acae715ee3e2e3af8f8aa29b1b543a8871d0e2e50041f8855524e9207e31d877d8a121d3c596869b22d62b5231dcae70e9e4d2a31cc4e9282d0f663a78b2c877b45341ec424b925e2294498888f23ea13a434d877d07820ef48d09139262a143428281ab0c7618e412581510392207c2a85375a27247bc3c8535990c644e287bc62d21ed14263a8850916314d2e00087c68c2324bc45c893111d61d6439b871f0e2e1844ab38774a5b31b4487e45098ea2142457048138e6e1c7440951b1870e42f417a83b6873b0e743d545098ea24b64284934b25f64e1431586d70eae1cdc38f892f125222e48529449045e0e0c8a186c923614d5e0b78f5aa6974d5c284838d10754bfe21d8580a4cb11cc2c851b18e3a1c5c5788acf07e23fec1938628a1330d948d8934703aa458a7add50d225e465a1dbc71f0e2e0eda5a9cb5326952f8665f943b03452d5692d91968a1314249ac8001039d1aee3558bdc8a1314241c186ba9577160c8684509a5b21d4439b850915751aee96c875124c61aea55dcf5b12761aee8bb8b148a134bfc96c9359039e1d4438f850926ea08fc953836f02de1d5c39b87931266203c49788b91262223c945871d15fe29cc8e386a3157610a485080ab0722064422a85030eed14262848751159d14269ac81cf0a121d4438e86bb238e2bfa35dd359039e1d44284936925b21d443a787370e3e08fc953925306de0bd49c7816f0f2624c449988eb101e1aec2208b5517c2163c85080ab07223a0235dc6dd0ea21d3c38f871b0e321c5c34786bb098a4992284c6c50eae4b643a887370e3e4dd411f836f02de1e4c284892911ce22eca869539084e2aec38d87190d1642629bac75126d30e1455250998dba12fc84c8b16a4cb12541ed92650cdd4d66ab09352a6af1d4458e53538b5e4d263a787c0a63f0e1498cd14324c744ec97d490b8eb2498c48552ff8ea22c522ddc7d50b75235e3ac86950c66504a455c6951062235c3c8451d8e6e1c5c45788b90a3a22ac3bb52d98ea21d3c58d4d438d92168c3d34c5b88624b6262ac75726ae2eea627cc4f18b618bc62a4c579a86315a97cc7a3000132e6319862d19714bd6125845485c30b845dd52f1882a0fda975c17902164da2973c33d072d4b862678478a5bb0cf439f8774a5b31b2493852d38d8249c21d4c5b907b60ea295bc2ab117946462cd875f232116ee0cd85baa56b1d5c3d352b1847a077a950c3f12a3d4a2627991faa3bb080c8ee5285810a030a93bc26716e149ae1309432a4bb106c01f804b01d243e2881c161220549663558703099e1f02140d13907820a0292ac0010f81091605e938f048a0db2927c239015e0dd4354878b22ae529413e86f322313d362008f4ca48f08fc958523d837a093a917d4ab2861486ea0e91ef2425484621688cca40321d41cc4bdd8f162f721e2c40907890b6e12182da83bf1e240ef50fd8f1243f28fbc4c5279546ee033937494a71a9c52951b78f12328a8d0c747263119be3ae866ea32f1d0c91848df8d56237a89cc7472271) (q (ReplayFast.packedGroup 6 0x14241e0869d031e139c29f87570efe0b7c39b8717247e08c4282862b0c7e229c450862523ea223c85288ad07b646848a1851f006a19a48cf85dd08aa02941634089911e47d434d85d9078210a44519139234211540d5824b0c7e02240e488190465151e31788fa89231f249808ffb16a25002217c757092218bc8bb893f127a47d445c8be5045e46d42178ab489232c8c579853f0b3617c40e791c7157910be8e381ce8787063c284862f085d0e7628483410922063c2a392131252429408085a30e6e147430891770d7a2b444c28b1f073a0f0c55e46bd831e151c28483410922484c39b851d126247d408085a10b461af45648af5270a0e74315913915691af6284818f068212442a386110eae484c494892f117204042d188132362219454d4611831e1d5c2a38509242624bc45c87370e3e0e0ca248509068212440c78547242624bc1c18bcb070a1cdc28e81010b462b4458f8aa7073a4c5c9ab8abc8a8f063c1a081010922165c0e785a10b4614243a7871f0e2e2b5c4cb899b15f21844591862f085e0e0c1c28aad217a0bd488b833103da07dc2a3442f8eae1cdc38e8717085d12463a78b070d7a29bc2488383070a4a9c55044918e6e14242488b010d3645ea248c7370a12063c28e8b030d961af4537869b0eae1c6c38c8235056e2dcc0d181ff27620a7c1c1849125021b2456546bd8a121a6c0c783410eae1cdc94b892f11721af41c18b9d22f61b245808acb270a204c315822f15d91af60c78757125e22e439b871f1796512458046518a7e17c22a3c5090682063c42b88e711b62f943e881010b2e073c2d085a30e9e1cdc38e87170a8e14ec9098ad7132e2b0c57c86dd255604f429780c907ce0202308c71d229a13143d643c389d2484c49788a50d8e24d43eb8931111e47d434d83c126ea0f0c60185050c7e4802307c385250117c61e0919724f64aba2a3c62f1215147634d8637242614363608757126224bc49488cb117242943748775071e511a26fd1ef232d10ae38e8717224a049c2ab853287b318dcab9434187b222041a085090d36063c3ab8737158e1b2494043d991020d04284871d0856419c1ec816f287110ae080818f0eae142439b871d0e2e10ac8c28ae30c5e10be99f917707b624f429788b9250510ae56e85a115b50f6644083410a121a6c39b917b15c646c454e4341870a0d021cec7510e361c649da8baa8683063c080850907061e9454e878f0c5e184490942cb91764a320b8c17109be350a0d6c75707b104762a181ce820304741ce874f0e3610ac27481010a3a06b449d9167215215a421386bb158506b62f8851c82030e7421584e9023a0d040c787570a121d3c39b82cb13d627a45e28bbb0d261b0431b87cd1116315449f893d1276151c8fa88cb1172459c9ad85ef25de15a41dd820d035a02340808650859717c41ce842b023a0d040c7850d0a121d3c39b893b22ce4bbc27485690cd2198c2ec87570efe24f44878101241a42a449f88cb23ea0b7c59486370f9a1b9c37485ef0a8a038c25a81ad05962262215c42b0f461d3c3df442b823a063c284874f0e3e1c5c28e85f1127e24f421788eb117210ac35e8c948be304743a7877c885f147408e818f0a1a0e740e785090e9e1cdc38f8717127e24f48fa88eb114a22e4215842f0be2183c35ec5df10ae0cec0f683870661183e5fd8c7f0d56133c2c1843b0a7e139c8f0846e8be30f045f283cb18fd10be215893f23ea063c286839d039e0474284874f273a2b0c5f28b22885746c428e4119885e10ac0df81188a3b04741a0874f15590bfe72f91ac823b04740c785090d361d5c39b886107064b7a08ec60f0be2063c284869b068214341ce81cf0e3e1c5c55389f3070631a44c19253262e147417a82ff02ee05d408e8af306660cc429686bd0d821b2409e81f7005a458c58f8ad123a20fac24a49f3831e142434d87570e6e4b7a430d1ad179624f2307c5f1073a063c3ab92a30a121a6c39b921325be24bc1c18bcb160117c60c785090d361d5c39b871f0f264b7c49783831efd14760c785090d361d5c39b879325be24bc1c1851c8683063c3ab850907b221840c78757073a1d3c28681cf16c622bc30781a307b649a444f8509270a18ac3a892f703fe182c45c838505be1cdc98887750ee624ec1a0916715f227cc2f882f71ffe07ce0f9935f266d27ce27f8b07175e15a2430c18f0eae0e7438e874f0a1a073c5b188af0c1e068c1ed9269113e14249c2862b227207fc45c83850e6e1c7c98887750ee624ec19d834106861514429955b13e62f6c84d8abb10c22d3a4f9c7a3273a04f44f986df0f7d27ce4fa89f713e601443058c010ca6474487a80cf0fba1f7c413889903e612f4800460f97b2063c1ce871d0e9e2d8c45c87370eae142431787730a7623a4362860f07b608bc38b852f15f12f8638e87170a5d2f663a78b22979722e4474818f0a121c7c38b88572ace177a5d7d0a908622b0c96d8ad696c70e1449e9310903f11048fb451d831e14fc273851c873b063c3ab850911020f64440881f07390f669098929214a0f621cec18f0a121a6c3ab87370e3e484c94a892f12521b1445c90a5073a2a9a440c74f15d1207e3a78ae90a12484c49490a5235a1e3a3e6c75717764ce4820478fa3622b8a3bed1ad23622c8a286c5af0f464d2222bc75707b3) (ReplayFast.packedGroup 6 0x1afc3ac937e985f1f140008c60985334642818dba97ff1e7c6e24b49993238d25a1c5e10bca54b2427c00118c510be2f185e5085d0da62f185e10caa0da2309c5e31b71154e1558b4886d335d43e2800116921f1400085e316562ffc5a18c291b46376471681571b3608342d781c7037e0da466183450d7e4fdc425884f1202208443988e903de154c200861286d3178c3e2800118b21f140008b2b17fe35d438d8c290e461cc42f085e327ee2404474883106d207b48e94c298bc200046294b438f8a35d4595867d0d0a178429d85d10b9a378c643849b168632ec6148e251c6e12046864b438cfa1a1424d85e31b46389471b8d0d090230bc5a18c310e7603ca6f1c5e318fe378c6d194609bc732eca304ddf8f3e15e26e7d4611b0936e665d8da38c6e18b46614cbb8bc2178caa08cba97ff179c2f08bff1aea07a25ffc5e10bce2ffc10f81e51aeb02bc3df4c878e461cc4145828906612ffe398871b17fe0c2434385e10cee35d40b08c87222243b413d4d7597fe32fea5f8d7299571c8c39785d10a5d329e2f085e704c2325610f81e4990f1c8c398833502b619f434393af053d2ffe17e85e10bce1efc057879f03ca087c03d8077033a2ffc6bf933328c531fe6c28ddf1add0c9e19382a098d344446f44c5d8ba24882625cd950bd6381a623c6850bc219dc2f28419183f11d41eb4c038216513a600cdcf1b720e546ba4bff8cfa1a1c0fb829e97f753bc20f84e097d72c445f1c1cf18952f6e20f91d10ac52f6620f91d497971a548b54bc5a35a454c3374baf839e2c425bfc6a329ad0da65bf8c59169231743268c5285a70b4c1b44bab8cea386a508c1cf14212e769b68fcc96ef22448694b6389de42d25a8c6a10e7218cca039230969f1c5c38e89f29653424476d847f21112c3e39c88d6957b1d9427989f2910311044404abb8db210dc24f4a5d80ce01ac2b149f7a35a2a9a4fac06b00ce156a4f5c6cf00a2012c21b919c92171d6487947638d924ad2386c6d30ec6216a286c06700d6157a248c6950e721434a6b442b807a53f21dec90b15521c342158b2b1652124463884eb13d62afc8fd858515ca1c7439984f908e21e841eb86b7048a29dc1de8b16892327ac2c2879d092205d40bb836113162624275915103bd124629184ea88572cac21589f5161e2ca43b690c70b0e2afc57284f3164e12443ab8b1f21fe3c7458b49f588562c3c2ce8ad288574e74594858513ea4f5c89191a506ba2afc57281750cf21e84238808908562c5c1eb8a910782047c78949f5a73a16142339123234a2a444c58989157e2b948b1811f285a0dd46f28a7693e70134028853893d72bd42cd8b0e8e1b242c276c78d0f7d13ae57a85a515a507062c184bf08f1029608f870d1266203c0c880a50152063449788a5126247d43a186a107824dd48d0927d0a1e083c20781c109d613b40aa90ee93d31ae48cd42a987820aa2485caa907122aa44858f7b0cfa19b42798ae50f464cbc3cb934a9217242c4f48b0f25f22b924f4c59915e9242ea048ad291f302e405f86ad2231239e5828597165d236e35b87a082bb057498548ad8e964c72453c6b706ea08e499587a091470d74199488b83163a0a440c6d9093d21962ce8ad490c3104c1fb485181121e24342844714b91ebe3c48b770b0115be3ae87ae89570e142d0875f09de05cc2b790250955204e2f185e10cb52036116838510a220343848da2901b450c38288508f930a9c45e47a5858a4fc23c7d16d128223148de83b68efb088c0f24751849a33423a7c79d258a1ba216ec12b28de0b72386c6a125a91b1e1b89531059e4ba4a53924c8d87024401642c786e20b1a058c78901611af6389870d0e0e18e61c286259bc63c6c8f187908c230474655853d190d183e044803d00760c2a2eecc21183d167e04488f8858f02241678be9058d147e3cf904e898310dc260451d808e4772284c6df0f8d0226ab080888a0b1c4c2b742c7858e54c226fc33b0bbd0f6636183d8885f105c1fa43c38d5a48ea1cec759281d0d0621d858308dd0bd626f9138858f426495342338b3e18e2044d349011208c60008aea831f1d6c9344119a70a2a9a080c15b0a6502261ce818f0a121d3c38f871b0e2e02240808aad02322c8c1188383254e29ec85e8bcb262e08fc17a880d120205bc19893f703da2ca460b86d1072243f48508ac2823302243a7810123622ab2080c089031e0e741a081010eae14243a7871d070a08c408c8ad721621b240e79143238e24fc56191f526b104661c282310daa0462118c089031e0e741a081010a121d3c38e8b23078610ba08cc1010e3a0e743a78089031e0e141a0849115f2166c11881cf238e2b0a044c18f073a0d043ab85090e6e1c7434d8089070a183c8bd943924261b240b789310b0247d421d844115624d645684089873a1e8c3a7871d0112471c3e04089831e14241a0839d0112484c49788a5126223ac419888f23ea1cdc28e869b0e9e1c6c11983c117ca44e48d0862b0c7e00d4328938515a22a9c5798985163e2354863859114ea16bc8cf80ab04960462119c18f073a14243a7871d15322ac455f86dd088215e42c884c5092a0f6c2a38232811304041ce871d031e0d042ce81cf238e1b243ab877f0a120b7c9098931125e24a4852914301120e0c54c8bcb046746c455e42318682)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2182464c7310e361c8c3978dba90c3380c2d98d770fdf05848f940a79c1221346e88e0310c203bc69087230e5e1cc438d80a70aca1ebc43f8cdd116a1fbc67f48b5809636e2430c5110a2607946ff47ef9c12178c2f287ef0bee30341fc84831bfd1fbe704847b1d0a23242d441e58bc6179443040a79ba2380c4268e0901de3484391872f0bc2179c892858d1bf234ec7418533015e3374022900102961fbc50f8c6d169a22d405391950402070c0f28d8e9ba321340778d210e461cbc398871b02ca532c3d78dd123e635da6e8c0ef1a42532c6e88d5a9bf311942c54dd1830e162c2328cdc909b1c8c39787310e3621346ddc7af1bba34de3cf858c909b06846bb8d371c0238240778d2100760414a658e0302aa0c3c42688b10fd61ff46dd804d1806454467f808326e536ee7018155026a34ea69bce011c1203bc69087230e5e1cc438d85b50b6235dc70194cb0f5e34da6d2c0fd200204ca69bc6850cee4e9c2c6858b004202bc23992c9102d32760a38c89a24a34ea426ce0108160c3c3f7c54d023a1542187ce0901de3484288900102b234ea077c30f1ba203bc6dd8c891cbd10be2e58d7681df03bc66e818b191235da077c30f1ba200e4077884d1efe369402782190fde30c4217815b1c0202042e99186909b4cec93b8ddc8fdf03bc3f7830f1ba2045c7bd8d8f05ca34dc0a78033050e37e46188c9d232a21341a283911aee056c78e81a68fdf011c02187ee9a6f0c3c6e88117042208346dd8f7b1b1d1b0e2f385e500721b0a217c30f1ba2038c06b80e11b7633fc6bb8f7f085d1fbe67f842f85123692187cc891aee10bc187818b19ba21fc703442f9ab610bc0c48cdc81ef089407b86fd8e020b02217d33b061e03c400685c91c0d0c3e019830f1b4a011c69b86fd1b7608146448d77029a0e4c6fc8e01209e10bc3ef87ed0d0a19dc31a82470fde377466e933319fe52d46ad938f06ba11bc3cf837c991306842e58e068fdf17842f38247049a32246c746fd8fde1bf46bb47ef9c1a1fbc67f830f1b4a34dc023842f006617842f3933501de363c1018ddd24ee356c04590fb1aee05343ef80c38fda030a3f7c7ef0dfa35dc706c18b19b934de70080e301ae03746dd8cff19ba1fbe7898ddc861f10bc700830f01c6035c6dd828919fd10be1fd9088861f0c3c18d8d3b028a3e2c0199195100634da187c5e10bce3ffc40187ef061e36ec1448cff250a031c66e847b08fe4cd46ff8d8f085e083c706430f8bc2082c6c79025061d3a0e1fd87230e621ca42f1871b1c061004a368e82a11317842f194e919f9413e2f085e30dbe1b9432a8e0ca04b0bc46ee50018a22178c2f285150a32380c9788dfe9fff0c6c69b8d3a9f17011c0228da5063634ea7bfc1ed2a320cec8754c9d8bc2178c1fd8c9d22ea383264ec3fb193a100c2938dfe9ef71cc438d8ca7061252ea78ecbc91c1a1dc42e88e029e3709b49994f13811e02da742c0850bc617949b995091c0211ec24185291bfd3a0e91c8dfe9cbf0e546bb43278cfa1a1c1934e2f81a6037c67c4e1b8c5e18b45934de5920a0df26f1d2cd2969370e03d819c8547039c1514db98076179c2f28097020a00b26c8c18b19a532ae6558d789b0f361c207840d1c31361e6e18e2c998717842f29474995735b43068d84993b10242078e02992b37fc2f58d9098c73374671850319953166112953698830bcca344c29985e3612600cc291b81213ea7a881686d3108c113419383260da43de884e97ff44946184beb9b72062c0c38d10909f06840c9884f17d5089e1138812948f17842f38c94909f066c42749d9849a2ffc6da484f948e35ca0c9c193109e1f020c9c193067617842f1925513b12f262f085e30bad2efe66d8ddd089e37824eccc5318b23184909925b0bbd228e6688d6f049a35aa3a8c1e505e209ea37ec1672a31064e3438677198632ac37e819304f2228c6b88d6f0ea229f2451ccc319561bf465f86870cee064c13c837d14fa361c3a8839119ae30041ae81871881064e65586fd198632fc45189d90326091c98b837c93b3330c65586fd197e228c16f931706f5228e01c91e50e461cc42f385e50e365134048830b005a0dec08588a2832729f465586fd1882064c398871b0e461cbc3d74193998632ac37e8cbf0e621c6c0c9830b193a0dea0c9c11713b2028c65586fd197e17840b98c630326204449a8c9d1792484c5df4c9d86e22a5a631cc9d1b660e4c6314c9d8722318e6008387155d31066aa8d57072a353a4ecc5e1022e028c6488c9d242624cc4078193033632340008c408ea30e543a88d6a8dfb318c1b489d90df936e69058d129977108c40949d986d20adc6188cc30e621c6c4ec83808dfb1bf46fb4cab995630c40ad951899570da433e86850e5e17846dc81a11976174c2e58579232632ac24a84c71c6136e63988723066a056c1b487c1197606746d1c07900ee204a6c3cdb31b16093466c4d75841a08446c44cc3837a318c2f08b3124362c7265dc67d0cee174c3814c9984f20df21e9c46307a5149e2f185e50a4e0fda643cd870bd63692631c5e118c649546294c638bc6495462c862f18c130c6391873106660a1c6f44c2fa92a35aa309c7af0b1d154e7078dff089e337a1b4c7c50bc200046298c2f16561f143df80af0002184c1b4833b0bc61a4c39d855318b2) (ReplayFast.packedGroup 6 0x145c51580128c8b1c8c39886450426085410782091b66362c6cf8f7b224a5262322cdd9042208346e58d9b17fe3dea1e9c3d3085f021c053818b030e34bc2178d6887a7021c05383d30316061c68d842f1aad0f4e1e980871742029c0608cc31b0e1fec3228d2728ee01f49b781871ac1191604380d90062029c2f08771030e4bdc5888cc30bc21794a3b83d700fa112c2c48583169208cc024948d224a348a119c5e10bc6018c00991d910de221c25e84b50dc62ee43228c931982317c1194bb9997218b43a18233191d2d26692936f1abd1fee0c5808687a7021c05380c119860f4c0c58bc08fd3311c05343d3810e029c0608cc328ee01f49b7818723f903060538bb901810c3e669949b19b1030605385e10bca19dc0608685183d030604380a707a603040708e1c8183029c187947700f2178497b87e907a6021c71a80c11ac6061469440c18e5e1c8c64e81a50a6a523420c947f186e091c70e8e2702da361c33e85e10cee178c6948033023e37b413692771b2a1c0c0608b49041e147419d8c6f18ea31ec0098c1700010c3e3fd936f0ff604b418782f31bd9287e0268a1e861f31fc3f480a707a619f439885e10cee179c38d8cd70e064cd4187830699af31fc0438ba1014e0f4c3f48d871ac6387471a8dd51bda030410a82fd016e365404780351a0e010c6f1430f816e00841874c7f825a1fee3fd80a698ef037c06c8cd6985b05540a38d449833145c3f04c058092011c6d344198832384a5d0c155173f054c6e94b9b81c2364a5b0cc450c5e310a5aec7230e620a5419940c1a90e2d245934087814e021c60c80c096871c043e348c99ac235a43b88d56914731dc60286330c5e31d240cc79f0f8d18c62f18b9b1742386c31b8b9e8183029c06080871a0e172c31847e99686029a083c0fd20d5021e06080a70bc21794679952d177236146168d6b041e00d4025803f1af610345ae945f1afa041c6b78cff01c6021c40c8ed91a62040c8a8808f11460c6c6b688c9266d021e45a8d4f0fd235fc2f085e529520f5c668844b010e095a083cb5d1af6012c01f85e70bca2d8406e8cd1011e00b40818c3116ba012c2f285e7007e35ec5b080dd19a2023c01681031a62517c6be8c2d1ad60a246b681a901d236142068225222a10446bc8517020d2d86616828916ba35b40238d851af610346b5820f006a2d843ee88271ada361410785e125ee32ac6d44b61a8be35f40a58da096bb36146bd840d1a26348466880dd16ba2d840a781511ae249746be4b61985a35ac1448d6d03523614107803505124eb46b64b5d9a423614616867d0d0e178433b85e318fe1c0c451827916ba386c5b04d3b88960f5a696c2890e461cc419c4d21aa0211a46bf4cff9ae236143b88cfe985b36146168d711772517c6be877119fe329c6b94cff8cfa19dc63f8703164d30b664f82f11ae508a6114911498331fec9d74ba18bc62e845cd4a4394862c4260ac065034d3046712847f1c2d2fae23d859d15991bfe2f085e30dfe4702318d18728ed106671385171a8d0306053863108320304a5b8d7e8fe71a6c3a0917a8183010c060867d0d0a17842f28cd100622fac068945f1afe35cc6be8cc3188e31047ec8d7b093235e41eb952d1ae211fc2258d8502ae1dc461644198c620304053867d0d0a106460c945f1986311c24c8d210fe651dc8928c150b5e303c0778c10982b01e4a4f47f3814e030460c8c470fe634843428cc30cfa126467f80a71986517c696818919c6338460a8ce89a5b029c661945f1a4a34b46938c1588fe3052690cc4728be1c8c397852e99ff337c0c48d22988f178497b47f3814e30646618d5f0182357423f87f328ed305628985b118211fce6ae8685014e330c33e849928be3584391872f00f201f43f9852f1ace144c60844198832029a3fdc07d28ed1066076904728ed0f4e2f085e508320f4a318c0c1014e19f434285e30c62305404887fb0936449c0778723182a327439785e3014e19f434280c101221fec24d91270a72311c2f180a7224e517c6074c899c62384c28c8d46988f19f434280c109362b2260ac0a7182a306662394769817302c60c4c158182029c33e86850bc6330c24d9127182a03be0778e2108fe385260ac0a728be178c893872f0e4614bc44d8c0f182216bc2f080a70bca461c1ea4c118b963032607d451181e144c28a8d3e981f384428c8d449137056c98546319136010c06080a70e4619f4342872f0bc2178c6c18d130066322424d8d7b224e035c2408d79221a35fca2f8d7d185614bc0a88513181e30446b9879f182a1a6c3a09213126247d42f6862d0c6247c264ec04d02161b0a644ccc31afd30b62f085e3185a309c316863123ad226e053842f820a0c3ea3b807d024d03be24084831c1d029e70380a7085e029c07785c71c0103be0778d211136356ca658c8901de348445a8cff1c12120433e84a10d0a126c18787230e5e04bc2998ac8913703bc69091251c12363c701816f0e621c6c391872f0f5e327405385af1a76400407e8da51006226c2e38e010816038483580010f4637743cf858f0f7e112c36f84bc9b1f170c0534c9d81de32746904d7780964b5a66ec27907012d362328590948717842f18a42943f040c8a848c985be4312430c46520252136a558816814f381c70480ef1a42213405388c92996)) (q (ReplayFast.packedGroup 6 0x8cc067922102c2036c068813719e635bc159813708060a246558d851af2012c698841f019e021c1da87230e5e17842f18d830a7214646398a25185e43e410f8f7b02ca2f62119c161026e08cc12e85cf0b8235fa12ec0dd026e17446bd42338e461cbc2998161026e08cc12e83d3085e0f1469885c91a8d10be6be85c91c4d0f4e04383b50d0a19dc2e38476878b16bc06d80d1026e015c02d80870bc2178c2e98cf31ade35e420182890742145c65583e317ae31cc43e83c11162153212ec2330b5e058406880dd010e0ed433e86850cee11cc6a08d031c32388424a805b019e0f149218d5e846716bc0b080d101ba016c04383b50d0a19dc2f185e503ca548c2398d411a0638647128e210a2a0f146af88b5294634920b0c13719a2058466f823304ba338406b83d3199109762e7825c87a7058466f82330b5e04dc668805b0ba2021c1da86850cee0acc2398ce9199a1c8c39785e30bca338c29985152a4633ac1e28ccf116a318c61b43c58a2a021c2f080fd20d62bc41e08ab484bb51b40f2423382c2337c09b8cd1019e1c8c3978233244214ca119c7230e621ca42f1871b230e48e20b0cccd010e1c8c39783db0742058466580fb19d2146429c8233078a09746648483085d097628c80870742015c02d80cf248611ec12e43c58a32021c1d087230e5e1cc438d87af085e2bbc2ca8aec846704dc66885d10a32021c1da8c6315b5058666681610a3233a20b0c087074233340b08ce101ae332445a8ccf01fa33a423e842e82c304dc6688161019e476c6724219a736524a09bc13701b2336c09b80d90466034c664828919aa2e442018ceb0566337c30680870bc2178c6538cd30bd62c5209bc23301c204dc5cd8f131bc104de2f382330bc24cd40698087080604dc6868cf50bd60f4c10c8d05078a11a418d8ca519f511a66828d010e461cbc2f08cef0a6a145c57843c581a604dc10c83d31a02021c11984031a1a179c2f0933519ea17ac67b860d078a19f4343870118b202bc152838d0f7d0f166828d0d0bc2178c67d8771195d0866069813707a634040438233080634342f385e1266a33d42f58039019e178c20f821908d233dc3068a4b061d086620f8527010e034c09b83d31a020e8411984031a1a179c2f0933519ea17ac01c805b019e178c026815f0102086467b860d1846191443c83c50896516426e87bb110a342c0c985a507c519160d48059299d149e09b83d30cfa1a1424f4469809e0c3a217c05700b609721e9c23301a604dc391872f03ca104c68383d30a661704380939487a7034c1198137010e100c68685e70bc24cd467a85eb0826341c68585271a0a16cc682808707a6140c8928cec87a717842e38c42861f43e461842b3891a04ea09bc13710fe012c64e8039011e454407c82b3061e351a159c233011e46a209bc08f046604dc8d4413b8bc61794294413787a600e40478233080604dc6a68d69143e061469741378bce08cc2f093350806023c1e9847b091a10bc398871b0e461cbc3d7828900b2021c1da867d08d20a2c3da81930276321c64a936b0c1a04da09dc48d009600e404791510e461cbc2f08aff0b42165c5788b0b0a5e04ec25f8bd905664c82234c27f1a8d10be1198289010e17842f18daf1b32385471b85eb0c1a2c52201c4210dfd0f4e119808f009600e48a885e70bc24cd407c827f07a5097612e813287bf0e841ef43d780ae04c21e9c2330512015c02c8d951b5606a44128130861f04bc02b805b010e11ec2468c891c2604cc1d0825d9006220c1ef423381be03847178c771b7e023c13f8dc4840308041098215041e0c3c6d940a788064652043c0a728be029c2f085e52a5a021a060cce103163492043c0a7018217842f294a9010d072e2f085e7187e4cd463e4087810e09740e583d3041e08cc1008213061e4aec6538d911a290c3e34385e10cee179c6c48751193d09760e58233014e030404385e10bca52a40b1936f085e526c1078cd3030e35420e5c233014e03046618d87010e17842f281cb1c320c3ca54816319c64dbc6b0825d224a3512187c1cb014e03042f085e51a4e0f5c23487fb19c5072e0e580a70bc2179418783d7014e030466180870b6e11a40c58ce0861f021c0e585b70466029c0608cc30bc217945e094a902c62d240c38ce08397029c2f085e51a76029c0608cc3010e191406080a71986361c11983d30fd2221c371808702aa0cec5d08bb9061e28ac031886f030e072c69194a71ab9072e6618bff2936058ca3b8b4926de01e403f84bd08fe354467886df0dca35541608289048e072c6a94bff88f6349468884bd08fe1b9467692451a3128ae371808702aa0cec187806310de28aa5dcd4b7014d2e8606080a71986361c11987e90dc6021c0aa85e10bca00cc031886f0ff652a4515c0a71986338466f94f119d1221e371808702aa0cec0538cc30bc21794a3b83d700fa11a45c8830f00c621bc25a8ce1030e062c5a4430f806600d4018830f19951b8e602831b291919160678b9b1722023ca8d43d387a610be2178cea87a7029ca5b80c08467029c06085e10bca19141e98233295233aa119c0a7018219141e980871742330c6c385e10bca0f5c97b844b08d2337c6718ce119b201243b885b701c22c442c485830dc64494665803304651b8e66f804919c61c8c3978535199a) (q (ReplayFast.packedGroup 6 0xec01c89b10156047c72a44df807600e401f8e552b2a3c8a234c03b007e3cbc281907e885f273c31b89d287c7011492543d394b226cc4e881c724350f1e98b82d5230a07fc3b58938878b281c90189a8866f16743b1430f947218dc5184301867a4dfa159d20314990ac677a8e6d03123dc214bd44b0ad5070601d803f03810a3677b89bf1ee507067e983371ded064601d8039007a39541268efe8283393c77981871dd503fe2cc8ba681774e1450b405386760cf44e582cd0c1d0106ab0899c805f0dd40fb401b80a60204ab094f529ee01044d0877f051a1b742208963017600bc0a0896b0b361d7c273897901fe25540c8897f0782006c9c282970c56253c89c82cd0c1e47d44c7833b123e14fc3bc401b92fe25ac00d803f07ee260c24a84c5131219640e042978bb202ec3b5938503fe18ac89c88d90fca0b0c1628339070e25420c8c96b0dba05844cb819113064e14315898f05232d54117419182c2265c00d860b0d8a0fdc24a84a1098a26245a8898e805f258c05d84410dba25143c4802f0eda13cc861918502de260c14b8997052203fc4aa81790d421e44498893323ea203c158894f023e02940c8897f015644f44a542b1a6ce263c5f2897e852f431c86184410b0e05841d7895512fe252c0bc90e5217a0dcc4a74291a30a260c863878d12c602ec01c803f0b22237c4c4898f023a235a146c95b12c616944b5859d12f20a344cb8585224605e42d2896b09e616744bc85850af21a143b6884921790a3605d859d12f216944b5939d12aa13cc3b687890d420a3498b90bd06be05bc3c88931126647d4465880f0522253c04493671946263c4bf8be513050a4611f8945007200bc01e811f014a06444bf80ab1296480c35982790f922622146c59d12f216944b581790f1a4e744aa84f3007600e401e85810cf21a343428273129e47fc08f894b06fe379a139c76d01120b3405841c18c5a41d428c8f6281ff00e401f81c0808303fcab08053010253dca7a8973008226842d1895b04e609744a8427392c646144c186c50eba4c7c4cb40ffaac2014c0408973008226842d1895b00a60204a7b94f504ba25cc8c2876d0f0a55844d089631306254427480bb0bb61d7407f894f058a53fc49d8271870a45da0b0c74d060103fe1c280ff02c109760bd9316846702241668be883ef08d435b94bc82c31d748bb8715127a0b0c16288b9129e4d9c307898f09be25fa07fc75d0e661c7401e860f0676263c8bb893d11721dd433985df0c562624138897e81771cf44c74053aac2014c4d04055809e012c34686810549014e0298055011f25bc2d2895e80ab0144026876d0a7213cc4af85a312ed014e02881a3009e012c02684970dba437c220843711e648ac33c82a5054e0e0c029876d0a722d3c94d89770b2e25ec26291331316264c9d9898080a725bc2d08976808326844b985a112d500260218eb1001239740728040801300241238f5900863ac40238f45052a3d7c1448f4b049a3d0ca1982f1071e3d4a020c009048e010c44e8eb080133d640b080431d62002472e80e5011e09cc11980ba8013011c7a281f703fe55840218eb1052a3d7c1448f4b1eca0024029805500820e4c1c78f411ea6039c0b3828d010243d4209825d1eda3d9c05680ff05610a36023804912922f144a3425d882610447b3844f1ec108ce0238f4503fe55840b080490d7227045e289b482c3010c758816101ce3d040748f4b008e3d141198315072a3d4a119c0431d6205840738f4101d23d2c1c98f5e81ff03fc3728f4a82c3010c75880471e8a3d946a58d4905220a5c14680cc81ff011c7a2804305123ac2054d32d011253ca02dc7850f160dea02cc59125fe1632007c059001e04dc0d08d30801f04dc02c8d31001e021c1da86850cee174c6a080d719de54042e5846e80b3016402d85d303420162045cdc501aa341a02dc059001e022c02d80cf21f5022e04383b50d0a19dc23795011c3a035c683405b986201640078039019e1c8c33e86850e621ca42f1871b00b6015c702808b033e461c0b491bb24721252045c7230cfa1a1433b85e30bca17141f78495208e0fda02dd38919f2035c6df4059801e04dc39787310bc2179c07f805b026e03fc6a780fd015204dc6a7800f0072033c2f085e700ae33cc06a808b1ade4cd42018d6b02c2016402881e508260c3ca3641618bce178499a8087076a100c6148d4f007219f42f2804f005a4c5c55281731ae62bfc13383c72025016604381371af20e840298059006e35b465581a90f96208c0f840ff826e003c0b080ff1af5058609b80d701c633cc6b7828b1a5903fe43f8d7e815304dc007802104fe35fa02dcd7b01ae038c6798d6f00ae4ccc99a8115048e016c09b8d6b051235b40d4805905be03fc99b405ba8d230c202bc0390bce17946bb400f82c2036c119825d056651b40f2800f1b7a34d406d8dc10a2e04dc6b780cf293e036c0688cf9019e021c1da8d19180206240548d5529b611ec921400f986208cc0b080d1026e033c0078289001a33ca007cc310566100c12e946d03ca08cc09b805700b601640678087078a00346be8d6d195635e41d0851707c654cc442800f299d0f166188233026e033c0068d30856708cc0b080db01ba04dc0678d7b1b7e0034618425d82c2097406e81371af6036c8ae8dbe84bb) (ReplayFast.packedGroup 6 0x33427084db01321b4432442b388f62fac566859516110aa62e187c084eb17ac2818b7a84bb00c406e87dc83e306a4a64862f03e108ce01880d10f9d07de2d28aec8153059405441c181224f8c9b141ad829604ca050c241019602820c8c50f0e0e141a0b8c859237a45b449a856d02c3198c3ca40bb8d6e09d413d81b503cd01ce00b804d23d901c63a192252a7101be16a833880db3ecc3cf8fb680a702249ed40418d9e13149fc403f823e0baa01ec75f0b361e9a01dc6c10dd100e611f8387276100be360915480331a948cf4017802e00bc4c7803b125e22e402980ba802f00bc00b80410032263c3ab806f00da00e401f807100e6006c01d82ff254624c449491f5214a2eec3b1803d0c564e1452b8a35140a237c4f783c10ca2021c85d8a2504e6274201ec0410032263c038806f00da01cc00d8757007624a485287ab070624bc45c893123ea00bc39c82ff0bb2005c123878d0efe0bdc3ba8773067613fc48782c32892183c1e9403b8032005c35194d7131d00be00b80410032263c39c87570f1a1e8c037806d00e201cc94b892f125222e4852801b177646b4988876307060e14017862b0eea0cf401e87bf0d4e00ea01ec9e314920f1c501403b807a00fc5d1939f13a100be01e803f270a295c52486a70c09005e00c898f0082058400b84910c5618cc0b8401782c2010400c898f0e721d5c037806d007a00fc0388073136e00bc00b89b10c0a4e7c315864b134626cc19e8775122e006c9fe4017805e05844db803b008200644c7875700de01b400b807100e6006c0d692a305fe26cc0ff89a5135e178c8fc823f03be0332017c161136e00ec00c898f0d4e1aac01789a705ea18ac3178171a70a26ca0b0d20300821e8c27680188077263c00c8041007a00fc4d5920314361244315863710162852017c2b3136100660208039007a00640c881f70f0a00ec50e89f113720aa411a9429015e00bc51e8377276a279c27489d5141205cc1c282c50b460a5a01dc019032207dc119825d00821d5c0b0803b005e26ac4d881c1134e06444db89ab03ee010401c803f055226bc46f83c502e21ef45d741c1808201bc036807100e6006c170403b83ee058400c8191046609740e0833d00e201bc1a5803b00e6278c4d289e12406279432f8637023e3c3a0e0c0410e16070450a425d82c2010401c803d139e268c4e3823524061ae413c802f13a60a9c12e89c4846707dc0b08191003208cc1b98377134a26ac4d3830f136109761c293b283ef01043d181911376480c3df4191932e00640c881f700e201bc12e82df0696071c01e8357067a3fc21abc03d067a1e7c7f941f784ba071c01d803d143a07dc08f8e6884bb0104037806d00e201cc12e8a1d13e22754119837313ce0e141548a3d02e623c442c916d00364bba154c6b5007200fc154425d84ba08cc4e38357217a27121abc0410eae01bc036807100e60e1400d87ab1276214c478816f1dfa05cc4e6425d8e7601043ab806f00da01c40398357138e0dcc4ee838500360b343d5860f127a0cec45c87750bbe09721abc06f00da01cc1cb846906ae10bc2b18a11034e04740cd9414885f01cc036807102c2091c2c4920f0cbe0b044e9842f055640ba1abc3730e7601043ab806f00da00e401f807100e6006c16683570c1e1f3419d89e50eee237c3de891713be2844852833688d3272c1b989e0872f091c80281c1061f0b34307833b00820e141874357823a1624234430f80e201bc036807300361cec02087570f564f1c49e88b90eea1ddc2ef862b023a4e142c4920f14ad06460b08019008201bc036807100e6285452789ed0e7a1d5c18789cf04660dcc4f1801b059a0e1430787ab067624f449d89431172214c3eb877711e20e641cb811d030a16240c8430f82c2293c0208a1500de01c416f870b067a0d2c4f190bd048e01b401d8039007a00fc038811f1c9a3bec126879f1e021bf423c42a98876161c23b425d8c564e144f741f7943a00ec01e88688033265c00c896281771cec02087570175070639d80410eae01c4037806d00e6006c02983850f5624f445c80bb8eea177c31580ba803301c4037806d00e6006c0e0804103ee0aa40b0803b007e00644e68a31023e43941e089af24060c3c32f8f24803301043ab81610efe006400b84df139e0d5c12e89e289bf01c4037806d00e6006c85488bf114a23048fa873d07821a745f285ed0c7618ac08f938513a10aa60b08a4f13aa28f43a383c109d242a445f88a5262507de119837706e6006400b818102c201bc036807100e607dc51989b113c613a42168173045a0e1485c41f7807600e401f879f243107060e0806f00e605842c285630552137c52789d521ca26e43cf81f689bf058401d8039007e047426f8f211ca61e7c1e080ab03ee26c226fc161007e047c4e783c10a3d0aa63cf82328383058401d8039007e070452783c11e463a6408f80ab20a227541bb89b8838301bc036803b007201cc15482cd0c1e137c3de800d0ac604740e08ea303163cb226fc2a9270201c4037806d00e6006c0b08039007a0b0426f808719ca36544ec83c11361137e037807304e6157c234909485530584225806d00e60aa411a9203015e1adc0ef84dd09be047c4e789d3279e2722154c039007e149c4d182a9139d149e01d803f0a4e0f0408f8f228a4f)))) (q (q (ReplayFast.packedGroup 6 0x10c75749df80863ab24ecc9d901b2038473d49d99cce03747d440d193b23ad40688e6681a7034c4ef80dd01ae38ea4efce6b01a23ae2069c0d901c2034c72149dd843e089417f49d981b2034c71e4145829a05124eac65d0e1a02024d4c05108220202126c24d1351274e06a80db1c751f2e02287ca93a3082c3f0414582a2051479e49cf828e055477349cd8bce19dc3988ec305fd029e02480a6939700dc936472d8e5a1c8419949c98cee1a1423949c7938e401c1058ff2938f08341088fee938708544e143e58a2e495c9cd83e491af0b5446b49c5815629e20a0d205028127060cd8a8a937f38fc71c8e411c922f0c72245bd8b7a0cda456c6971196223c22890e70dcd1d2e3a59312902b02242f1876b26ed1ace11a85e10d661a3a3a2c81510f115460a585170aa108a610f82610581041e07e840b020e0474456421980a2105c11440118a2e08640084339858a1d1419c49bd81124aca3b0c2cb12521d82255c78f095526ee29e91910b36436a4dccfcd1e3e06147c649b782e62aa24dad56b155d146e0fc851b162526ce7538f9703123cba24cc4370daa12624d8c04d009e0cba4d1c5af1345146e28d8afc9117222c7de49af9d1a3c640c58fc69357414c78c850320c926a62f58a7283f326a40fc8b089353166c2cb8aec934f515c2ce859b1591177661085dc934b02ac59949a38e2a165c56545dd9816177464647d58526122434747078efa0c1a331c6630e0e15a22dec9410faa16f24cec62b0eae4b72445c88b1e21265e31592dc931f13cc3bc4851858a0d42388c44510a11bb639d889f117217bc3ba81bd06760c1a226c697095a1bb21e3c6c1045a0aac1c287a9105a1c4447e844c854b1b5c11f838703fe4c5c1e394d3012e0a924c4c07d2585260e06482b50c4d26061c29143217e49420f1c2f103c50d9e11b83668c534d7480786ef0c51122e88c848a92ff01147fc8401249122b60a5855123d606b2433c7570b2e1e9a42cc4f3002d1dce07087770ee60f1495444df847e4c5c1c3805509bd00e601c8597250d1f663ab875d164116ae456811f0b551d863ca87930cc21c143ec47138b2e00e43d5918922da4c22335c2cd060d15be24080c68737104c24687608073165c4a088590cd625fc2b785af00722a9c0cd9317034226f201cc9410b2e1eac42c866b0ebe460c988886703360e6c153803913050d4e389835292ff25042cb87ab0ebe460c4c0897f262226242cb93110ade2c824c4d0bd02e6260a4bfc5af0aca16343cf897e930315942d78d3692ff25fc4a089810b2e4c448c187ab0ebe42f44c1cbb3230a2eb24c0c97f1282165c4c0856f8d8a15ba4c0d0bd154d25fe2cb894110b24bf42cb8941231120b611686c1055620b4a8846e18dc225e697b830e90b710b4a0c92308b9f06f42e747ad80022ba2329cb11039e2b7a10ecbf51ee507e62c98afa82bf07e43298a54802f4c048b9821d03fa0fc43b586d510b61eb42978ffb027e057c4118017093d25ce889849892d71e049084963817a02fc010930492b710b49384955812205e2384c385228624ec42987d10f261c2485945f38d3617cc9094915922a454c8a74741a242331a2f9d1ef006a00dc3a085f287af03f43f587fd07ae52d24a8c14b02a23ba200bc01717b1253e00b8c029297005c5ed4851802e21424a4c01716ed251e00b94d48f5b005c3d64945802e42021e6c017079924e600b8cc49123005c4484927802e2ae2487c017176d241600b8a2e91af005c59a43ef802e0fba455c01729a1227600b90e885a3005c1684887802e47423fcc0170ff118f600b863c910b005ca10487f802e4f0a43cc017268521b600b923490d3005c8ac4849802e48da422c01724650ec600b83b0907f005c84f4823802e45f2405c01722c51fee00b915e8fd3005c49347e5802e4412016c0170059020600b80808f97052c60c47c984f608ec11c817888930d741bd409f813e11223bcc78714e11d4e11f878b29a60a9414e809701361be44828731050919960a481308a3b00d428e43d98d260f622eec5af0bb9092e332824a8487027412147518e5602a23a3c78b248d1c563d18bea87971cf41e541f3840607ca34ec6dd107d0a0634e82808dff1ce4455456b8e7615aa37ec59b2539048e075812287bf0ff41ef40a1888602821e3c387078d12e610184b8876713d41d946e18b12468a352c2d918d5197e04492c08c3f022430f430781120c1a186c08906190c2604483088cb302243a94009808a0022324c08926c910d601184348c8b1a046ed463b8b06564231cc73b23851886a3b91068c1f022465945ed8e7e21122efc69927d1173e39d93cc86b31b841ac45c58eae4eea2b5c757278d000e0a580028a4f1a14979451f9a3a021a287c08927a5141e17e926a877f43341df44ff8fa2214c16292d50cca0d42276c37508e10ce63af8638821f0ce4198810f2905137e00b81770d0211046424491906a259a23fcbbb235e4d6a234c06700a2013403587170e3a21b2217c44f1fa50f4e1b98470878b05540a98776872f019c60a435780a2012c7f08ebd08fe3f720e2d1c7284610ec9ce9279238a104c20a910b08f2175435c81c4861f12fc92084971fda4e4a121c01704861882185c13d0a650bfe044830a85ef0bdc08e8b110a7a2bda17bcadf15b6150457342e18912) (ReplayFast.packedGroup 6 0x2df2527ca4f1f85308633c86810e05307e93c8fe32985306e207840b212530660a581511dc52cde59b8fab1f960e5480e4c17824600942124c158cf61a0c3814a4fa09a0e4481848698f121104527886883a307440dd4973860625ca609c14b02ae3cda608c037006a3e720a9c153028e3d3a5a7cf731fca3cfc5a78fdb1fa603f41ef939b0359302e7538ea30b6639ba01cc0391605248e35a892285f31c5c17c46b38dba1aca602c0f126c5300e03c915a97f702249bb4bf982923cf25f6c65906592f5e39f8b76979b19ec14f4b778eae4efc3ba4b3b8d822cea5b2c42d25a52d3e79f8fdb0a2e3f92566ca9d154a0f0454c4a39870a2aa2308c6111876150429e8c60901b1a8c4064a1b8d921d0c94a4a17847a4b621e1c6d1056e0f0c702951693af418c7e285b320d116d650b89d70b6616d48454a179fca3fa42d88fde899b134c26680809403087c76149ed846e00b24ebd0910b6e42524e7c78922c107560ea859e934710dc3a344ab8b4212aa314c6f10c51253e56c90d914f921a6356917e812b4ccc05e9013012a126a420cd81030e339a40ccf07031639fa3f2ca171d751c4e78f8f8d03123a4a387c70f1df239c40c48f748e1f1c3c77881871cad1c3e0c581851cc91b4e1ac86d31f6d01be16a806f06650b8607582e080df05ac9a6909d0fca01ba314c6f70d1d06ce6db81b30c511b4e1ac8a3913ad037e06f8fad01b639ba06fc0df01b239f2336c16516c90ff6043840907fa385a331c04b00a2125a15dc2bd07010ae615c82bb01010af615e82bf0101195e3ca86630f25058635e83850b2e1c4c3c7893b0ad21f440b045098d5621021f5c3eb098110e68b48793125222ec85289108307008c5f641818306060436f8509015e10e2135c2ff070109a6349937e830714243c281810dbe507c32b843904d2099c1bb8375265a32dc3b286db17ae09ac0c1828c8caf1e7c284441d883a11d221cc65729de46cc2b1441d8872107224cc3f10931182658881cf179915be21b922c8303060436f881888bb4384596435b81fa524a0c0c1810bc61b7c2f0865513e238d20c0c1810dbe09ae27987c517ae28041ad866c830332dc0c084230dbe443c387807b00ce197436987870eca02a4a7781a10dbe2f5c3e3879d04d60a349c5881b0add09ae88c93f5169e43c422e8608830309ac65b87870eca02a4a7781a10dbe2f5c3e389ed0302286a159c2b3159a268c56c426b883e1b7c2b194ef17f605944c4843703421b7c3e28bd70f8e1e1c36c876529b21ad45a7826b051915be4368bf8821f1ccc08745518802154206bc0d70add0f1e34b83c6838b160c0e24233808608ca0fbc5a303ed080e1018da881db03b45bb414d829a273a260c6cf0981078e11081e28ea31c943a8443f8096253a1d9c43f07650d8e1b188688e9f1d343a740a58be60292455c387115507c610481f0920b1e244824bb19a562ec46c04c0190fa0f7a5ffc18719c92fe65e2817c969f44645a74beb9e4e2fac7c84befa04e0e3c8214beb83123a725f4cb1309022e6a5edc35d16a92f66342867d09352f5e3cc87c6978b1e2c97141818f0a0cb404881a506ea06025a7cb4f102d28c65188f2697232844804903d07263ee250eca1d17212f0e702950126662f0621b83ae977354ac5dc85a30b42304a5dccc1b0b4a319a5dbd145229200ea5d9ce31166638cc9db49e9aa0227a499946e59d3e1b947544bb1830a35925d7cf171f8a06147c34bad9f2e3cbc0c28fe896673a9c7cb81871fd125ce24c8972885f10bc73749ed94e2292c37289ed1e52062c74f4a1b94362cca5d3d3bd0dd52e86349869914e52e6e7558e4703123aca4b9c437272625cc23c4b9197f22fca5bbd497274d2d465a8908296ab0df41bd826d05fd292e5258fea93a741542278e8e81a3274c0684b5189063b4a5a7c6b904be1a3a4e9c0df13a52d2633a905a966b099c9114b339f263ca40c28fde962b3284692436b86d60df2589cf291d3e06247c942ef85de49fa293d11d0a4e126a501d38b242e05ec4118a0296174f5c8944afd855629aa577c72f00b10c1623c8025087a0c1255ccfc51d16061c7c348198b862062545d18106f929c67d68e7d03163c12237c6770d0a11ba50dcfb10dca286a52cc35d06f9295e166830894ab50cc93f8330949f08dc3f44a4da95a35ca51ec7f9061120ae20d882a80ff01fc51e4a4b9d52062c7984a4980f201d42af4a3d80f6157a1d5c41b0756438a51cc39320750a3651c828c93db27b47ef4a39a43e3bbc0c38e54946b30446864a339e060e547844a3183163a7202fc0b3016a017a4bdc19b12f528be33b868704f928ae8c0837a84d70cb41ae8bb084b7096c135868e944b19dc343827a943f017c05c4a1d8c6e18cc5f74a1b9fd63e640c28f30942f3aac0c58e46942b0b3417f4a1194220e3c1ca8fce942340841c88fae94131b6c14f4a079972548465849e5806600dc0188e50836f50f40db89e486270c4c39a86870541276650380df13b1281e4ec80e301b639aa502c033006a00c47254a03812e126a4f8c9f1163218cc58a420f841e083410a8ff693e318dc93a49ef95120cf458249ed9f5a1b947f5434f8cba1954111834e93cf126c24b843f07ed0d6e3c387b106b61cd24f2c5e70e69278e11987eb2a15083e7f9820f2095277e02289de93c3)) (q (ReplayFast.packedGroup 6 0x1b7c38187bb0c5609ac0c9826d19da0dc4702847b24820f6c99f898519da33bc08a437199de05b46068087006e0c9ca29806310de12f458a43138d0e1cc41b783890f7d078e0d287230e62015c5ed8332834b33bc0b685af0cfa178433b85e30bce078c52d86c301f20c4c2c188130e0653a45228079034a0dc40be48138e4619f43df92bf0f690c4e64e8c0d010e00dc391867d0e5e1ca42f185e50e3654049b1938f17b201e403b83f510260c4c3718c0f187231f41f18d171a8a140c3f04a5b80ae0c6c68c831714b53466391867d0f7e0c5c3da4115810e00dc8058b1480af1cc438d872f0e461ebc2f185e5022a14cc02b8d1197b20fe46078adb1a220002112c2251c4533761798cdc8413021c6c685eb1bed081e10382150412367a103cdd9040e36c2685c5e10bce09b417e81e89a07021c1da86850cee4992680c307218a30c266dc207040a36ca0dbc087076a1c8c39787290bc21c6c11082f1036d093604385e119b636341268df681b704dc6b780db19a133763438677193e337267ec087076a19dc2f382211d8533be09b8d7b01c635ba189c315062533b66768d750416362a616cc2d19f92e7e68c8b9f1af931b602480431a0130360438405080e38620b6c16d1b391c1e136877c87771cc42f085e7015e1e7c38340118e5e1c8c64e85331856021c1da867d0d0a17845208495181e38146368a21186630341dd86c301de03e46818d0b1a0233bc0088d048243140c0904b4d969a02bc4304d1982ae05546b84d118bca178c5ec83f91a222b2268acb5d1bd133b66ba8db2937f1a142f385e502ee18f20c5c087076a26fc0c58cec9a27258c057858e9a2303bc0fb8d0a802731f40238012998b514c0438037026e33143f087ed19ff38ac70c93731a0933f66be814b1a61004e0078087076a33f401b900b1c3234f40094047808e011469941e384da078a135c7310bc2179c3be826a893b021c6a08e0f1c3212746924cf9815e02fa67bc3951ba91f8e3f18d7e99e3358c67281891a512ffe035806509c52556085895496c32c440e78b60940b007c033812681e303c423288f890f701ac03488128fc72ffc6b1420f940a083c3ef449d8fc621ec24e4ceb84e6162a674c6a72221339e0c38e76991f3a8c6478f9499c71bbc37a911899c319645c54cdf8f1608fc37c868e99b3518c6bf486b8dde1bd40a643e187fe0f8443584ba8917008c00e802104762512049c0930915335e010812a983705cc5554c139f2a2fe660d8fe485cb1b24541427585ca09d24beca5319ad054e609815317f23ed22f9c97d0be6265266bc659236d333e6678aaa938b27145604cd58eda0cd2669d10b07e9333e0b98b04999b1dc4593484990920dba3bbc75727ca1dda665c5890d6a555a664c35d06f1244e862946f265a04b403e8912998f41742408eca998708e49524ca5840e05241f142b1998e0ac2651c71d0e561c9439785a6992b3b940c28f329837061c7514b3f806e00d47fa41b983722cfa5bec16b2a69122e3548785091517fe096812b00ea17fa245c6f101e2122a489c4f30a6214cc3b4891294b70a6c81b93328b6f4d3c65285b6829b1e2c52d4145829a05124f4c48123e11c4e389838f2a2521e6298805110f1193e23c91cd13d24aaa208c7170e3a14ca206ce8b192a3e1a02fc4790ff6017a0e9cc1b081a425a0e6c0512a1e10441d389a9224e0f541e6864f03a60732509d54728de2ae2507cb11039e283c5098cb08a4314942904b5196a211f42408ed096cf03ac6514145828a2df40a58ede88132d9c661908f081241da663ccc71ca6061c7764cc7831606147304cc591661f7c2a6804700863b025b3c40b16cd304e0aa8c12997332e479c4ca3891a328a5b3c405081a41f2009c01316ce101c83c4cc3880e103c83c4cb399663f0a660c7c50b121efa4e8c40b13a1240e4818d7299733b840c58e58996b04ec4e44cb39e2a062c7444cb188161f82657c12d02564cb48dd4ca58b6616c47e04ca388261382650d0650a2e3d6264ac1891e2d324e64984a10b6a1e7c7e385b11f85324e7ef879f1f81311e6238918991f06247964c8d8ab23f0a551c757067a0b141c28aa323bd26c60348067069626c2644d46f025613ec86845b7a0be16dc7e34c878a2614647ab4c85871e41ca63fcfad1efa061c73e4b3d8d9e4ccc90e809485d3061417448ed91da4c6c9868b3c98f703748054b3b8ebe168459d4c47a2da281e4a087628b5723148de8811117e210c2d544318d9210c2282d2610ce510c60b984310b461412375d3dd0dd6028c213912c9237075c296478f940e32d23b0c2b71872189c52991928d7b1d7c2d084ef0ec114163c78505188d05c60b986bd070a05c448d912f06a531de1ee818e98eb1d8c89d931a98e71b2438444afa0b2415c28a8f5486031cfc180435386a612ba637d2b7120e452a635c447088a01540164a3194623f6a633c73928224c6a630cfdf1f26061c74f4c5f851a1e7c0a045ab858a16ac9284c5986ea236a623c38528ca4622614cc291f8d30fe2c393fa98773a84795818b1fc130de89a879f135d30be1ca8dd693c7010c4f149d393a64182614d035072a40625c3c5150a263cea5bec14d028a3bd24e4c087076a2722326cae514d62b8c542864d15c12de601980311c9d150e5bc85430a7a2e1a5bccb790a82) (q (ReplayFast.packedGroup 6 0x3c07b8d00801f004c05680af148e016400887311a02004c05680af0022003c0b18057245e27242c540ad801e1c8c33e8c8b0f8101660098011001e52bc009800f03d2003c33e879f0f822a2c0098011044a01642f387230cfa03bc0078c2b16221e7c3e087b5050e081c0e78ca70d0a1cbc2f282670b1a160408288b5186200b406981590106144405640599792004e0c580130f3e02bc02c886101b6030202cc0ef01b6003c33e86770e0630ac52180591bed03be008800f0e461cbc2ac94b9082a449429c40db8022003c0d280110026078c02c94890bc6178432a80db0e461edc05785e70efa368c0078087006e19f4342872f18562c440e780ef0776058c10c86e300ae14bc24a85dd02b237247108e2b1b3230b460789d081df291465f40598f3e004a02bc0110d0a1cbc09040138316004c02c80570183004408a86870cee09ec0b640598022003c00985e119ba1f0402c82fd2255016633e80130cee1a1c13c8a8a80af004c00794891a05004e00780110e5e513402c40118316004c9aa80110182003c009879f01de1c8c33e805714b21ed43e040ef810e0ed4391867d0d0a1cbc2f183690806089c61589c9082e2c440e78c450c1214bc24a855318660f7460340138022004c0608b7114990306008800f015e0adc3e340138022003c39182670f3e1f04976837c80231a1c33b801101de030413d801302d9030600880ef0182004c057800f0cfa19dc0e540c18022030439880ef06123734343867704ee19f443087030c6237da060c0ef0022003c33e86770182004c05781cb8412072a060c0ef0e620c345268091018103be3cf800f0e461cbc3e08cad01de296402c40ef849a004407781b7048e076c111879f0cee19f400787c70e0608242c8844b0a12134c2669243196a050c1fe8c6d01b6021c01b85e10bc6373c1008b610fb6066c3f38cd1171233ca111c00f0f3e2bba077c79f0cee19f4008800f0f8e1c0c104868704f21c8c39787c106fa32b41ae8058802309aca448011139203bc007859080235224007872f0bc2178c2f382ff0efa088c057865b0846004217fc26b1b461a1ca7c8a4c84d71e7ca44800f1a0609ac2f085e70e0d09ae3cf94890e6209ac17f824c84d7003c04383b50e5e17842f1871b124a53a4008c41700220162126c00f0f3e1f0433e8a2a81ef02bc07b4209801e2d320f4c79f1685015e04383b50d0e1cc41c0836b13ba015c4e641e3815e17842f185ff0776058ca7480791099072e38187c6834b108ca5c40138e6217842f3801303d1062e00781a082db09346da40ef815e03bc65f4121a6de1602007c5c70b86003a077c7310bc2179c3be830d1489015e391872f0e621ca438d831705162112023c5e10bc6315c077401399fa0c22007c5cb001e02bc04383b50e62178433b85e30bce004c3de879f0caa4d54481936f28de529c03d8ec3060d004e2c28589015e344c9c7879f1499003e2e5800f224a015a007c0570026003c090890302da011ca538c30808f19f42f086770e06529c634804682db1cc42f085e70efa529c183946e82432894517949b1861015e007801326a9011e4e48087076a17842f18bbf041237dc50e8bf0801f003c892800f289a004c02b81210bc2179c99a868722de011a090c013001e513402b86870cee09dc08ad49b197d015e39787230a661cc438d87af0d0e0db42f185e526662f641fc8c0f15da2a7c0b98d58801f004c0078c9d1499003e02b800f16e20adc023c7230cfa322c3df400f802632fc00980570d8603e408a816d0122030416f86770cfa1c0c39187bf0f6a003c8c6817c801f19dc33e87030d8603e40078c0d010e00dc39185e30bca1c6c2c189bf2a024d8c2938079062a0fd402381cb1a2e303c3ed83e30fea04846a240c18d0e327c06041158e5e1c8c299816d0b5e178c2f29523181e32fc2f185e10caa1b7c0078c0d010e2914a7482df00f24d8c225849d097a22643fb8801026635140908d0e81df17842f18c4e81834d3448e4057949a004e02b9125002502b65cf8c0d015a030404385e10086341467d8a5119e903066068087006e1f3c3f087eb19fd02b604380371c5a343402187e08027015c00980ad220230c405689c90d0e19dc2c7946f137e0bf464c40ad93921c8c39787310e36184a02bc01313921a1439785e70bca163c2c089bf00ae042c0168083087e034c0b68c0d0b5e021c01b87230cfa1cc42f085e306fa0dec12380ef0bae329c17f8317063605743da945318fa14443df86df015a35ec67989e91b0502b6a298c0d010e00dc3ed87e7076a331463180ad089e0302077c67d0d0e0c9c14f40578e4619f4077837d00ae0a2c3da82b70f7d03be343867706fa0dec13c82f11a2a015e39787230a66021c1da85e30bca2f641fc8a41181e17942f18bd907f203040c580ef1591004e02b944d00263c4c89281a4802744946858c41022a0694702844b0e5e1c8c2998c2d19da33bc60685af010e00dc33e85e30bca11ec920952316ba011c00987cf201623243fe8d7b1a82386469e835a834b1cbc39185330e621c6c3d785e30bca344208ac72f0e461cc438d87af1a25015e3438731022a329c93b826707020dac02b831705fd0456391872f0e621c6c0d281e3193a1ebc2c7844b0e6232740b68c0d0b5e19f434386770bc62d541b783830626) (ReplayFast.packedGroup 6 0x45439c88ed250245ec498892f0cd2223c452814502aa29b455a801915e1055629f82eb022e0ac20a2c80915c503b61c18b2d16320a543f994e716410296a80858f088215940b78573012e02941be8179020a042c4d78cb31972145454f8a6d15b60e145a98af8814b003c0b781152a021b3c23d814502ba029452c838106c20534435861f0df21a9c20489d90be603b40aa8a7b15862be4113cb1b015614fc74b41558e7a23b449789331172203c0aa896d14da2ad42d48af12142231c17a863f078a1f7a0aac53f090e0cec59b40ed87b62b84076893111d60a742a3862315c50296a8080a514f62b0c57c850115d102960b795010dbe23b449789331172203c10086f90d4e1bd44ec85f302aa089c0528a6d156a2bc430781bd04a9089e29f84871f860e5480a415588122b845358ab312ca02ac85089d31d123a1c0aa863f23e108060078bdc83871a9c0a6415d801e11ec36f898d165a29e45608af7138a264457388ed0e8e24cc37c86a70dea203c4ec8b190812428412a85f1078205540e191f11d290516007816f0dbe08641138a590702053443586f90d4e10244ec8b91142217cca53815d05e2051461d8009040247c439c88ed125e22e43ba821310323e6a113c00f135e529c66f8c28844702ac29f8ea484332cb44e28ae711da3a9474d89330a065532104d55d2a46192c30e8bec830b2cb453c8ad515ce1a8c50d413b953e05c457640bf801e16bc832905f13b6414c7c4813b1be6038401b8185017a02fc9118b3d1e32009467180792032056483683f31eb2084c0239058840f2be42d08b06840329ec58d8ac3015639c473a8ea51d42070c43a41e9854a2c020f2c17306a5078e28281d283b71b0412993d083a71d640d241cf95822cbc5b28af683971c943998295066906de1c28aa0834b1afc5ef419395ee453c56a418b95262b9c4e2930682db1e8c3df40a5950e2ad44b68adb014a2bc209dcf8913b6061c74641379582129456a412194da169453441158eae1d7c57b410f8e863a42081c00f2a0d03de0078b8a81df003c2b98bc481db2b849098ae881b712fc32740d393f2307a063c5af0c21004e3928012818312840e940af8e4a043a056c5871245022e38e83aa810f27cc3a240598da21d4a02bc5890dc101260a5897e808f10043e5401389f622aa008c40107c9003e00781a10025003e0078087076a1a1433b85e30bca016471a80ad002211bc8cd84cf19a6011a008c0870026003c0088ce50092015c0078013174a021c1da85e11bda310417e948718962fca024c00f1c4e004c0438d290a06012402bc44f0ba63872008c01301da015c0084059801e021c1da80ad011611bc02c40ad8ba2004a02cc5e30bc2195436f85af001e021c713840700ae33940458e1d089e037425e8899001e178c2f0865500ae021c7138407002600dc02c93a7174a040c6a38ed91bda310417e8dd5041a365202cc00f1c4e021c6948cf10a06054402c408b8ba6004a02cc5e30bc219543de85af17a22f3c5e98bd50e761a6c3c8893111d601641ed85470f76064a02cc00f1c4e004c0438e1307420c7c288889b0831015e00795011a0e010c713801301da34a40a88087264e091c20386df006e37b459a826d1b8a022c6ca820b0c69004e007805700264b2c65d8e350bc617845b0800f28d5015e00780130bc6178402b8b611afe389c2d98e3080af02b40078087076a015ca44846e80af5224009800f2902182460685e30bc2021c2f28d7f1c4e387409b8155089e339402c80572a46105c8c98511044e53a46d58cdb141d01666d18cf880af003c04380131622073c6bf8e2702aa384c2278ce50e461cbc02b8c330a9a14d44588c9d10fa1fac6b1854f079211ec7028d0680af004c58881cf001e312404385e118860ee46bf8e2702aa384c7a6844f19ca1cec20c8c9d234e479c61e401380261ef402c85cd0e461cbc02b801080b3016400940ad801e38d202cc00f010e0ed423785e30bc21ef432a8e1d1c6238d4056844f19ca54046838bd90902147c2f085e31846309c3198c248027004c2e68058815b178c2f08a1d17e2386c5fb4059801e021c1da846f0026178c2f28d7f026e0164056841507ea2f64a8087e329963362056c00f1c621a1471a80871c3a10142d7867d0cee384c24a83a108fa02b436f870309760f8444a860d0fd636ac14480c71a0d02b60078e1d08fa38d404383b508de14ec2d785e10bc61e3c0568a1d18ae0f046138b0f184502b604383a10bc22c9c1f0862f1849016600785e10bc60da42118dc529d233da024c5e10bc6523a009c0130f76064c36f800f010e00dc1da86850e5e35fc7138137080e055402c9489098a1c042bc8e311c6a04ec2fb8dc517723074709945d0726084c98d80491bda1f7449481b7107a429462591770c85016600785d480af011c7df81e4808f003c71885e30bc2195471a8e270e461cbc2978e130a26228a009c00f0bc6178432a8e35008e4be43df40118bc6178432a800f010e389c71a8d290a06011a007c0110026003c032800d23c9004e007801110f60144027804d0e461cbc2f085e313e627d46078a2d1442288c513862f28f632aa008c5c70cfa003c025868500a2127c397872313e621ec02685e10bc6170c6078a2d1446289c4ff862f1469003e02c801300221cc405680af148e))))) (q (q (q (ReplayFast.packedGroup 6 0x100e3c284028237565c1c2875722da046c4a09436839f24eca239177039e2b548c28b20880714c424b912504aa317a1fed0a7288d0fce1f9801887f3047c77943f38f3e42f2140c63705010fae483845284a301dc10f825087cb15d4894809e85630ac41f2870e87d312bc6438ca087cb14542898c95170d03b6aae80ec830b13cc26284d50eda500c29983f5027a06121f0c1f715950a6614c836a879303ac92140198b8e00621e2c5a315ad0f060b98aac801f003c6754093801e024a078c00f01e10536007814c877f003c29043bb801e4ac21dcc00f142d0ece00792d883ab003c0ea425b801e096a1d5c00f0c510e8600789ce873b003c5fd4389801e2e0a1b8c00f27e90dbe0078b2486d7003c3ea4369801e263a1b1c00f0e810d4e007846a865b003c3a34327801e1aea12cc00f04b10b8600782e0864b003c3bc431f801e0efa18dc00f0ea109ce00782728153003c0544317801e23e2142c00f05090c5600789488163003c0584313801e167a188c00f12890bfe00785a685eb003c64042f1801e206a176c00f2769077e00781de85d7003c87e42e5801e2dca171c00f11a90b2e0079146857b003c34542bb801e181a15cc00f0c3d0a460079118850f003c196427b801e0bb213bc00f062109c6007852a84d7003c1924255801e4eda129c00f26450936007939080a7003c0294245801e4cba113c00f08b5088e00783628433003c4964217801e1a3a104c00f0e69072e62d8ad6838710e4564418582be221a064c5a3188d0066ab0801880b305cc54d40198032160c0648b07019208c402c80190f7e070c0c2818a838702f40c5cb2d0243048456b916d0b46281a0c2c1851276459c4298aad02e60e141a94185a5b62ab41388b2282432ba448c8ad6819308c400c8583019204840c28b050eae2b2c6398aa0830b006402c8cc1001e160c35d876d070e4c5c21e82db27c6057609f88788243006411880c91982048421c813b82e22a6a090c1210e724ca400787571a862b1c98d84e9125222ec35d8427106e15b2090c43915a9032602c80190f7e13041f383eb0d9e487435584370eda0fbc06480cb027a04fc15c802d0a1210ac29640bf81120b3c42440bd801e10dc3558746812f13f437f40598032160c3df823100b22c1c36f844b165a2ba408a8999132a2be410384e90a7e1cf462d82cb211a3f9c48b877280b3003c3558059160a2b74576931b125e24a445288b9214a0f2c175803f090e453c1da811715120cec56588df059a295c21b874716a901660078115262a2d8c09d8adb2516268c5644019aac2016400c950f0b1e0ed43d68ae9012e02fc57c4097965a0f2c45088a9214a24848a7822f15ae110402084950daa117202cc0970032543c2c783b50f7e08c40208059125e24a445290a5017e02f408a815d0d92453c3848a9e812f0064a87858f076a025c11887bf008202f402c8931125e223c452815d18ea169455a86a108522e1422a80ab0241057656383cb1591025e007809682ab1b448644145848a0502076c025005611143f440bf8eda500a04bcbe11715006600c87bb11b9016698d92fb261a2f4a00cc00f003223742c7823100b22cb457480bf155a09cc3858a9480b3003c2c78019046213cc46e80590eae4c6c49789291172429486e8097028a1da429980ed04e605541c287090f4a0b920aaca7f132e4e12076c00f224a1da4279861f02be04f41a580ec828b1d5c05f8145154e31cc5684145801e4c6c49788b9126223ac8fa87390eae13cc3628709153a2a6436882730eda2f946578a7f06f614cc1ce8aa5067a047c784862b0d4e2db438140bf801e09cc5c28b38812f13cc40f90c30766025c975800f21861b3c220878904861a3c3538ce080b3003c2798ac115ce1a84986893111d602fc139876d195e2a4ca018533023e0f6c09e805916420fa40af834b01da0dec15c8a331de503b600783e904e62e2c16a865912fa1a9c325860505760af410b955080b32b543648ae70e861d748bd866f0e120e0c0f68059155502fe0078ac1261a24cc40790c310b205bc59086c50eba1c245558b8504e6062a052c2a51535006646e858f014a00641188115017e2b2457c86c90e122e1454f40bf822a1dfc05e80bf15ae2b0c574914f0b4a139c29f893d1c5241ec17183c1152a4ae458d40bf8d5a4c6c49490a5229e2b1c55882910da20adc5b440bd965a2b9c93181928033003c05288dd0b1e1e241188115003203b40aa814512c602f42238ce30b021c745b780bf0b4a2b1c56b8ab10ca22b3a05fd31706fa26ac05f4155959229b455a8af90d921a8439c880d25022a7c1c18946828b05142d28ac715ae055493d88ec81db045457b8ad50b4a061200cc00f0b1e05bc2ba938f01da05745648a6d156a2be456d86c9261a10a44068931153e223c5ee80190d4e2bc20aec00f028a04842d28ac715ae2ac429f865101563a2456786d103860df20a2c14518ea29ec561822315d105165348ac704462ac2076caf715aa169410c40a5801e23742c7878908821b3c40f8041014a1ab446a848b050a21a40bc82091871029600788dd0462163c40f950100821e242d780a520ce1c9427d80ed06fa0504892812b201a072c88b40ed801e419c39286cf08821e244a388850d1e1a4435386f501da051453d8ac315f2089c57441458706) (ReplayFast.packedGroup 6 0x2ffc35a801b08d2007c00e843f13160604638819f0f41015629a801b80ce01940ce8145009e006c00f801d00aa09fc0bc8467136109fe0a2804f017201940358523187e137202ac145009e019c00f801d02f60154160812880ab019c034806500d601544d0896f12ee168400e801f02f62eb40a2c14512de013c028801f003a01342e4827f0b8216140bd8a050561067e0bd8318828b02e45ff806500d6138421b804f0d6a0cb44b780b91316019c034806500d601544d08653232224ec8b3804f09c2067c00f801d02f2254c18c845d0a4625da02ac04f0f7202e4032806b098e1382027c145003602e40328051009601ac1578055009e437c9ce84dc855f266c0ed806700d2019403582af13421b040a289771796257c25f895712b614d44b7404f80ce01a4032806b055e26844b7875f03b6266c34a801b09420144027804b00aa0a6c86f82a7011e153a157c99b03b6128438689870d7e1a544c98633280e535a0edc0b91315006e05c81db00ca01ac270801b0942019c028804b009a01a44c592170ca622044d08a5d12ce14c44dd896e83b7006c00f801d02f20d742e682ae8037019c032819d0036171c1ab81458172019403584e106ca2ffa00dca05003a0a340a280b7262e0d5c1be825f009e012c50483830172019c032806900d6262c4cd89a10036076a1b2c0b900a2012c55d87c286af0d5c1b24319803a09fc18c435780ce007c160812706ad0b0605c898b00ca00740349381102e0b044a682ab18fd0d960338065003e01a4035812906ae006c5d643578f3e0512157c051009a14c41f4896e828b05045d7846528b503fe028804d1fba3d047f3835723d102e628080ff0172019c032806900d626844c389930d8a148400d8b5b129903fe3dd8a5d087e1c3436f8051009625bc32989871326150407f895f1102142c1d489768173266c0a280b906ca0f942c4895312ee259c4ab817309d250bc46088c5106620448de8521055e25321f2c3650172007c0a2801d02f20194033819d12a625dc4bd817317e90d9605c801f028a00740bc806500ce06743de895312ee25ec0b98f728173007c0a2801d02f20194033819d01721ef4891806700d6194c2b0852b0b690b8e0338051009a01ac17140b9803a01942c380b9003e05140bc8067033a0c665028c5e85c7158c298427b8d9a085a0a2c6a906ca26f4167814528b6320c2b6414589b60d941b9806500ce067404486a9137a1e1400f827b121a051428782390ede0b8ca9886f307ca096213dc37300ca019c0ce801f003a05ec0938140828b0b3c4de837301121e1400f890d140a143c0a2865f0ae60c6413d44db86ca0dcc0328067033a1ef40448051009601ac88f92cf11e6485c48686530ac6136c2db436586ca26c22afc40b23e10d96033801f025201940ce86a9009e0134034806b06960b5466a83350e2e15d490b835d06ca1e842af85850de216dc329457580ca019c0ce8c5f0adb019c032806900d6213c661855386ea0db21b2c6a90f0a019400e921706ca0d741758217017215d4509454f8d822e9a29bc69321ed14d62e6843e8a5701940358c3f0a46136a293d0db0f4d148611a82b70da248aa28fd4c926be12e2285c98b13d6255a282c7a911fa00ba253c06700ca01a403589d50b3216542858505094e28b455e8a3e8a0b28a455e8a3a894f129c31985048a171c345138abd146d1416028804b210a120c76a450180a2013c3658e0a89fb1b2440644ef96a22ca2269cf49205a145481443a98a82164c47788bf117622bc46783a926a1133604487f90411131e02580510cc62aec5ff445d8b261172249c69725ba4fac249432186420a7a1e1c237078512f63608699055608b43d4882d11fa1baa227c44f18f508c636f82310f8912ee1a6858908620e649ce82fb27410e661c28b0516061d5c8a2893d1276250c42188530fae105c537938113de2a241cc82c50e7e0ba4928443182e610c456a8ad30eae1b048cc8981045a2a0c9c08a68895f14940544363a24a0d8c29944a58422085437442918336194a050c2910141127e0a6838886231e14354831084470dcc9d486b7254e54c490b8222893b0e0c94c4417870a105a138c2710a6d122ea38813488df102c9d2446b8a2a04d2083c5150b62041a053c215014d0eb601283ad143d1186354820088bb05cca3c445b8c6618b45de4459883e4dc222ac3ff089e510c1ef44538eda0cc221fc04d244d10ae93788fa88531a6415583e19066232c1f044238d2e124a20cc2ab14cd105e41682ab22ca23c2201c62b0c6604621f9c7390eae3a42154c0c90ba900663cf82a900321f020e7c1cf16550fc619d877687cf1d7c90385a109de2dd21f0c5df069f06f43a74307847627b20fbc46108b2085a0f0c5c30191073e57a85a1160506c626383e1098e07dc2d08ac882370b9424491ca819300643dc80190f7a00641f982310b0a05f42c485af0f2e1e6c2e3879f01922adc5508b0315ba2c141e383850e7a1c2c0d88a6f15122bfc96881e1059a18ac183833b0b8903260648abf15522c9c08d8ae4819303241c28173086212ac7c18f6f1f0a03840cb834f09d2142c0e7434f95ce2acc4b2896119621d5c34b82ad0c822eda064c6c115322a745558b3b01921cf454f8a9b08060f6ca8792a107ce0fc455289f1154e0d3caa9956303c5)) (q (ReplayFast.packedGroup 6 0x2ed420381570a9a22dc40e80d1041a1b0434985e90bb21e04182833d085a23d40d583e9039103461b982cf0dd902de22585970d261764360877f0eae219c39d86370f9a11fc49f893b18aa15042a58549076a47d447588cb22ce12942f786e721ae00ec25084b129b6069405b8427086611cc4e5933313fa283424c8a18816f23342b4824909e226b44e540b58b2e194a045d0c3218e1e5c3cd836e81031ce4a05929680ff05dc0404009996e162422582b5001231c403f81b120d101fe65b800900fe173426890110e3a1c5c2c4847118e20e642638533195e04fc5d781c127164d8468f407f889608c465b85890732002463890110e3e1cdc154853b098e4cb403f86b708e2155420e80b50aae007c26386c1056a0f4c5d7817d0382282c472810b07060fc466a407fa65a0ad485e808a80bf07d40e8400988960ad465b8399001201fc1ba8589098e1e140be805f011606c4599825f044e4cb4154405f8eda32bc14686a5016a09b412f822706a60aa402f85550aae0b5c0dd81f5003d002603f8375073232dc2c484c708960ad4004876d02fa32bc14686a5016a02cc7f684bb09ea0a3405b86a50eda1e143cc820901a20c8c09e826b0535034627a802b10f214e42ab85cd039a0eb2004c07f06ea0e6465b8589098e112c15a800905524cb4045c17d03622eb2004c07f073232dc2c484c708960ad404581b1175a2ccc86280b304da02dc2318f9700122ecc2e680d10332065c8168edb212a3da459f907f055a0f5c20387ce81a3002495e8fa11faa3af47a08c111f5e082c20380d507ae052c3e740c58f320bfa045c07f06ea05f203fd09b087632dc2c4857909f64f5c35b86df0f321ccc183844b056a12ec265808b005a020c1cc807f187e0f2423b8725098e32240e294eb04f206cc0ee80ff0286034461b8a310fca29c45258483042603143f68959270d022e0eb8367231e07d4a76407f887616242bc84fb27ae0c1c1d28c3f0d6e02b41a082a92a7e09b420d807f005a022c8c7865c873332dc2c486b7073210ec26d8c3f0af20dd42e9953f14bd0e6665b83990ba2174c2638ba50b1211c4808844b04620ad41e9841103622eec49d91670a0a142c65483048a170c1448c8a828a0b2b742828b8d170214fc3e644118e3a1c5c208852f027a4bdc0ce80b508f1141608f8f1887a72a4c1828b050c8e32a21ccc375196e131c0be81950b12112c11886c1056a14141cc850b0e7e0cf455183d31535142e36f843114fd0e6636f8399154114165828c1b0c8e3e5a280c385155512ee059826d0a5a00b21b8d1850a350ad65e082b480af11c402b42b58dbe0d94a1384bb0d6e1e1428082550dba0dc415a949d0a09140625d94690d6e08d436e81df02fa140462f45058dba260a280c16721f65464073949d0c4d12ee25d85af196d136e5fe88da897712ec32944cd846a077a25dc4bb1502131e18c938089770b7c25d837504720b74559811f1e120cf456044bb958a2b0454c870b1565113611b9544888708ec221821680ab01541d743eb885a12b41f5844c894f019c23444918a361db443c44698eda0e72232c07908391176182843faac22baa214c6830f66447a182c6df0f460c143e243e9950a17b457043059566162418283e9085229ac9c08a848853162435a84bd15390fa65738ab328ce1b7c3c2833d0e7e511c2e289430c661f5c97382ab14d62a7457182ed09750f4e2d1840316ed0c162c486df0d6a26f418283d315ce2a1419e83fd07060a94505864c87cb0e0c92943d3860a0aac1e99427168d0f4e2c486b5137a0f363ab82ab054e29ac5708a8522ae0cf42e743058b1213b457e85890d6a26f4182891f15ce2a14152833d0e7e19cc57143058b121ad44de84710d8213b453586990e9a20cc4658429005e45043a7822b0c5612840de943324be093c0518ccb27260c141c394d28763137c23043a984e62b721cbc6c10a090d969c083190f89088e044822286af0f4c18cc5c70b96170c15440db92f2036a126c04f0499006e00d84cc8623006c18842a980360aa200cc01b00310c1e00d830681db006c076418580360612064c01b0191078600d81e0817f006c05f405f8036017a18ac01b1479090e00d824285c7006c4a542d180361c42163c01b06290b0600d89468563006c16342af80360f3213fc01b1271076e00d8890835f006c49341a78036243a0cfc01b1209051600d88d68027006c00940ff8036227205cc01b05a1023e00d87f88103006c31e406b8036225a034c01b10fd019e00d886c80cb006c1d84061803620fa02ac01b1045014600d880a809f006c3fd404d80361fa2025c01b222900b600d802c803f006c040401d8e721a543c8892f117224c446588eb0bb61afc31986ff161e1d644238673003a12943738157084e433c4668821035e07ba00ec6bf0c660694a0686e6803701ac025805100ce02e400d801d092e007c02687b90ac20e5c329819b01fe129c4af404d809a00744b7404d8096014400d849712be012c028801b092e0074033806500d201ac4d0808f003601440258993009a018429f8966809b0074286401f8096014400d8497003a019c032806900d6076cab0896f12be266c4d0914f12761f44248401d80a20134298801d12be0b8c00d80510096170c277401d8cc6006e033806500aa069c02780b900aa) (q (ReplayFast.packedGroup 6 0x3347c8853108f6131425f84010aa22a1c55a80110b5a2bd48ca86330eb20cfc39f86c50d2e0ab49bf400580f607d455c8c4103ea537c01b8bf902ae001403d81e7108244940a180fd1666020c28a813318c2200c06f8653181616cc0188049030e034c07084210516029a070c0eb224a138c270847b091e2d3c14981f68093104c02440dfa24a14c4209848d10820b82069c157181616cc38086fb0062029e7f580df014d020e0a18107166500de002807b02ca00dc20f856280932d9c069839a806f01ec0fa8841015205940028037030e14940e8403783ea01ec18d81e7108202a438b810302860014a6f80370a322cca01bcc61157219b40b4840508f200dc0a480fd008a0124737842f01ba2ad4652818103122ccc1058dfa8093101401b814901fa011455c80e106b6329440181890416117a002c1f529be21040f3807b044619e433d9125028603f40a48117051631fc06f8211000a318411885d5063602a42bf80350a221494599818708fa04cc1ff9379100500d60d88b32800b07d40f3828b18fe084406f807b224a050c0a480fd01d6033414a8025031200d45fc8005030e305c29485110c164cc2002c0491ff20014412403583ea01ec42091250286079c07580cd0106008414580df18fe052407e80451572059409482fd026200d40b3411783ea01ec4208223224a19e433a8117049217542578494822f01ec0fa884129be088c89281430292094423d80450d2216bc55c811718c217540c8879d0f7e1b7c37c86a70dea31fc06f85f304220e547e891f08323059433d8675083642dc310411780f607d489282510a4611ec0a180fd0b5e079c1c181170942123426284bf030e2ccc28c8ab515f62bb40998af50ace200c403888310e60f7c228888d1112229485294470aa2064456d425188f607d40a180fd0b5e21040f3807b0f4608c4599848d030e14649a28132830f3f6c0c38e9c8493123449b4035841a00d43ff88030fce46541fd83ab09ba112c12b83951cdd088e0fa884103ce01ec14c8223046317543d880a88447079c0fa884104460a6403d8b330baa0c6c054857b0eda06c2111c1f529be07d442081e70446089c2ea422383ea21040f3807b01520ca4195818903ea01ec0a1814901fa2ae40988805104e088a113c48f06d5088e0b2812d05fa12e40b3421b82ca549a0f8c9b71605079e0f881e700f6088c10d8e22844b0bcc5be422383ce0a240fa86d28417083410881670a0e31fa101c40b10061ff48ca846f01c239ba0f8c07b05462ae20f3c07b054601ec1058ab905e6537c17e8167041a062416f9125028603f40f38665096e0e444028359104e207410194c903e2182c2f485d71fd5082e03d90c50416058c197420b80f64314094820b269a0cba105c07b004207d455c90c5019a1b741978225262e408c14e41f5854601ea0f7ca6502e629ba0f3c07b1d26061c1518fcc8313339c7d141699fa6061c74c41679f3e061c73941439cb6061c79f412f87822c1a092c125107101ee14681d700f6039c0978e551dd200c407e840d18ba323c4a890fb034201dc78585d313662c4c28a80dd08160f8c10682111dfe07bca89412f80f6062414681d71cb604bc0738c5d191e05440d090870b5e174c4d98b13037e140c90a81e72a1d04be03d81891d3a0a340738c5d191e3fe44018807110621cc64781891d3a145c097840102a20a340d090870b5e174c2a689b30a622c4c281847d08da4854564839f061e0f4203dc28d01ce067414681a1051a398c0b481671e1610340fa807b028505a61468169191e056c79a85151f2d01ee03d8211041a3df40f78f7683eb03740fa414382860a340ad8f351dde398c07d8169191e00c41f1840b03eb174c7c941ef84c20bbca7087bd1bc901de03b8dc283cf15bc18141dd9506047c56341d782b64eba0e8c4150ab5073607e804501c221da0e4c76b05b208220e2c7570e7e0cf41628aa305d226020dfc40b0a2a122a046c4fb0059005634f873b070a08b4362862f22ee37c43d4933f12760e8c46c885324ce17bc478835107be06fc04682c90029070639f8385067a17120ddc3770d6e088c21482cb056106ce18c8f1680e34c5c0b7807083570bb459c419989d2098a05bc1ef104e097200cc03b15ca066405b87bd15be06840cd8fe900323f1a0ccc19915ba165c3de8ade83332bac05bc03b0f6e2b9201dc03b06ea17f465b8319033217a401d8009016e1adc1ba88a7034b08e49a393a904a2079a0ccc03b196e02dc1ba831908e2236c5bd8c5318a21c7c19e83e5079a0ff205bc03b0446131c65b403b816e00ec3dc845d0896217a0cbcfe9027b1e7c7e340b7816e00ee01d813d0dbe1abc0bbc74d02970b5498b8387054a4e2c141807b22e2531c1979273066104f662883e914e502de01d8add0dbe02dc5398c53060a10b49698c3518a21d5c1558699027a2b7c18c84670706511c5db893f0c56315c4659301117a302209ec597095a153a05bc3570f8900ee01d8aeb016e1ee456f40b78b5e1b7c3e28add14d61a4c155838b11c6117422580b707d650d42f689a4816f17a441d8c5680772b7405b803a81ff0a9457140d1886e0cb205bc6c115ce219c31b893f11964f6455986b5016d00ee360869315ba2b9c3ab873b0c6e2bf4987937f0076240447f88fd113e22e485285ef2082) (ReplayFast.packedGroup 6 0xd45968ac115ce05c46328aaa806b021418c8a93010a159457384e9023e026c01a817d199e2aac2808eef058a0a5c9968ba51696191a01ac09b010a1e8c01a87bd00122c9a01ac09b15ce13a40428a930f46159453c80350146332c56a80cd0d9246fc46088bf119622943a583b525c211e43c18b26806b2a4c573811f006a3c5c2ff8e8a806b1e8c067946f174a17fc0628ccb0069033e53c8a9315ce047c72a87bd164e0aac7828b71262d031665187990489026e5498ae7023e1e14042856515821ef45938b3b15ee1db404d80b514f227141559579018a55ea05ac6b7114e0dd427681a4813715946678aab0b565432042c7a3010702d40d082911fd204f43e0407ba792499a03bc2d502f901aea0280d880871db4381828501d21c6439586030c02087c4d48557061500c69ce8030806724bc49e9290806311043c485830d62508c8e3919b061e12fc23a93d70122044c1e78253047a0aba003c1a10b9617440ce80e7210e01dc03581232a32065400390950ef64124753902d1db6055c205821104661ff401890c502523da407c8664806306842e5902d01ce03d403b9087136641a409a8c84800f06842e585d12ac2067407a80e7210e01dc03581232a32001c03d910300623c7c838903b1d9a41bc749901f029e102c240821113c500c6a8c8123210e06842d7807700d6067406780e701ea55842e885cb000e01ec88180330a22011408592730106051c0418bef028600c41c78e7c8063120402188c30062542c3f687f10fd6270c42e85a90aca05f49b0817b21820d7c198838f205240bc237861b138e0bc41378a5481073c348218ec91d024114803848108160544819950b13c61fb44e38213040a22cc52a826f20963ff42a681b91b6e54ea022c76d267a0cca019d30b0066011478690431d923a048228f510902542c07d851521aa06b2022c143071e2fbc2698f4920523c14543811f037d00ce0228f1f1eba41c481d906f1832407c01980fb0a2a102c108924a80f700440418085092e01ec8628129021200a41fb82f9039102160d8857d0d1a1a04150408380f64314092407b8e263c2a003c1a10b961744ab0819d01ea039c067908700ee01ac2d781232a32021403d812d1e16323c04d95131626050c02182110816020c06b876d000e04cc225900b006600c472a40078a22323c205809b008614bc5f584f502920f44225900b000e51120a4c09b0086279490a8c01219d035e0d893d727f60f4406b40838342172c58995130ba2323c2d79087092e2eacaaa813301ae0e9c04140d78136010c4f290cf0fd6035a099cc8f0816026c02185112a1e279490a8cb1089e04ca03dc12d00f502160d085cb0ba203d40738077210e440c09a8cc7010904d65858449257e0d7466487990f7a1e74056818307a208d413c943d0cba02ee36b91aa810b40cc58580cf0b5e050c04286df16f2405c82e8ecb20c60844021855e810b050c06787bf08e202ec60181eb02920f5409a80850086102410794a082bb11ec1fa84ee829339f47518ea90dca33320a3c38f1d89050e0ab814f1e5904d676b8eab1d9e3afc13a8edc8267140c72a41318cea2f32041c08307a1048e03b834a822f0ef40e74107890a3f0a081c78704f503f61038b3081d72ad42d08ab6808b01144f040e58042009c3b6815c81c31b74aad8335052a279a06fca7d14de168453640dd8f1a1f0a06cc6d90eca1e1c04540d3960a1d8c56540cd965e191c58240b796320cf454640a986e20aca053c0dd08a902864618388813700145cd408f8e76242a03fc05100fd021e17880a080bf08dc02f4083886e25ca03dc00517d1016e033808680b31b443b0403791860c7a008c0051aca00444208def176236043c5878500b6473c01b40118342174c6848e330f121a2433f878b0936387c240805915950016001950126661ae4002801104be099c12a8fed1c0a0a7403d87890f0e38cc28d919b061e07fc889407b8006095400293330022099c12f8fed053a1c84a8080e50ade1ae403d83ef18ba2ec4112872c80f7000c12a80051bfa4ccc00882671b8e075c1c98d8080c714b42534049811e006c0ea80668023000c6f78254800b000c0088004808f051c0e6403785e630bc6e3401187064ccc123825517861e2c3c38789052a26d40978dad1bde3c6c1bd8d9705be07cc3f9851e800b000c6b28254800701ec1518003000a01ec55c801105e63e047b9839505123df2001c00500f62ae400882f31f020bf47bb82df1cc63dcc6b291251e6a051c0228f7900063e54054803708f6011c7c9848d1f2e3e4428c813526f62012023c04707fe10147c88f8f0a4a086a023c20d01b200c4031851d10de066c05584b4806f06a479a820d1ee6051c02280371f2602dc1ff84051f223e3c2929278806f359420f85cd05c1000e79a8f79041a398c7b980d9028e01140188003008e3e4c07584b91042212c3e7834507f6151406680250136026401b40478352083420580b68007398c7b980d91e6a051c022803108f6000c7c8848d1f263e5c101846a802301ec66b8010806f01146b282e10b5e011c7c8842507ea144413286190fc2085c20385f51f1d004603d812b00f603e40028e631ee60364892803100224cb403d40119f2e3cd47b98147008a3e542d98515035a194c40188070baa21cc42e80eb0246)))) (q (q (ReplayFast.packedGroup 6 0x2a22053c38514fd01d60219561001200643ce87990632511c49f893d1276229445c916710a629fc54081e5151201d454190c7150a242454340759196108c3158633270a2a3a021c01906f100ee539863714c6070453240198f3a1e6401787570f7a0c642d78c5914ee1b04531833d0e7e0a9453a867303c6247c48b91f511964294062814b14de29cc5da80191a864d6c29b80430832029c140803a805f01d401787bd155203cc01780750f7a28e4055875706322b9456986c9228624f449d88af10a623c40f8827313f62bd42758c77163d03ce01780750f7a28e418c80f915ca03ec07988f081f721548de88b9128645dc58f9385230a18ac1178af481f301d401787bd155103d617d83bb011a1f4a079c16f0a4607c2055c075005e026e3de809b152101d601787bd00ea0a9458f4075805e091c3de8deb217a1e643ce80ab0c56386c58b90bd0f3a1e646f587bd227e50cc98b823f070e42f40a580f702ea01d41148ec680eb01d49a68b948157091c3ab80ab162e1d2454840ab8d8a0d340a58a91077a0cf45eb402f848e1ef418c802f015611c41b9874d0d5e052c062c01309be15e205bc2a5151d02ae18c802f08e21a6415586c10eae02aca238bb7127e18ac31980f5045a0462055c69905561b043ab8385015602dc553938514fe18ac18040b78eae18cc423890111724b7453f40ab870a0e0c18c802f0e9a17a434c82ab0f0a02dc5538633108e240447f88fd11d220bc85280aa816f0b3440a81a303fe09c405740ab85be1d5c0e9883107b6147c12780ab15320c3c54d89151a862a7c1398aa0805f0aac3608757016e0b3407980c50e7618dc9d98043005e0e5c1c1833b120218e447488b9289206f45538a1510ae07b458640c581e61a64155875726d2511c5db893b1286214c3eb8417018903ce6f580b785561b043ab80f905aa02dc2f6873b0c6e4ecc021802f07060cec152890111fa2a3c47490a501e646b42a388570a2607b42298a86816f1a6415586c10eae2a3405b82a50e7e27c49bf40f9855603e405b8aa5070a0ff207cc5ed0c6e0e5c53f40f58d320f82074cbbb127e24f446588b9005e20a2067cb07078a2cc2013c02700420a1c02640bb85ee3f0a056d561196e00de0748b2d006e2b0435a83192ac22cbc0048a79097a2aac85e80e9165a00dc56086b52ac20024597831914f212f455589bd00322c1431d83b5273a045457b8a9305561a6436080bb15aa064c2d2893f0a9e47d441988cb094242ec0568b19014648f43a740bb8d6a26f466580a30bfe033a01bc0e9165a0c64ab08b2f089600dc53c89c5055631bc1e3957915aa2aac3ce8373006a2c14220832c806f03a45969561165e02ec18c86c1098e03e454980350a022c148a18755022a32bc8d284f32246111c5738037023e1e640d940bb889603a459683192ac22cbc360893f1276232c42980f5098e1adc07c8a93006a2aac2808851160a4944115867102de077c0028ad5026e108c45e88ad13e20a9c05d40f5919620cc34b844b01d22cb418c9561165e1b0453c89c501ea0aac58c824f069e55e207cc4c706ea08e454982dd15ce047c0d940f5919620cc07a844b2ac22cbc3608a79138a0aac8aa824f2a9217ac12540f581d22cb4ab08b2f1112429436080f515ee04540c9895b228a2c14280801323f503d60748b2d2ac22cbc44490a521ba22ec18c80f515aa24445828273234a448c54984df02de2aac280925081eb1db49449185160a2c8401a91770706069c28040e98dbe2382073c73305ae04440d740b18eda02c206cc6d10e0630e4674813081af16d43cf85b681ab02a458040cd8b362bda062c62b08b60462061c6dd010d019657f81731549015e0cd929312564c6a022c1a12849003637786f5042d002e00686f70df61c040328045018a197c0ac80cd1852015c06b800b206216cc32985c72065002e0a989df1f4a3ed479b8eb71f76103c28a80d512d2492c3ef800b0185035e02280650e021bec00680c50cbe0564614900300af015c7a3901520361dc49cb4057872a3f0c02b8107272d03362448200818b031426b84d5003d0316022800d00ca021617b82911f85003616785d301ea1fbc006830880cb0b3c044878b028a11a407b93a906da01941d540579e7221c47a34045859e0114184816b061a0884171404582ca116200fc3470692007a021c63704d1006602187bd0086006466580a30b1200d43d18045010a026c004837900ad026e554870b15c9021602180190d6a0342022c6b50f462a440048a63105a034453f4019806a010c2c487bd089600645418a910b461d8c49d91670a15006601a8565086201142d187631276459c48c8a9d0aca0062022c6b50f462b4c54d800914d217b40bb8ace808700d40218121008600d43ab87a302e24c6c21c8739125e2a0c54d88b9067a4b74315804515a61b4492c82b71671011633982a515a1010e3d18437008601140b886bd153e0c9c3df40458f462be42558aad017a1efa021c437097e00d43ab92db008a2a54591833d0e7e1b140b686cf0982487435583db14c218ac31780431635011696d8437097e00d40b8931b126223ac0228a7f151e1b74068832708561ac45cc4045926a1f5c49788b9097e1d5c855853b05520654003954f1cf2056c1c18044806b00d4596817108722aac56a878b0356) (ReplayFast.packedGroup 6 0x12e1bb80490d6e11343c284a680931e14234802b86ee4e0400f80030f0a1c9427b84f5004600b4059858a804700ac0118048808b15c4168401faac2000c329801f052201140258ad9165e01b454b8089121a2b142518aeb023a16fc469888f129e17ec58e95590d8e03b2025c003008a0a440d080030ca6007c026804b1f8d01364d382f72849012e432859d009609cc5414045800601ac022829100060684026801f173a0d74030879f22450186001806080d701141b98072808b007c0358ad900060a443298b2f00da2a5c1398afb0b321504022406b80060a440d0865300d6000c03c83790ca6013400f8ad504e61d5c4d38ac90f5615042dd894080f3007c1bb80791506020c56a40798006194c14881a100d716748c54061934e462a028c0ad164d0136026806b04fe0e0ca1680610d5201441004073952e020c597406b809a01843db808b014e09cc001855903420212030c07b003e013463883831f4e000c0d0865309b2156406b404d8706007c3c2804d0e3a1c9401b800303420e0c026806101be13cc00186530ab213ec3c2857302f216d404e879d0756127c36d87c480c313cc00186530ab202bc27c87250e3a007c3c2837305820dd41b080ef00fe0684a1985770b6a07f43ce8ba907560534a7d84d90c8a2d2403c83d4809b0e0c00f80030f0a5584026808b014e0e7413981a10522377c34686810876111ca69831d0006194c2ac82f719263eac38084d8809b1e7c06240378d1a1a0422384451126076c63584fb0411007e030879f000601840268441003e00dc082879b0f8a1b3c19680a0806f01ac00180612186156400f91250342161c01b812702c6419c05c872500e60bdc527407380fa000c070833513120a3c0fd831080d7007c095803789f6419a00fc01f0006018402685590f2e1f1436780f700e5007e026807b0d9e1e1422086a9042e08fc026800300c20684035807b0df61e5c00f86cf0f0a03c40a0857301622a4c4e080ab006e09dc445401f88821b3c3c286a9042e1324261800300c206842c3800b01da024c62f809d003e0c52035c0030342035c329404d80d6000c03085590ca602c40d0804d1382150c3cf8fc2809b32f43db80610b0e1b6407680c7012a000c0d084410f0a1e6c3cf821701d2419c05c872509f60c4c0da804d0132126c4c4812718bd03a6030857300a5031e36c84410f0a1adc10b830709f6014a030c0c700f6110403086a90d9e03362be857909f60282030c0cd08821e1435486cf042e01849eb8242819b01ec063ccbd0fa613ec86380030ab2194c220857d0db20684050879d13ad02c622080b108c2031a013c027060d031e22080e901621b3c00182910342020c16f8b1100e615641d783791f8e3f0c06680c680e71e1403940e98f6e02c60588083164d039e001865281bf1e7c2be40b1810602b2055c08b014f029c54b408b8106140459740878bb61b144b540838006194c036d56100d901ae03590c70f2e0da2036c0030342012c16f902b013601b4025809b05be021a039c76d0115012e041809b154602ac19e8003048e0b7c3c281a10162037c03a86af0e9a039c84e934d298e052c1c393172262012c03986d104320b6c1788491186d039e00181a100d9037e1d8807a8163000c0d082df06f23ecc54e946907f102ae04d8aa30156299435b8083154201ec11a82f503be2a642de8a9a8157026c0419427047e29bc03d83b30d52299c0ef85bd14d1020e00180828137000c148408780060684a34813915d6047c08e8ef480eb01d455080870f46026c1ba80ab067a0dd49d4800303420a4411c87851f8e3ecc15987c528aa0af492740ab80062c440cd81a111ce3f1a04dcb0515fe0cf4537913703d1021e00186532ac2324464d833d00f6021c5ac81c7226e325c0af81eb0006066c0d080a91f41021eab0807b0d520b54001878506ea08e41b6819b034206947e382bd056501ee00187c480eb2c14ab0800316120a44551404392360152001c0030077000421f4037820e3eca017d12301ce02c2001c0030f7a00dc59340038632000c017803b270242f404d402f8f7a00bc53b803b8632000c238802f008601d41c29447127e47d453986370e762e842f781bd0ad60cec1a6866b007501d602183850632000c23893810d6e08d4981807503822a3203ac62b0c664e145cb870b1899010e18c80030086236c35b938108e2558400490bd0e6e2a943ab86930c6e08d498180a7159a0cf403d4043800600bc00cd0bd14c9000e01783190f3a000c26389bd14ca000c3de84c7005e29dc1c294471276459c49e88b92ac2000c18c879d137a131c01787850032010c03a82fb010e29d4319822f14d9021e40a86d7274213ec0508441033d01d60f780df25de03a43158633270a2d5a021c385288e24ec429916704e607bc1aa8671033229ba00cc019070a511c49d885322ce24fc465800306321e744de84c7005e1e1422e81e508462b745a086dd010e03d200cc003098e00bc3158633270a2d12001c019013600643ce8757063255843608043001201d419e873f01560e0c1c28a99046a1a5c201849326fe2a6c153903903be2f0c0be800281571cfc19e86c1288e171449e862b0c66210c0e2811880eb5584021800900321e74053944700ea24fc49d8a7f151a2a04465916710a60f640f28a83099a)) (q (ReplayFast.packedGroup 6 0x24a4852893123ea1e8c02c865305aa1db4033838305b601c40b791290106021421c802303d2182c04b8b0300b6027c55b820117ca1a9c57f405b864e10f4027810b00b5021616a87390f2624bc45c892911762b1c56595391eb60a942138ab115a20c9c04b8ad281070b543b680710dba01be03784c500f101c605f808280df1db450184f70216039415c806e80cf1d5c8bb914303d203fc330866900e100d60028b05006a0b3c35e8af7087201445738ad5017a1d0c97d84e9230a2b04498892916421a84043885b214a45dc115849c80b31e8c2d7802480230e14030400580b202443d1801900f200940be806900c20014008838502fe3e1c03a808500ee00ac23484c51756030ca48806680b31e8c00c8079004a05f4055874325f624c44978929000a23ac85280ad036e45dc5508b0516021d5c38593851746068c3129319151218ac37d8aff00b20b0c33080770dd902b635e843902e22a7c54d8aab0d9e13148c292090eae126c55383db0d8a45dc30b838303da1a72055cadd02e22a7200cc3190049003e03b82b90041002e005956114f9002e0058a6f0d7a29b421c8a6902e229e498d892f125222e485286dd0e7229943c58a6f05aa46143b68019070e4c5c53a80210d8a025c044886714ee194c14384c51405002e3d1800b0ca629e43ab873900f20c6436880c514ca0bec1c28625058a298c13980ab14ea4e849c286f5001d02ae1c28a790eae1b1498c8a6a801716bc00585af015609cc3b68a63195e29ac0d0829100420fe2055ca7d14da166c0558a75235a24ec3e892fb14d502ae53e8a6d0b361dac3658a79011a0b9c53540a78a823232050c501178d02763c987950e0a4a3a013c6ad0f0e009c081409ba426496c0474099a2ce1f4432b408d8eae24bc49e928f29ad006e3c4808d0035000e00180ce812b000c07e4093800648a2048c003025d022e00183c0810b000c0c5408380060b4a03fc003269501f60018be680f7000c4ca40798006237203bc00306f901d60018af880e7000c56b406d80062cb2035c0030b1901a60018b0680cb000c574406380062cc2030c0031559017e0018b2280ab000c1bf404d80062a52025c003158501260018a7a8087000c58d403980061962015c00306f500a60018590804b000c3e0402380062bac56e843915d1008600183808023230c0084007800e155c080401f80061c7c32c83350d4e294c32581fd057e2804302401585524f5c0c2400f88820332005c0030f85002600180090d7a072a004c00303862be2001d56100f61edc00182910006194c01181970006003c005802301061aa4004801f0f0a07e415985970e2a166c59e8a8914de25d44b880c3004205f4550821d08d203540318067002a076403240218012007c537837301a2428c55b400b8046007c010819b001605f44da821c801701cc004801f0006008401180290336065c1598b3d004a1e1404482cf06e6002c85185b7077e13045624029801229f2012c023003e000c28d809b032d00860018be3001f000c588801f0f6e066c0d088e7032d00260018653001e007c0018f6b001e002435b801f00061e140d0809b004200940be80290a3600ac6498fc30f6e13643cf86d9088634e4609402b8012000c2ac40298136000c0d0800928490096010809b000606840049425003e000c1ba823900124b9428d4021801e007c01080b50006162a010c09b00060684004801f02fa00a410e400f8012007c001800f00420ddc1ba81a1013605f4073802516d600a600f8ccf010615045434025803e009403a8a88804b00942c98af701062a1a012c00328490086010802380060682010c00900061564010809b1f850086001800905ed003e00480030342026c00785590175003e04d80030342003c00f837502fa333c5b5400f801e020c01080830136000c0d080090ca615642a194148043026c00181a10012194c2ac85431f85003e9c08377046a4b1a004c009003e01dc004809b0042003c00181a1003e0b5c16c8fc700aa0aca007c00905aa000c00780210f6e068404d801f00a2020c7b78a7f02e62a22010c3750006068400487330e4e1c7c007801f0f0a1e7cab0802101560d8c5d689b918be0acc5e1826704be1b3c1904021aac201ea004d561001e000c00484f7004200a400f87850eda039409f82c7195e04e42fc82f902fa4afc85e4009801e04ac011803900120094001801f0b16068405589b8804b000c00f80090b16008c00781a1025601ec32980250f0a1b4415b82350136000c0d086b7008601548c2805f03f60a7c1138c39290a324a012c2b31759002601180390136000c0d0801f0f0a00ac004802505da0acc7ba81f1046a1e1417686b70da20b94126852d03f60f0c1b3826d053e1e7c14c8465245900960118235001200e4007878500920af405580248093026c00181a1003e1e1417682b3004a3dd451c89b4807308e42a9402b856e01ea011c6b7003e000c3c2816f02fa4e2c9b0817b05e20dd495680910f920e0c13e821f0eda52c41048c590de613942c580090ca600e4595400f801e0d9416683772702022435b801f00061e140dd8765064a05f401184f709ea00ac033858b00d204340278284804b007c00181a105660a447e7400f80961adc1bb8049089a4e040018785004a008411d806904fa1bcc12c804f001d) (q (ReplayFast.packedGroup 6 0x1ba007d0bd0f161db4279844101ee003c359803880070044003802900da1d5c03c80170f4e55840178002802300a400b806d0eae001c0089142800f001c030878b127a22e40368029070e0084026801d0122267404d4021800e018498b816f0f1624ec8b3800d0eda022413982b9050e01a49c584e5005650bc025401d800e018485e82df0041001e003834d000a00a200dc2350035001e0148007001a09cc026806d0eae005c4c0401b8f12019c02e80850106016c04880511c0a10d401b86490131001e1a6800d02de006c034800700f9006e1a6808a800f00340038068802f003401486c90d8a00048c2805e801b0194014801b0d8a017c9c2862b002e05bc98b80610cce01d4036877f045e185448b90a50019006e03a802900da006c0008093229e24f400e805f012e019200ec02900ea006c000914f127a22bc049801d00d9006e00b8075005201b43ab807b0036012c032853f004600c4329859b007a149c865893d095222bc45c855d090e08bc10a8046806300fc00b40238036012c014807512b601a200dc01b008601d403695610052019429f802300d20254903893d1172025c047805e8047019403a80290f12008c49e803d009e194a011c06d117208bc315806300fd006eab0801b0062009200dc07500da019429f802900d20f9c1ed8072802f006c03080171276214c0148023070a4942011c017127a22e403a806d009a008c03a8017127a22e400d809d00be018449d885300da00a4315862f00864b44024838511e10276036806510c608ba00dc2a50052017c3628075003600bc03cd5610049006e00d8028804708bc032401b91ee01a200bc029002e018400d91ad0045006e01480752ac202542cd802f0ca5005e00d800d801a00a422b806c801b0b14026802900ea453c0009561012a166c3c484410ca60e148bb804100be0fb43b59385002e003200dc01b005201b43ab838518f1006e03a8065117201b4014877f0e7a139c1178b8f003500ae0158078804f009c03c409b82aa01e2006c00d00f102665af8078812f2e4c03c4091823601e2043c3b900f102168e4807881070e8403c407f8a1201e2039c4c100f10106020807880e3207c03c406785ca01e2031c2bb00f10176368807880b71ab403c40598d4e01e202ac2b700f1014638180788027004c028404f8b0600c406d403f82de00d618c85228027004c036403387ba0002015c04f064d00a6ab080628017002c024401380522cbc18c8ae7006a4bec49490a50326207c3e98523019613ec0098178805300545974023854a017a00fd56100122c2200ec3dd031e019200dc86300bd005e11e82410035000600f8ac70dbe01fc0398001003e2b1c41a8929002e269c00e401f80462b4c0008073003e005c56c402395a6008c000865312ba25640398ac9158e14f400f8ad9134e1d7c37e88d1006616e445c8ad50ab21dcc84a844b0051007e3669181003d008e0158072803f008c54d838500e60004563801725f62b244d389290ebe3f5a000c07300022b4c34a801f2ac22b647e482a50fb22b1c00a8743252a06c4017c319018900ae3a18ac6803f007c011d56115b1007e54d8073070a007c565802315060ce400a8ac880470004569807304e62b243af810f158d007e09d807280032b1c56a80730002133c558801f15921d6c32880230d4e2b3a00fc0730f76005456c4001958e000400f8ac700e62b5439c80150eae2b245b18acb0f121bcc37c802315620bac21d822b133e0a9c051825b00161a8c2599296804714fc0398651232e2b3c49788b9223642ac0448a82803f558456c8ac700e62b5400a8ac90b5e007c18c875700e62d8c56580230c56305429f86df12ba25641d98ab1232e40a4845892f0426030407188b923e20d0c24340238a7e319c039401faac22b64563807315aa0054564853f0eae170c00f862b18cd007e0398015158e2b545648b6315964f5ca828a490a7e30842be857924861c74392805d15a2026c56786a701b2180a00ed0a521ba46b41db80a515a1005600e8005003a005c003c4f304e64e743c4876d122600ac076800703660c6403c9123005e46948639547002a1a040ee831704aa30144aa8555105605749a6801e803b1db400b800904e613cc003801c802b032400a401d83c2031200bc009002e194c00e8929126642944078273052201f40b7818d004616740ee90c700521e2c85e82ed0041008e8d680ff023e02da00ed2fb26362b9a00bc653002e24ec3e8802325f62a740b083a8802f194c3d18017003a02a48c2809d125243741db8aa108722a6a00bc6530f461e2400b838504e62a7453f803f1536110406e82e500aa244c14881a107f100fe3d183370141005e8bb903f007e4bec49490dd002e2a6c1398a830e162b5200bc4f32186005c0b78aa724a209cc547403f95c6216456340238fa24bec54e8a85070a13fa00ec01d15ba06dc580917925f500762cb809902c224ec4fb40098f461dfc01a87390eae00141a68793126224bc49488cb114a429445c8023001200fc35e896912da2b6c11f86dd2546016408b86950d820fcc00e838323722bca02cc757254608fc3c582bd18ca03aa01fc34d0f462b7457683cb007e08bc1da8a8903d218ac3178633011246b457f8b6f022d00263d180090362034a011c0350e7200143c9892f1172) (ReplayFast.packedGroup 4 0x3c803b0002000c03c802f0011000600280012ac22aba000c005000600440028aab0eae003453f833d0006003c2d285a10002001c2208789153a14fc04080670015003e001800d000a29fc555800f0ca6005c54e400fa15a166c45c808c801b003c00280032ac22abc00a80130ca600140078aab2ac22abc0068003153e2a745b18aa1002e16949eb80010a4601c43e98113019600b41dd808700b22a643288aa4802f00140018b6315420234457818f012e0f6c55380410065004e0018005001e2aacab08aaf00262a7c2cd8056802700540014011802a2a7a007cdf5001e000c004803a801f00bc00682cf01120684148802506d2156417b8fe4801b003c139800c801f0c6414881a1001e004403b8005153e194c0538aaa8023003400980890022014c02284f9004d004e002800f153e0a443298003155e1bf454e400faa060062006c31900d5001e00f8002800b01e4003834d000a00ea003c00700160034007802480231d9c012400faac2001c00580130076000c11a808300021b243ab8708801b1d9c1c680550035001e03c95610006001c00084fd0075001e01d800300262dfc49490dd069a0e14478816f006a0012001c00d00f20044003802900da1d5c001800f0dba4c5c00b91430706)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35958 : (runProg 6 (evenMask 217) (s35958,get4 s35958 0) p35958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h46 h64 h78 h79 h87 h91 h96 h106 h111 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35958 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3425,(R Z7620 u111 111),(R u1 Z4 1)⟩,⟨Z970,Z4528,Z970,Z970⟩,⟨(R u4 Z1827 4),Z5703,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2607,Z6606,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z174 68),Z3645,(R Z7813 u46 46),(R u68 Z174 68)⟩,⟨(R u87 Z1156 87),(R (R Z4940 u15 15) u79 79),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1986,Z5810,Z1986,Z1986⟩,⟨(R u117 Z2744 117),(R Z6835 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3828,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1333,(R (R Z5031 u15 15) u79 79),Z1333,Z1333⟩,⟨Z2140,Z6074,Z2140,Z2140⟩,⟨(R u128 Z2905 128),Z7107,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4100 u15 15) u79 79),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5382,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2347 u111 111),(R Z6336 u46 46),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7349 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,(R Z7657 u111 111),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),Z4596,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1863 68),Z5737,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2649,(R Z6662 u111 111),Z2649,Z2649⟩⟩,⟨⟨Z225,Z3707,Z225,Z225⟩,⟨(R u87 Z1179 87),(R (R Z4971 u15 15) u79 79),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2030,Z5839,Z2030,Z2030⟩,⟨(R u53 Z2761 53),(R Z6871 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z464,Z3863,Z464,Z464⟩,⟨(R u91 Z1378 91),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2217,Z6138,Z2217,Z2217⟩,⟨(R u121 Z2935 121),Z7147,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4120 u15 15) u79 79),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u1 Z1663 1),(R Z5409 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2413,(R Z6410 u30 30),Z2413,Z2413⟩,⟨Z3209,(R Z7408 u111 111),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z88,Z3564,Z7718,Z88⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4651,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u117 Z1911 117),(R Z5767 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2684,Z6724,Z2684,Z2684⟩⟩,⟨⟨Z281,Z3738,Z281,Z281⟩,⟨(R Z1234 u96 96),(R (R (R Z4999 u15 15) u79 79) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2059,(R Z5866 u124 124),Z2059,Z2059⟩,⟨(R u53 Z2808 53),Z6966,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3885,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1412 32),(R Z5138 u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2248,Z6210,Z2248,Z2248⟩,⟨(R u57 Z2951 57),(R Z7199 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z873,Z4187,Z873,Z873⟩,⟨Z1729,(R Z5578 u124 124),Z1729,Z1729⟩,⟨Z2491,Z6474,Z2491,Z2491⟩,⟨(R u128 (R (R Z3313 u96 96) u124 124) 128),(R Z7447 u30 30),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3615,(R Z7757 u30 30),(R u4 Z157 4)⟩,⟨Z1113,Z4720,Z1113,Z1113⟩,⟨Z1962,(R (R Z5787 u106 106) u124 124),Z1962,Z1962⟩,⟨(R u53 Z2721 53),Z6774,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3782,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1290,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1290,Z1290⟩,⟨Z2081,Z6006,Z2081,Z2081⟩,⟨Z2865,(R Z7043 u30 30),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1481,Z5183,Z1481,Z1481⟩,⟨(R Z2293 u124 124),Z6274,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z3013 57),(R Z7269 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z908,(R Z4382 u106 106),Z908,Z908⟩,⟨Z1788,Z5681,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6546 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3355,(R Z7476 u111 111),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3451,(R Z7640 u111 111),(R u1 Z8 1)⟩,⟨(R u4 Z980 4),(R Z4542 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),(R Z5711 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2611,(R Z6618 u111 111),Z2611,Z2611⟩⟩,⟨⟨(R u1 Z181 1),Z3671,(R (R Z7827 u46 46) u111 111),(R u1 Z181 1)⟩,⟨(R u87 Z1161 87),(R (R Z4944 u15 15) u79 79),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2007,Z5816,Z2007,Z2007⟩,⟨(R u117 Z2749 117),(R Z6843 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3832,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,(R (R Z5035 u15 15) u79 79),Z1337,Z1337⟩,⟨(R Z2159 u46 46),(R Z6088 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2918 57),(R Z7118 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4106 u15 15) u79 79),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u91 Z1592 91),Z5389,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2388,Z6354,Z2388,Z2388⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7359 u30 30) u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R Z7678 u46 46),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),Z4608,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),Z5742,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2665,(R Z6677 u111 111),Z2665,Z2665⟩⟩,⟨⟨(R u14 Z243 14),Z3713,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u32 Z1196 32),(R (R Z4975 u15 15) u79 79),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2041,Z5846,Z2041,Z2041⟩,⟨(R u117 Z2781 117),(R Z6879 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3873,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1385 91),(R (R Z5052 u15 15) u79 79),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2225,(R Z6154 u46 46),Z2225,Z2225⟩,⟨(R u121 Z2939 121),(R Z7159 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4146,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5416 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2423 u15 15),Z6432,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R Z3233 u64 64),Z7428,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3570,(R (R Z7727 u46 46) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1077,Z4674,Z1077,Z1077⟩,⟨Z1919,(R Z5772 u106 106),Z1919,Z1919⟩,⟨Z2692,(R Z6728 u111 111),Z2692,Z2692⟩⟩,⟨⟨(R u87 Z317 87),Z3754,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u57 Z1254 57),(R (R Z5003 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2066,Z5954,Z2066,Z2066⟩,⟨(R u53 Z2820 53),(R Z6988 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3971,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1423 91),(R Z5156 u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2259,(R Z6222 u111 111),Z2259,Z2259⟩,⟨(R u57 Z2955 57),(R Z7234 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z885,Z4270,Z885,Z885⟩,⟨Z1738,Z5586,Z1738,Z1738⟩,⟨Z2495,(R Z6482 u111 111),Z2495,Z2495⟩,⟨Z3317,(R Z7451 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3619,(R (R (R Z7763 u30 30) u46 46) u111 111),(R u68 Z162 68)⟩,⟨Z1117,(R (R Z4910 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1968,Z5794,Z1968,Z1968⟩,⟨(R u53 Z2728 53),(R Z6783 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3787,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1311 u30 30),(R (R (R Z5019 u15 15) u79 79) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u57 Z2089 57),(R Z6018 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2881 u64 64),(R Z7049 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4085 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1496,(R Z5191 u124 124),Z1496,Z1496⟩,⟨(R Z2316 u46 46),Z6286,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 Z3039 121),(R (R Z7287 u46 46) u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z915,Z4413,Z915,Z915⟩,⟨Z1799,Z5688,Z1799,Z1799⟩,⟨Z2560,(R Z6552 u30 30),Z2560,Z2560⟩,⟨Z3375,(R (R Z7483 u46 46) u111 111),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3458,(R Z7645 u30 30),(R u1 Z16 1)⟩,⟨(R u4 Z987 4),(R Z4562 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),Z5720,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2635,Z6634,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z206 65),Z3677,(R (R Z7837 u46 46) u111 111),(R u65 Z206 65)⟩,⟨(R u87 Z1167 87),(R (R Z4948 u15 15) u79 79),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2016,Z5827,Z2016,Z2016⟩,⟨Z2753,Z6851,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z430 65),Z3840,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1368 91),(R (R (R Z5039 u15 15) u79 79) u124 124),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2189,Z6106,Z2189,Z2189⟩,⟨(R u57 Z2927 57),(R Z7128 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R Z4111 u15 15) u79 79) u124 124),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u32 Z1612 32),Z5397,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6374,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7379 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3530,(R Z7692 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1043 53),Z4626,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1885 53),(R Z5751 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2670,(R (R Z6690 u46 46) u111 111),Z2670,Z2670⟩⟩,⟨⟨Z258,Z3725,Z258,Z258⟩,⟨(R Z1205 u23 23),(R (R Z4991 u15 15) u79 79),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2050,Z5855,Z2050,Z2050⟩,⟨(R u117 Z2785 117),(R Z6914 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3877,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1389 91),(R (R Z5056 u15 15) u79 79),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2237 u111 111),Z6174,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2943 121),(R Z7168 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z833,Z4166,Z833,Z833⟩,⟨(R u65 Z1703 65),Z5552,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,Z6442,Z2459,Z2459⟩,⟨(R u128 Z3244 128),Z7432,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3589,(R (R Z7744 u30 30) u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1098 u30 30),(R Z4683 u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1945 u46 46),(R (R Z5776 u106 106) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2698,Z6740,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z335 4),Z3759,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),(R (R Z5007 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2071,Z5970,Z2071,Z2071⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7018 u46 46),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4066 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1469 u30 30),Z5164,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2267,Z6238,Z2267,Z2267⟩,⟨(R u121 Z2981 121),(R Z7244 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z891,Z4294,Z891,Z891⟩,⟨(R Z1760 u106 106),(R Z5667 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u128 Z2499 128),Z6502,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3331,Z7462,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3632,(R Z7787 u46 46),(R u68 Z166 68)⟩,⟨Z1121,(R (R Z4914 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1972,Z5801,Z1972,Z1972⟩,⟨(R u53 Z2735 53),(R Z6790 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3800,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1325,(R (R Z5023 u15 15) u79 79),Z1325,Z1325⟩,⟨(R u57 Z2100 57),Z6038,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u128 Z2893 128),(R Z7065 u111 111),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u14 Z607 14),(R (R Z4089 u15 15) u79 79),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1531,(R Z5360 u124 124),Z1531,Z1531⟩,⟨Z2326,Z6306,Z2326,Z2326⟩,⟨Z3072,Z7302,Z3072,Z3072⟩⟩,⟨⟨(R Z941 u27 27),(R Z4502 u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1808,Z5694,Z1808,Z1808⟩,⟨Z2584,(R (R Z6558 u30 30) u111 111),Z2584,Z2584⟩,⟨Z3390,(R Z7512 u30 30),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R (R Z7649 u30 30) u111 111),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R Z4571 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),Z5725,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2645,Z6654,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z213 65),Z3691,(R (R Z7849 u46 46) u111 111),(R u65 Z213 65)⟩,⟨(R u87 Z1175 87),(R (R Z4967 u15 15) u79 79),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2026,(R Z5832 u124 124),Z2026,Z2026⟩,⟨(R u53 Z2757 53),(R Z6859 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z444,Z3859,Z444,Z444⟩,⟨(R u91 Z1374 91),(R (R (R Z5044 u15 15) u79 79) u124 124),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2207,Z6122,Z2207,Z2207⟩,⟨(R u121 Z2931 121),(R (R Z7134 u30 30) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R (R Z4115 u15 15) u79 79),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5404,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2406,(R Z6390 u111 111),Z2406,Z2406⟩,⟨(R u128 Z3197 128),(R Z7393 u46 46),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3546,Z7700,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),Z4634,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),(R (R Z5758 u106 106) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2678,Z6713,Z2678,Z2678⟩⟩,⟨⟨(R Z276 u78 78),Z3732,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u87 Z1215 87),(R (R Z4995 u15 15) u79 79),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2054,(R Z5860 u124 124),Z2054,Z2054⟩,⟨(R u117 Z2789 117),Z6940,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u91 Z522 91),Z3881,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1393 91),Z5114,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2241 u111 111),(R Z6196 u30 30),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z2947 57),(R Z7192 u30 30),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4178 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1718,Z5568,Z1718,Z1718⟩,⟨(R (R Z2475 u46 46) u64 64),Z6458,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨(R u128 Z3293 128),(R Z7441 u111 111),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3595,(R (R Z7751 u30 30) u111 111),(R u4 Z153 4)⟩,⟨Z1103,Z4702,Z1103,Z1103⟩,⟨Z1951,(R Z5782 u106 106),Z1951,Z1951⟩,⟨Z2715,(R Z6754 u30 30),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z345 4),Z3775,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5011 u15 15) u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2077,Z5986,Z2077,Z2077⟩,⟨(R u117 Z2846 117),(R Z7028 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4077 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1473,Z5171,Z1473,Z1473⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6254 u30 30),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z3001 57),(R (R Z7254 u30 30) u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z899,Z4310,Z899,Z899⟩,⟨(R Z1764 u106 106),(R Z5677 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6526,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3341,Z7468,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3639,Z7806,(R u68 Z170 68)⟩,⟨Z1125,(R (R (R Z4918 u15 15) u79 79) u124 124),Z1125,Z1125⟩,⟨Z1976,Z5806,Z1976,Z1976⟩,⟨(R u117 Z2740 117),(R Z6819 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z387,Z3809,Z387,Z387⟩,⟨Z1329,(R (R Z5027 u15 15) u79 79),Z1329,Z1329⟩,⟨(R u121 Z2126 121),Z6054,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2900 128),(R Z7079 u111 111),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4094 u15 15) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5373 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2342 u111 111),Z6322,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3076,(R Z7328 u46 46),Z3076,Z3076⟩⟩,⟨⟨(R u91 Z952 91),Z4510,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1817,(R Z5699 u124 124),Z1817,Z1817⟩,⟨Z2600,Z6570,Z2600,Z2600⟩,⟨Z3417,(R Z7568 u30 30),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,(R Z7633 u30 30),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),Z4530,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),(R Z5706 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2608,Z6610,Z2608,Z2608⟩⟩,⟨⟨Z175,Z3647,(R Z7819 u46 46),Z175⟩,⟨(R u87 Z1157 87),(R (R Z4941 u15 15) u79 79),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1995,(R Z5811 u124 124),Z1995,Z1995⟩,⟨(R u117 Z2745 117),(R Z6839 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3829,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1334,(R (R Z5032 u15 15) u79 79),Z1334,Z1334⟩,⟨Z2151,Z6078,Z2151,Z2151⟩,⟨Z2908,(R Z7108 u30 30),Z2908,Z2908⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4102 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1553,Z5383,Z1553,Z1553⟩,⟨Z2376,(R Z6338 u111 111),Z2376,Z2376⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7356 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,(R Z7663 u46 46),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),Z4600,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),Z5738,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2659,(R Z6664 u111 111),Z2659,Z2659⟩⟩,⟨⟨Z228,Z3708,Z228,Z228⟩,⟨(R u87 Z1180 87),(R (R Z4972 u15 15) u79 79),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2032,Z5842,Z2032,Z2032⟩,⟨(R u53 Z2762 53),(R Z6874 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z469,Z3864,Z469,Z469⟩,⟨(R u91 Z1379 91),(R (R Z5049 u15 15) u79 79),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2219,Z6142,Z2219,Z2219⟩,⟨(R u121 Z2936 121),(R Z7148 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4126,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u1 Z1672 1),Z5411,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2415,(R Z6412 u30 30),Z2415,Z2415⟩,⟨Z3211,(R Z7419 u46 46),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3566,(R Z7719 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),Z4653,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1913 117),(R Z5768 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2689,Z6725,Z2689,Z2689⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3739,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1235,(R (R Z5000 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2062,(R Z5867 u124 124),Z2062,Z2062⟩,⟨(R u53 Z2809 53),(R Z6972 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z546,Z3886,Z546,Z546⟩,⟨(R u32 Z1413 32),Z5147,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2254,Z6212,Z2254,Z2254⟩,⟨(R u57 Z2952 57),(R Z7212 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z877,Z4188,Z877,Z877⟩,⟨Z1734,(R Z5581 u124 124),Z1734,Z1734⟩,⟨(R u128 Z2492 128),Z6476,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨(R u128 (R Z3314 u96 96) 128),(R Z7448 u30 30),(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3616,(R (R Z7759 u30 30) u46 46),(R u4 Z158 4)⟩,⟨Z1114,(R (R Z4905 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1963,(R Z5788 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2724 53),(R Z6775 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3783,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1291,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1291,Z1291⟩,⟨Z2082,Z6010,Z2082,Z2082⟩,⟨Z2871,Z7044,Z2871,Z2871⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1485,(R Z5184 u124 124),Z1485,Z1485⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6278 u46 46),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z3036 121),Z7270,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z911,Z4398,Z911,Z911⟩,⟨Z1789,(R Z5684 u124 124),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6548 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3357,Z7477,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3452,Z7641,(R u1 Z12 1)⟩,⟨(R u4 Z982 4),Z4551,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),Z5717,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2613,(R Z6620 u111 111),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z186 1),Z3672,(R Z7833 u46 46),(R u1 Z186 1)⟩,⟨(R u87 Z1163 87),(R (R Z4945 u15 15) u79 79),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2009,Z5817,Z2009,Z2009⟩,⟨(R u117 Z2750 117),(R (R Z6844 u30 30) u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3833,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,(R (R Z5036 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2160,(R Z6090 u111 111),Z2160,Z2160⟩,⟨(R u57 Z2920 57),Z7123,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4108 u15 15) u79 79),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u87 Z1594 87),Z5390,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6358,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7360 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3521,Z7680,(R u65 Z33 65)⟩,⟨Z1023,(R Z4609 u124 124),Z1023,Z1023⟩,⟨(R u53 Z1877 53),Z5743,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2666,(R Z6678 u111 111),Z2666,Z2666⟩⟩,⟨⟨(R u14 Z248 14),Z3715,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u32 Z1197 32),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2042,(R Z5851 u124 124),Z2042,Z2042⟩,⟨(R u117 Z2782 117),(R Z6897 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3874,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1386 91),(R (R Z5053 u15 15) u79 79),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2230,(R Z6156 u46 46),Z2230,Z2230⟩,⟨(R u121 Z2940 121),(R Z7160 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4150 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z5525,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2424 u15 15),(R Z6434 u46 46),(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨(R Z3234 u64 64),Z7429,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3581,(R Z7728 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,Z4676,Z1082,Z1082⟩,⟨Z1924,(R Z5773 u106 106),Z1924,Z1924⟩,⟨Z2693,Z6734,Z2693,Z2693⟩⟩,⟨⟨(R u87 Z323 87),Z3756,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R Z1256 u27 27),(R (R Z5004 u15 15) u79 79),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2067,Z5958,Z2067,Z2067⟩,⟨(R u117 Z2833 117),(R (R Z6997 u30 30) u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4050 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5157,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2261,(R Z6224 u111 111),Z2261,Z2261⟩,⟨(R u57 Z2956 57),(R Z7235 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z887,(R Z4274 u106 106),Z887,Z887⟩,⟨Z1741,Z5662,Z1741,Z1741⟩,⟨(R u128 Z2496 128),Z6486,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3319,Z7456,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3620,(R (R Z7764 u30 30) u46 46),(R u68 Z163 68)⟩,⟨Z1118,(R (R (R Z4911 u15 15) u79 79) u106 106),Z1118,Z1118⟩,⟨Z1969,Z5795,Z1969,Z1969⟩,⟨(R u53 Z2729 53),Z6787,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3789,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1314 u30 30),(R (R (R Z5020 u15 15) u79 79) u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u57 Z2091 57),Z6022,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2883 u64 64),(R Z7058 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4086 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1497,Z5333,Z1497,Z1497⟩,⟨(R Z2318 u46 46),Z6294,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7288 u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z916,Z4415,Z916,Z916⟩,⟨Z1802,(R Z5690 u124 124),Z1802,Z1802⟩,⟨Z2576,(R (R Z6553 u30 30) u46 46),Z2576,Z2576⟩,⟨Z3382,(R Z7484 u46 46),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3477,(R Z7646 u30 30),(R u1 Z17 1)⟩,⟨(R u4 Z989 4),(R Z4563 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1851 68),(R Z5722 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2636,(R Z6638 u46 46),Z2636,Z2636⟩⟩,⟨⟨(R u65 Z207 65),Z3684,(R Z7838 u46 46),(R u65 Z207 65)⟩,⟨(R u87 Z1169 87),(R (R (R Z4949 u15 15) u79 79) u124 124),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2022,(R Z5829 u124 124),Z2022,Z2022⟩,⟨(R u53 Z2754 53),(R Z6852 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3841,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1369 91),(R (R Z5041 u15 15) u79 79),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2194,Z6110,Z2194,Z2194⟩,⟨(R u57 Z2928 57),(R Z7129 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R Z4112 u15 15) u79 79) u124 124),(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R u32 Z1614 32),Z5398,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2402,Z6384,Z2402,Z2402⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7384 u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3531,(R (R Z7693 u30 30) u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1044 u23 23),Z4628,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u53 Z1888 53),(R Z5754 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2671,(R (R Z6692 u46 46) u111 111),Z2671,Z2671⟩⟩,⟨⟨Z264,Z3727,Z264,Z264⟩,⟨(R u87 Z1209 87),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2051,Z5856,Z2051,Z2051⟩,⟨(R u117 Z2786 117),(R Z6928 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3878,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1390 91),(R Z5078 u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2238 u111 111),Z6182,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2944 121),Z7181,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4170,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,(R Z5556 u124 124),Z1706,Z1706⟩,⟨Z2461,Z6450,Z2461,Z2461⟩,⟨(R u128 Z3246 128),(R Z7434 u30 30),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3591,(R (R Z7745 u30 30) u111 111),(R u4 Z144 4)⟩,⟨(R Z1100 u30 30),Z4690,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1948 u46 46),(R Z5778 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2699,Z6743,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z339 4),Z3761,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),(R (R Z5008 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2072,Z5974,Z2072,Z2072⟩,⟨(R u117 Z2843 117),(R Z7023 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4068 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1470 u30 30),Z5165,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2268,Z6242,Z2268,Z2268⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7245 u111 111),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z894,Z4298,Z894,Z894⟩,⟨Z1761,(R (R Z5669 u106 106) u124 124),Z1761,Z1761⟩,⟨(R u128 Z2500 128),Z6514,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3333,(R Z7464 u46 46),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3633,(R (R Z7791 u46 46) u111 111),(R u68 Z167 68)⟩,⟨Z1122,(R (R Z4915 u15 15) u79 79),Z1122,Z1122⟩,⟨Z1973,Z5802,Z1973,Z1973⟩,⟨(R u53 Z2736 53),(R Z6802 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3801,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1326,(R (R Z5024 u15 15) u79 79),Z1326,Z1326⟩,⟨(R u121 Z2121 121),Z6042,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2894 128),(R Z7072 u30 30),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4090 u15 15) u79 79),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1533,Z5362,Z1533,Z1533⟩,⟨Z2328,(R Z6310 u30 30),Z2328,Z2328⟩,⟨(R Z3073 u64 64),(R Z7303 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z942 u23 23) u27 27),Z4505,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨Z1813,(R Z5695 u124 124),Z1813,Z1813⟩,⟨Z2585,(R (R Z6560 u30 30) u111 111),Z2585,Z2585⟩,⟨Z3412,(R Z7518 u46 46),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,(R Z7650 u30 30),(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),(R Z4574 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),(R Z5729 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2646,Z6656,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z214 65),Z3692,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1176 87),(R (R Z4968 u15 15) u79 79),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2027 u111 111),(R Z5836 u124 124),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2758 53),(R Z6860 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u14 Z447 14),Z3860,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u91 Z1375 91),(R (R Z5045 u15 15) u79 79),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2210,Z6126,Z2210,Z2210⟩,⟨(R u121 Z2932 121),(R Z7135 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R (R Z4116 u15 15) u79 79),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5405 u124 124),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2407,Z6394,Z2407,Z2407⟩,⟨(R u128 Z3198 128),Z7399,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3550,(R Z7701 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),Z4636,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1905 117),(R Z5760 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2679,Z6716,Z2679,Z2679⟩⟩,⟨⟨Z277,Z3733,Z277,Z277⟩,⟨(R u87 Z1218 87),(R (R Z4996 u15 15) u79 79),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2055,(R Z5861 u124 124),Z2055,Z2055⟩,⟨Z2805,(R Z6942 u46 46),Z2805,Z2805⟩⟩,⟨⟨Z523,Z3882,Z523,Z523⟩,⟨Z1394,Z5131,Z1394,Z1394⟩,⟨Z2242,Z6202,Z2242,Z2242⟩,⟨(R u57 Z2948 57),Z7195,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z859,Z4182,Z859,Z859⟩,⟨Z1720,Z5571,Z1720,Z1720⟩,⟨(R (R Z2477 u46 46) u64 64),Z6462,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨(R u128 Z3298 128),Z7442,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3596,(R Z7754 u30 30),(R u4 Z154 4)⟩,⟨Z1105,Z4706,Z1105,Z1105⟩,⟨Z1954,(R (R Z5783 u106 106) u124 124),Z1954,Z1954⟩,⟨(R Z2716 u124 124),(R Z6760 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3776,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2078,(R Z5990 u30 30),Z2078,Z2078⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z7031 u46 46) u111 111),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4078 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1474,Z5177,Z1474,Z1474⟩,⟨(R Z2290 u106 106),Z6262,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3002 57),(R Z7255 u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z901,Z4311,Z901,Z901⟩,⟨Z1765,Z5678,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6534 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3351,(R Z7470 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3641,(R Z7809 u111 111),(R u68 Z171 68)⟩,⟨Z1126,(R (R Z4919 u15 15) u79 79),Z1126,Z1126⟩,⟨Z1977,Z5807,Z1977,Z1977⟩,⟨(R u117 Z2741 117),Z6823,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3823,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1330,(R (R Z5028 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u121 Z2128 121),Z6058,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2902 128),Z7084,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4096 u15 15) u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5376 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2344 u111 111),Z6326,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3078 u64 64),(R Z7333 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u91 (R u87 Z954 87) 91),Z4512,(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨Z1818,Z5700,Z1818,Z1818⟩,⟨Z2601,(R Z6586 u46 46),Z2601,Z2601⟩,⟨Z3420,(R Z7574 u46 46),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3428,Z7638,(R u1 Z6 1)⟩,⟨(R u4 Z976 4),Z4534,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),(R Z5708 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2609,Z6612,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z176 1),Z3649,Z7821,(R u1 Z176 1)⟩,⟨(R u87 Z1158 87),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2000,Z5813,Z2000,Z2000⟩,⟨(R u117 Z2747 117),(R Z6840 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3830,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1335,(R (R (R Z5033 u15 15) u79 79) u124 124),Z1335,Z1335⟩,⟨(R Z2157 u46 46),Z6082,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2914 57),(R Z7114 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4103 u15 15) u79 79),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u32 Z1557 32),Z5385,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2377,Z6342,Z2377,Z2377⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7357 u30 30),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,Z7671,(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),Z4602,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1865,Z5739,Z1865,Z1865⟩,⟨Z2660,Z6666,Z2660,Z2660⟩⟩,⟨⟨(R u14 Z237 14),Z3710,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u87 Z1181 87),(R (R Z4973 u15 15) u79 79),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2033,Z5843,Z2033,Z2033⟩,⟨(R u53 Z2763 53),(R Z6875 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3866,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1381 91),(R (R Z5050 u15 15) u79 79),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2223,Z6146,Z2223,Z2223⟩,⟨(R u121 Z2937 121),Z7150,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4134,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1680,(R Z5412 u124 124),Z1680,Z1680⟩,⟨Z2418,Z6418,Z2418,Z2418⟩,⟨Z3231,Z7423,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3568,(R Z7723 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),Z4655,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),(R Z5769 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2690,Z6726,Z2690,Z2690⟩⟩,⟨⟨(R Z303 u15 15),Z3741,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1242 57),(R (R Z5001 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2064,(R Z5869 u124 124),Z2064,Z2064⟩,⟨(R u53 Z2817 53),(R Z6978 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z3899 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1418 u27 27),(R Z5152 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2256,Z6214,Z2256,Z2256⟩,⟨(R u57 Z2953 57),(R Z7224 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z879,Z4258,Z879,Z879⟩,⟨Z1735,Z5582,Z1735,Z1735⟩,⟨Z2493,(R Z6478 u46 46),Z2493,Z2493⟩,⟨(R u128 (R (R Z3315 u96 96) u124 124) 128),(R (R Z7449 u30 30) u46 46),(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3617,(R (R Z7760 u30 30) u111 111),(R u68 Z160 68)⟩,⟨Z1115,(R (R Z4907 u15 15) u79 79),Z1115,Z1115⟩,⟨Z1965,Z5789,Z1965,Z1965⟩,⟨(R u53 Z2725 53),(R Z6776 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3784,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1302,Z1302⟩,⟨Z2083,(R Z6014 u46 46),Z2083,Z2083⟩,⟨Z2878,Z7046,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4083 u15 15) u79 79) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1487,Z5186,Z1487,Z1487⟩,⟨Z2295,(R Z6280 u46 46),Z2295,Z2295⟩,⟨(R u121 Z3037 121),(R Z7275 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z913,Z4406,Z913,Z913⟩,⟨Z1790,Z5686,Z1790,Z1790⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6549 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3359,(R Z7479 u46 46),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3454,(R Z7643 u30 30),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R Z4555 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),Z5718,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2623,Z6622,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z193 1),Z3674,(R Z7834 u111 111),(R u1 Z193 1)⟩,⟨(R u87 Z1165 87),(R (R Z4946 u15 15) u79 79),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2010,Z5822,Z2010,Z2010⟩,⟨(R u117 Z2751 117),(R (R Z6845 u30 30) u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3835,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,(R (R Z5037 u15 15) u79 79),Z1339,Z1339⟩,⟨(R Z2161 u46 46),Z6094,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2921 57),(R Z7124 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R Z4109 u15 15) u79 79) u124 124),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R u91 (R u87 Z1597 87) 91),Z5391,(R u91 (R u87 Z1597 87) 91),(R u91 (R u87 Z1597 87) 91)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6362 u30 30),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3158,(R Z7366 u46 46),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3527,(R (R Z7682 u46 46) u111 111),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R Z4612 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1879 53),(R Z5744 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2667,Z6682,Z2667,Z2667⟩⟩,⟨⟨Z251,Z3716,Z251,Z251⟩,⟨(R u32 Z1200 32),(R (R Z4977 u15 15) u79 79),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2044,Z5852,Z2044,Z2044⟩,⟨(R u117 Z2783 117),Z6902,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3875,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1387 91),(R (R (R Z5054 u15 15) u79 79) u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2235,(R Z6158 u111 111),Z2235,Z2235⟩,⟨(R u121 Z2941 121),(R Z7163 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4151 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1698 65),(R Z5539 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2426 u15 15),(R Z6436 u46 46),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R Z3235 u64 64),(R Z7430 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3585,(R Z7736 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,Z4678,Z1088,Z1088⟩,⟨Z1928,(R Z5774 u106 106),Z1928,Z1928⟩,⟨Z2695,Z6737,Z2695,Z2695⟩⟩,⟨⟨(R Z329 u79 79),Z3757,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5005 u15 15) u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2068,Z5962,Z2068,Z2068⟩,⟨(R u117 Z2834 117),(R Z7005 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4052 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,Z5158,Z1447,Z1447⟩,⟨Z2264,Z6226,Z2264,Z2264⟩,⟨(R u121 Z2977 121),(R Z7238 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z888,Z4282,Z888,Z888⟩,⟨Z1744,(R Z5665 u106 106),Z1744,Z1744⟩,⟨(R u128 Z2497 128),(R Z6494 u30 30),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3321,(R Z7457 u46 46),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3621,(R (R Z7766 u30 30) u111 111),(R u68 Z164 68)⟩,⟨Z1119,(R (R Z4912 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1970,Z5796,Z1970,Z1970⟩,⟨(R u53 Z2731 53),Z6788,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3795,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1316,(R (R Z5021 u15 15) u79 79),Z1316,Z1316⟩,⟨(R u57 Z2093 57),Z6030,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2885 u64 64),Z7063,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z595,(R (R Z4087 u15 15) u79 79),Z595,Z595⟩,⟨Z1498,Z5339,Z1498,Z1498⟩,⟨(R Z2320 u46 46),Z6298,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7290 u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z917,Z4490,Z917,Z917⟩,⟨Z1803,Z5692,Z1803,Z1803⟩,⟨Z2581,(R (R Z6554 u30 30) u46 46),Z2581,Z2581⟩,⟨Z3385,(R Z7502 u30 30),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R Z7647 u30 30),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),(R Z4566 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),Z5723,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2637,(R Z6642 u111 111),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z208 65),Z3689,(R (R Z7843 u46 46) u111 111),(R u65 Z208 65)⟩,⟨(R u87 Z1172 87),(R (R Z4950 u15 15) u79 79),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R Z2024 u111 111),Z5830,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2755 53),Z6857,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z436,Z3854,Z436,Z436⟩,⟨(R u91 Z1372 91),(R (R Z5042 u15 15) u79 79),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2196,Z6114,Z2196,Z2196⟩,⟨(R u57 Z2929 57),(R Z7132 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z758,(R (R Z4113 u15 15) u79 79),Z758,Z758⟩,⟨(R u32 Z1623 32),Z5402,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2403,(R Z6386 u46 46),Z2403,Z2403⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7388 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3533,(R (R Z7694 u30 30) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4630,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u53 Z1891 53),(R Z5755 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2672,(R Z6694 u46 46),Z2672,Z2672⟩⟩,⟨⟨Z270,Z3729,Z270,Z270⟩,⟨(R u87 Z1211 87),(R (R Z4993 u15 15) u79 79),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2052,Z5858,Z2052,Z2052⟩,⟨(R u117 Z2787 117),Z6934,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3879,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1391 91),Z5087,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2239,Z6186,Z2239,Z2239⟩,⟨(R u121 Z2945 121),(R Z7184 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4171,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5566,Z1712,Z1712⟩,⟨Z2463,(R Z6454 u30 30),Z2463,Z2463⟩,⟨(R Z3263 u111 111),Z7439,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3593,(R Z7746 u30 30),(R u4 Z146 4)⟩,⟨(R Z1101 u30 30),Z4692,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1949 u46 46),(R Z5779 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2713 u124 124),(R Z6744 u46 46),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3762,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2073,Z5978,Z2073,Z2073⟩,⟨(R u117 Z2844 117),Z7025,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4074 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1471 u30 30),Z5166,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2273,Z6246,Z2273,Z2273⟩,⟨Z2999,(R Z7250 u30 30),Z2999,Z2999⟩⟩,⟨⟨Z895,(R Z4302 u124 124),Z895,Z895⟩,⟨(R Z1762 u106 106),(R Z5670 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2502 u111 111),(R Z6518 u46 46),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3337,(R Z7465 u111 111),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3635,Z7801,(R u68 Z168 68)⟩,⟨Z1123,(R (R Z4916 u15 15) u79 79),Z1123,Z1123⟩,⟨Z1974,Z5803,Z1974,Z1974⟩,⟨(R u117 Z2737 117),(R Z6803 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3803,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1327,(R (R Z5025 u15 15) u79 79),Z1327,Z1327⟩,⟨(R u121 Z2123 121),Z6046,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z2896 128),Z7077,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z644,(R (R Z4091 u15 15) u79 79),Z644,Z644⟩,⟨Z1535,Z5366,Z1535,Z1535⟩,⟨Z2330,Z6314,Z2330,Z2330⟩,⟨(R Z3074 u64 64),(R Z7304 u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u91 Z945 91),Z4506,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1814,Z5697,Z1814,Z1814⟩,⟨Z2598,(R Z6561 u30 30),Z2598,Z2598⟩,⟨Z3413,(R Z7542 u46 46),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,Z7655,(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R (R Z4578 u106 106) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),Z5730,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2647,(R Z6658 u46 46),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z218 65),Z3694,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1177 87),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2028 u111 111),Z5837,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2759 53),(R Z6865 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u14 Z453 14),Z3861,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u91 Z1376 91),(R (R Z5046 u15 15) u79 79),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2212,(R Z6130 u30 30),Z2212,Z2212⟩,⟨(R u121 Z2933 121),Z7140,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4118 u15 15) u79 79),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5407,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2409,Z6402,Z2409,Z2409⟩,⟨(R u128 Z3199 128),Z7403,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3557,(R Z7702 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4638 u124 124),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1907 117),(R Z5761 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2680,Z6719,Z2680,Z2680⟩⟩,⟨⟨(R Z279 u78 78),Z3735,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1221,(R (R Z4997 u15 15) u79 79),Z1221,Z1221⟩,⟨Z2056,Z5864,Z2056,Z2056⟩,⟨Z2806,(R Z6943 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z529 91),Z3883,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u32 Z1407 32),(R Z5135 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2243,Z6204,Z2243,Z2243⟩,⟨(R u57 Z2949 57),Z7197,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z864,Z4185,Z864,Z864⟩,⟨Z1723,(R Z5574 u124 124),Z1723,Z1723⟩,⟨(R (R Z2478 u46 46) u64 64),Z6466,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R u128 Z3304 128),(R Z7444 u30 30),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3613,(R (R Z7755 u30 30) u46 46),(R u4 Z155 4)⟩,⟨Z1108,Z4707,Z1108,Z1108⟩,⟨Z1957,(R Z5785 u106 106),Z1957,Z1957⟩,⟨(R Z2717 u124 124),(R Z6761 u111 111),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3778,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2079,Z5998,Z2079,Z2079⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7032 u46 46),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4079 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1476,Z5179,Z1476,Z1476⟩,⟨(R (R Z2291 u106 106) u124 124),Z6266,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z3010 57),(R Z7261 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z903,Z4374,Z903,Z903⟩,⟨Z1782,Z5679,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6538 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3352,(R Z7471 u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3642,Z7810,(R u68 Z172 68)⟩,⟨Z1127,(R (R Z4920 u15 15) u79 79),Z1127,Z1127⟩,⟨Z1982,(R Z5808 u124 124),Z1982,Z1982⟩,⟨(R u117 Z2742 117),(R Z6825 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3826,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,(R (R Z5029 u15 15) u79 79),Z1331,Z1331⟩,⟨(R Z2131 u106 106),(R Z6062 u30 30),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u128 Z2903 128),(R Z7085 u30 30),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4097 u15 15) u79 79),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5379 u106 106) u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2345 u111 111),Z6330,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7339 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u91 Z958 91),(R Z4515 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1822 4),Z5701,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2602,(R Z6588 u46 46),Z2602,Z2602⟩,⟨Z3422,(R Z7584 u46 46),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3430,(R Z7639 u46 46),(R u1 Z7 1)⟩,⟨(R u4 Z978 4),Z4538,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),(R Z5710 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2610,(R Z6614 u46 46),Z2610,Z2610⟩⟩,⟨⟨(R u1 Z180 1),Z3651,(R Z7824 u111 111),(R u1 Z180 1)⟩,⟨(R u87 Z1160 87),(R (R Z4943 u15 15) u79 79),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2004,(R Z5815 u124 124),Z2004,Z2004⟩,⟨(R u117 Z2748 117),(R Z6842 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3831,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,(R (R Z5034 u15 15) u79 79),Z1336,Z1336⟩,⟨(R Z2158 u46 46),(R Z6086 u46 46),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2917 57),(R Z7115 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4104 u15 15) u79 79),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u91 (R u87 Z1590 87) 91),(R Z5387 u124 124),(R u91 (R u87 Z1590 87) 91),(R u91 (R u87 Z1590 87) 91)⟩,⟨Z2382,Z6350,Z2382,Z2382⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7358 u30 30) u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R Z7674 u46 46),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),Z4604,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,(R Z5740 u124 124),Z1871,Z1871⟩,⟨Z2661,(R Z6674 u46 46),Z2661,Z2661⟩⟩,⟨⟨(R u14 Z242 14),Z3712,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1182,(R (R Z4974 u15 15) u79 79),Z1182,Z1182⟩,⟨Z2038,(R Z5844 u124 124),Z2038,Z2038⟩,⟨(R u117 Z2780 117),(R (R Z6878 u46 46) u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3868,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1384 91),(R (R (R Z5051 u15 15) u79 79) u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2224,Z6150,Z2224,Z2224⟩,⟨(R u121 Z2938 121),(R Z7154 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4142,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u65 Z1689 65),Z5414,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2422,Z6422,Z2422,Z2422⟩,⟨(R Z3232 u64 64),(R Z7424 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3569,Z7725,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,Z4659,Z1076,Z1076⟩,⟨(R u117 Z1917 117),(R (R Z5771 u106 106) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2691,(R Z6727 u46 46),Z2691,Z2691⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3753,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u57 Z1253 57),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2065,(R Z5870 u124 124),Z2065,Z2065⟩,⟨(R u53 Z2818 53),Z6980,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3955,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1422 91),(R (R Z5154 u106 106) u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2258,(R Z6218 u46 46),Z2258,Z2258⟩,⟨(R u57 Z2954 57),(R Z7228 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z882,Z4266,Z882,Z882⟩,⟨Z1736,(R Z5585 u124 124),Z1736,Z1736⟩,⟨(R u128 Z2494 128),(R Z6480 u46 46),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨(R u128 (R (R Z3316 u96 96) u124 124) 128),(R (R Z7450 u30 30) u111 111),(R u128 (R (R Z3316 u96 96) u124 124) 128),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3618,(R Z7761 u30 30),(R u68 Z161 68)⟩,⟨Z1116,(R (R Z4909 u15 15) u79 79),Z1116,Z1116⟩,⟨Z1966,(R Z5793 u124 124),Z1966,Z1966⟩,⟨(R u53 Z2726 53),Z6781,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3786,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1310 u30 30),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u57 Z2086 57),(R Z6016 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2880 u64 64),Z7048,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1495,Z5189,Z1495,Z1495⟩,⟨Z2310,(R Z6282 u111 111),Z2310,Z2310⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7280 u111 111),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z914,(R Z4410 u124 124),Z914,Z914⟩,⟨Z1796,Z5687,Z1796,Z1796⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6550 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,(R Z7480 u111 111),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3456,(R Z7644 u30 30),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R Z4561 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),Z5719,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2634,Z6630,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z202 65),Z3675,Z7835,(R u65 Z202 65)⟩,⟨(R u87 Z1166 87),(R (R Z4947 u15 15) u79 79),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2013,(R Z5825 u124 124),Z2013,Z2013⟩,⟨(R u117 Z2752 117),(R Z6846 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3837,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1340,(R (R Z5038 u15 15) u79 79),Z1340,Z1340⟩,⟨(R Z2162 u46 46),Z6102,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2922 57),Z7126,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R Z4110 u15 15) u79 79) u124 124),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R u32 Z1611 32),Z5396,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6370,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7373 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3528,(R Z7683 u46 46),Z35⟩,⟨(R u53 Z1041 53),Z4618,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1881 53),Z5746,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2668,Z6684,Z2668,Z2668⟩⟩,⟨⟨Z257,Z3719,Z257,Z257⟩,⟨(R u32 Z1202 32),(R (R Z4978 u15 15) u79 79),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2046,(R Z5854 u124 124),Z2046,Z2046⟩,⟨(R u117 Z2784 117),(R Z6913 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z493,Z3876,Z493,Z493⟩,⟨(R u91 Z1388 91),(R (R (R Z5055 u15 15) u79 79) u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2236 u111 111),Z6162,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2942 121),(R (R Z7167 u46 46) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4158,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),(R (R Z5548 u106 106) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,(R Z6438 u111 111),Z2454,Z2454⟩,⟨Z3237,(R Z7431 u111 111),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3587,(R Z7743 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1097 u30 30),(R Z4682 u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1937,(R Z5775 u106 106),Z1937,Z1937⟩,⟨Z2696,(R Z6738 u30 30),Z2696,Z2696⟩⟩,⟨⟨Z334,Z3758,Z334,Z334⟩,⟨(R u121 Z1268 121),(R (R Z5006 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2070,Z5966,Z2070,Z2070⟩,⟨(R u117 Z2835 117),(R Z7012 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4058 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1461,Z5163,Z1461,Z1461⟩,⟨Z2266,Z6234,Z2266,Z2266⟩,⟨(R u121 Z2979 121),Z7243,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z890,Z4290,Z890,Z890⟩,⟨Z1750,(R Z5666 u106 106),Z1750,Z1750⟩,⟨Z2498,Z6498,Z2498,Z2498⟩,⟨Z3327,(R Z7458 u111 111),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3625,(R Z7783 u46 46),(R u68 Z165 68)⟩,⟨Z1120,(R (R Z4913 u15 15) u79 79),Z1120,Z1120⟩,⟨Z1971,Z5798,Z1971,Z1971⟩,⟨(R u53 Z2732 53),(R Z6789 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3799,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1319,(R (R Z5022 u15 15) u79 79),Z1319,Z1319⟩,⟨(R u57 Z2095 57),Z6034,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2890 128),(R Z7064 u46 46),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z599,(R (R Z4088 u15 15) u79 79),Z599,Z599⟩,⟨Z1499,Z5356,Z1499,Z1499⟩,⟨Z2321,Z6302,Z2321,Z2321⟩,⟨Z3062,(R Z7297 u30 30),Z3062,Z3062⟩⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z4494,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z1805,Z5693,Z1805,Z1805⟩,⟨Z2582,(R (R Z6556 u30 30) u46 46),Z2582,Z2582⟩,⟨Z3386,(R Z7508 u46 46),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R (R Z7648 u30 30) u46 46),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R Z4570 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),Z5724,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2639,Z6646,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z212 65),Z3690,(R Z7844 u46 46),(R u65 Z212 65)⟩,⟨(R u87 Z1174 87),(R (R Z4951 u15 15) u79 79),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R Z2025 u111 111),Z5831,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2756 53),Z6858,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z440,Z3858,Z440,Z440⟩,⟨(R u91 Z1373 91),(R (R Z5043 u15 15) u79 79),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2198,Z6118,Z2198,Z2198⟩,⟨(R u121 Z2930 121),(R (R Z7133 u30 30) u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R (R Z4114 u15 15) u79 79),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5403,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2404,(R Z6388 u46 46),Z2404,Z2404⟩,⟨(R u128 Z3196 128),(R (R Z7392 u46 46) u111 111),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3534,(R Z7695 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),Z4632,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1900 117),(R Z5756 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2677,(R Z6702 u111 111),Z2677,Z2677⟩⟩,⟨⟨(R Z275 u78 78),Z3730,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u87 Z1212 87),(R (R Z4994 u15 15) u79 79),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2053,Z5859,Z2053,Z2053⟩,⟨(R u117 Z2788 117),Z6935,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z3880,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 Z1392 91),Z5108,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2240 u111 111),(R Z6194 u30 30),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2946,Z7191,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z845 65),Z4174,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1717,Z5567,Z1717,Z1717⟩,⟨Z2472,(R Z6456 u30 30),Z2472,Z2472⟩,⟨(R u128 Z3292 128),(R Z7440 u46 46),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3594,(R Z7749 u30 30),(R u4 Z152 4)⟩,⟨(R Z1102 u30 30),Z4694,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1950 u46 46),(R (R Z5780 u106 106) u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2714 u124 124),(R Z6745 u111 111),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3763,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5010 u15 15) u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2076,Z5982,Z2076,Z2076⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7027 u46 46),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4076 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1472 u30 30),Z5167,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2275,Z6250,Z2275,Z2275⟩,⟨(R u57 Z3000 57),(R Z7252 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z897,Z4309,Z897,Z897⟩,⟨(R Z1763 u106 106),Z5675,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2507,(R Z6520 u46 46),Z2507,Z2507⟩,⟨Z3339,Z7466,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3637,Z7803,(R u68 Z169 68)⟩,⟨Z1124,(R (R Z4917 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1975,(R Z5804 u124 124),Z1975,Z1975⟩,⟨(R u117 Z2738 117),(R Z6814 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3806,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1328,(R (R (R Z5026 u15 15) u79 79) u124 124),Z1328,Z1328⟩,⟨(R u121 Z2125 121),Z6050,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2899 128),(R Z7078 u46 46),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z645,(R (R Z4092 u15 15) u79 79),Z645,Z645⟩,⟨Z1544,Z5372,Z1544,Z1544⟩,⟨Z2339,Z6318,Z2339,Z2339⟩,⟨(R Z3075 u64 64),(R Z7316 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u91 (R u87 Z948 87) 91),Z4507,(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,⟨Z1815,Z5698,Z1815,Z1815⟩,⟨Z2599,(R Z6562 u30 30),Z2599,Z2599⟩,⟨Z3415,(R Z7562 u46 46),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R Z7656 u46 46),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),Z4593,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1862 68),Z5731,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2648,(R Z6660 u46 46),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z219 65),Z3696,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1178 87),(R (R Z4970 u15 15) u79 79),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2029 u111 111),Z5838,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2760 53),(R Z6870 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u14 Z459 14),Z3862,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u91 Z1377 91),(R (R Z5047 u15 15) u79 79),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2213,(R Z6132 u30 30),Z2213,Z2213⟩,⟨(R u121 Z2934 121),(R Z7141 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4119 u15 15) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1659,Z5408,Z1659,Z1659⟩,⟨Z2412,Z6406,Z2412,Z2412⟩,⟨(R u128 Z3200 128),(R Z7407 u46 46),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3563,(R Z7708 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4640 u124 124),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u117 Z1909 117),(R (R Z5765 u106 106) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2681,Z6723,Z2681,Z2681⟩⟩,⟨⟨(R Z280 u78 78),Z3737,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1224,(R (R Z4998 u15 15) u79 79),Z1224,Z1224⟩,⟨Z2058,Z5865,Z2058,Z2058⟩,⟨(R u53 Z2807 53),(R Z6955 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3884,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1409,Z5137,Z1409,Z1409⟩,⟨Z2245,Z6206,Z2245,Z2245⟩,⟨(R u57 Z2950 57),(R Z7198 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z871,Z4186,Z871,Z871⟩,⟨Z1726,Z5576,Z1726,Z1726⟩,⟨(R (R Z2480 u46 46) u64 64),Z6470,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R u128 (R (R Z3312 u96 96) u124 124) 128),(R Z7445 u30 30),(R u128 (R (R Z3312 u96 96) u124 124) 128),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3614,(R (R Z7756 u30 30) u111 111),(R u4 Z156 4)⟩,⟨Z1110,Z4718,Z1110,Z1110⟩,⟨Z1961,(R (R Z5786 u106 106) u124 124),Z1961,Z1961⟩,⟨(R Z2718 u124 124),(R Z6769 u30 30),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z351 4),Z3780,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1288,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1288,Z1288⟩,⟨Z2080,Z6002,Z2080,Z2080⟩,⟨Z2859,Z7038,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4080 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1479,Z5182,Z1479,Z1479⟩,⟨(R (R Z2292 u106 106) u124 124),Z6270,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3011 57),(R Z7262 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z905,Z4378,Z905,Z905⟩,⟨Z1787,Z5680,Z1787,Z1787⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6542 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3353,(R Z7475 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3644,(R (R Z7812 u46 46) u111 111),(R u68 Z173 68)⟩,⟨Z1128,(R (R Z4938 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1984,Z5809,Z1984,Z1984⟩,⟨(R u117 Z2743 117),(R Z6826 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z402 1),Z3827,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1332,(R (R Z5030 u15 15) u79 79),Z1332,Z1332⟩,⟨Z2138,Z6070,Z2138,Z2138⟩,⟨Z2904,(R Z7091 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4098 u15 15) u79 79),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R Z1551 u78 78),(R Z5381 u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2346,(R Z6334 u46 46),Z2346,Z2346⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7343 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u91 (R u87 Z961 87) 91),Z4520,(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨(R u4 Z1825 4),(R Z5702 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2606,Z6602,Z2606,Z2606⟩,⟨Z3424,(R Z7609 u111 111),Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35958 ok35958)
