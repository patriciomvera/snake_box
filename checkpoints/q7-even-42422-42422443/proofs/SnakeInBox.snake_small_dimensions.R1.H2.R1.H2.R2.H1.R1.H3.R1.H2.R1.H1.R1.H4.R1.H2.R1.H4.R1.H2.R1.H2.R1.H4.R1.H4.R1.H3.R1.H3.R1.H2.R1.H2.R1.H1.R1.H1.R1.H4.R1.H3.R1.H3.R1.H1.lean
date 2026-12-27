import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s31385 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3408175) (lf 548869) (lf 548869)) (node (lf 819747502366670982) (lf 1144040758250029158) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7896134315035445444742) (lf 1022435872064864268) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 6936768489915630878746) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 925745) (lf 125358956118106) (lf 925745) (lf 925745)) (node (lf 8117504253868195217548) (lf 846766896543399972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484325) (lf 8117423167627042734118) (lf 16980484325) (lf 16980484325))) (node (node (lf 3422773267) (lf 12483354682) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091751) (lf 8855256909476329340980) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531272257321074708) (lf 1022438074846249028) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 16443547829) (lf 1153049060572987452) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698373275) (lf 981884783251111990) (lf 14698373275) (lf 14698373275)) (node (lf 16980091061) (lf 9298140900131284402234) (lf 16980091061) (lf 16980091061)) (node (lf 14698602703) (lf 8117360104038119899150) (lf 14698602703) (lf 14698602703)) (lf 141304291885296))) (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 102266661453876) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 140752723230734) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404841) (lf 1153018272367902752) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476885643) (lf 3391851) (lf 11476885643) (lf 11476885643)) (node (lf 3959873587) (lf 837768490630152236) (lf 3959873587) (lf 3959873587)) (node (lf 14027448519) (lf 846773493613166640) (lf 14027448519) (lf 14027448519)) (node (lf 17114718439) (lf 8117414165925346115632) (lf 17114718439) (lf 17114718439))) (node (node (lf 12147957909) (lf 16912539772) (lf 12147957909) (lf 12147957909)) (node (lf 3825655861) (lf 9298086853637220974644) (lf 3825655861) (lf 3825655861)) (node (lf 14430134471) (lf 140752723837016) (lf 14430134471) (lf 14430134471)) (node (lf 16577781975) (lf 1153035867104346182) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832378005) (lf 1080966172666970119) (lf 14832378005) (lf 14832378005)) (node (lf 17047216314) (lf 8855464088253328293964) (lf 17047216314) (lf 17047216314)) (node (lf 14832836769) (lf 7305631310497920057364) (lf 14832836769) (lf 14832836769)) (lf 3293449))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (node (lf 12550758563) (lf 138550679928886) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 1022424877619511318) (lf 13893214411) (lf 13893214411)) (node (lf 909355) (lf 1153040262600785952) (lf 909355) (lf 909355))) (node (node (lf 79174434898054) (lf 3539315) (lf 79174434898054) (lf 79174434898054)) (node (lf 29140480991253) (lf 1144016568389681196) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948559) (lf 1022420481854636088) (lf 16174948559) (lf 16174948559)) (node (lf 132507057660081) (lf 8560280138883256778800) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1677910037) (lf 131950321729580) (lf 1677910037) (lf 1677910037)) (node (lf 101717040758936) (lf 8855274924974350483510) (lf 101717040758936) (lf 101717040758936)) (node (lf 51133398278171) (lf 6936768482219049484300) (lf 51133398278171) (lf 51133398278171)) (lf 2056411)) (node (node (lf 1319065) (lf 963883579015348302) (lf 1319065) (lf 1319065)) (node (lf 4765294659) (lf 9372081009808703979598) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 1153024868632461332) (lf 1859747) (lf 1859747)) (lf 3293461))) (node (node (node (lf 79791760605869320014184452) (lf 3424597) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288686607) (lf 131955086458956) (lf 3288686607) (lf 3288686607)) (node (lf 44535388872717) (lf 1022407286104293408) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 1153024869706203172) (lf 1663147) (lf 1663147))) (node (node (lf 10805715087) (lf 3539325) (lf 10805715087) (lf 10805715087)) (node (lf 134702859460773) (lf 1144031961552699436) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134467) (lf 972880880249536572) (lf 14430134467) (lf 14430134467)) (node (lf 13651140118577370775602) (lf 1153030368606601272) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14563877013) (lf 1026919680013271092) (lf 14563877013) (lf 14563877013)) (node (lf 9224218816401005428890) (lf 7896125300132025040954) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832853197) (lf 7305586271203111387150) (lf 14832853197) (lf 14832853197)) (lf 9335178535360133824700)) (node (node (lf 88253503491431971867082756) (lf 1144031961552699399) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 9298194966416557129828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 7674674279463350894614) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195173)))) (node (node (node (node (lf 155659) (lf 3277107) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 12214255660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486466157489704943750) (lf 1022405085873045518) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584161895) (lf 1153022670011826202) (lf 7584161895) (lf 7584161895))) (node (node (lf 5033271307) (lf 3424613) (lf 5033271307) (lf 5033271307)) (node (lf 7583703085) (lf 139652607492186) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898083468) (lf 1022431475628900388) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211047) (lf 1153040263003439142) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 13825531982) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 8043618184630142189620) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104419557713788998) (lf 1022435875957178438) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 974951) (lf 8117540274411494113342) (lf 974951) (lf 974951))) (node (node (lf 10805797013) (lf 1080963975053443126) (lf 10805797013) (lf 10805797013)) (node (lf 516155) (lf 9372026955618059157562) (lf 516155) (lf 516155)) (node (lf 1810649) (lf 1153022669206519822) (lf 1810649) (lf 1810649)) (lf 3227907))) (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 125356405981236) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 1022405086275698708) (lf 14027399365) (lf 14027399365)) (node (lf 1080992019110461608) (lf 1153022670414479392) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 42334217707533) (lf 3539307) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282405043) (lf 1026919677798285356) (lf 12282405043) (lf 12282405043)) (node (lf 16040714439) (lf 855780692867924016) (lf 16040714439) (lf 16040714439)) (node (lf 62129454063665) (lf 7969849220534656024624) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256777027746147745798) (lf 98964972404780) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 466999) (lf 9371909858729212428340) (lf 466999) (lf 466999)) (node (lf 14430036119) (lf 140754334482524) (lf 14430036119) (lf 14430036119)) (node (lf 7986815033) (lf 8117540284307098763344) (lf 7986815033) (lf 7986815033))) (node (node (lf 12684796045) (lf 927853682484691020) (lf 12684796045) (lf 12684796045)) (node (lf 4228325425) (lf 9371981929517390020684) (lf 4228325425) (lf 4228325425)) (node (lf 17248755921) (lf 7231862348601457147924) (lf 17248755921) (lf 17248755921)) (lf 3244301))) (node (node (node (lf 581639) (lf 3457357) (lf 581639) (lf 581639)) (node (lf 33538124898341) (lf 117660227125306) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698537163) (lf 1044959918186889238) (lf 14698537163) (lf 14698537163)) (node (lf 614443) (lf 6789194542823244169252) (lf 614443) (lf 614443))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 1080976068271767596) (lf 33538661720085) (lf 33538661720085)) (node (lf 16174948557) (lf 990893079735795768) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107210014928) (lf 8117414170323392626744) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2214797333) (lf 138547391594540) (lf 2214797333) (lf 2214797333)) (node (lf 34638576115739) (lf 8412634131997808754742) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696388745191309338) (lf 1153022669072302092) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1711436586065690684)) (node (node (lf 2885984291) (lf 1026933973798649934) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 8486529212276024311894) (lf 13624729795) (lf 13624729795)) (node (lf 13134568226422340206628) (lf 8117504222524730900500) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3227927))) (node (node (node (lf 1646727) (lf 3408215) (lf 1646727) (lf 1646727)) (node (lf 2886000655) (lf 119860592590926) (lf 2886000655) (lf 2886000655)) (node (lf 100344827939109294114947140) (lf 1022418281220735008) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389533805) (lf 1153035864822644772) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456909) (lf 3441023) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759972) (lf 1135026961187029036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 981902380672499858) (lf 1044938474623098940) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007251) (lf 1153042463234687032) (lf 2007251) (lf 2007251))) (node (node (lf 7969822190145161576596) (lf 1080962874132037639) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094124077) (lf 9371864826031473524794) (lf 4094124077) (lf 4094124077)) (node (lf 14832853197) (lf 6493974567954688507918) (lf 14832853197) (lf 14832853197)) (lf 1720444884832141374)) (node (node (lf 125906229436579) (lf 1135026961925505114) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 9298240003512342544486) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 1153022669743390742) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326245)))) (node (node (node (node (lf 548899) (lf 3473717) (lf 548899) (lf 548899)) (node (lf 3825541159) (lf 14362001452) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 1022418280012775438) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227497) (lf 1153035864151556122) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2885902347) (lf 3359079) (lf 2885902347) (lf 2885902347)) (node (lf 16107577512) (lf 139653278580836) (lf 16107577512) (lf 16107577512)) (node (lf 43435743043599) (lf 1022413883576811558) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735143) (lf 8117396151526836600880) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 14630838362) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 8412634130898297126964) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384979) (lf 1022435876628267088) (lf 14564384979) (lf 14564384979)) (node (lf 8523800663) (lf 7674737355146901635140) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094669) (lf 1144014369970962486) (lf 10403094669) (lf 10403094669)) (node (lf 1040447) (lf 8043744298613848326220) (lf 1040447) (lf 1040447)) (node (lf 1777873) (lf 1153025967741452302) (lf 1777873) (lf 1777873)) (lf 3482023))) (node (node (node (lf 106501) (lf 3195205) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 139650057355316) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 1022424877485293588) (lf 15638077641) (lf 15638077641)) (node (lf 1080992018976014504) (lf 7969849211738563002400) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9887797121270128132100) (lf 3441009) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12550856883) (lf 837769590141796396) (lf 12550856883) (lf 12550856883)) (node (lf 62127843434573) (lf 990888681689284656) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312604388730732592) (lf 8117450194722365145136) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 118209782161559) (lf 102263641554988) (lf 118209782161559) (lf 118209782161559)) (node (lf 466985) (lf 9371927873127721943092) (lf 466985) (lf 466985)) (node (lf 1777753) (lf 7674485122781442850828) (lf 1777753) (lf 1777753)) (node (lf 206716105588792) (lf 1153049061915164752) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 846764701211852940) (lf 981896874993221639) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4094107681) (lf 9371909873022863589454) (lf 4094107681) (lf 4094107681)) (node (lf 1153042465383121056) (lf 1153018271562596372) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 3162383))) (node (node (node (lf 1630343) (lf 3457359) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 131953878499386) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 1022418280818081818) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 8560081973902582349860) (lf 1941707) (lf 1941707))) (node (node (lf 5435957263) (lf 3187075) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740181) (lf 1026933971449659436) (lf 101716973740181) (lf 101716973740181)) (node (lf 8855378520966094717072) (lf 140749837393976) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445818464106941382832) (lf 7674701319752812838968) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5972959257) (lf 139646432804871) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550600218) (lf 9371873831031705026614) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14698569883) (lf 1153035863212032012) (lf 14698569883) (lf 14698569883)) (lf 141304224719069)) (node (node (lf 11476967587) (lf 1144027563506122759) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 8855464095949909688410) (lf 1613893) (lf 1613893)) (node (lf 134705812644037) (lf 1153049057888632852) (lf 134705812644037) (lf 134705812644037)) (lf 3244315))) (node (node (node (lf 1646725) (lf 3359067) (lf 1646725) (lf 1646725)) (node (lf 11142328842870677880846) (lf 138552290541646) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 112713566560397) (lf 1022425977802244128) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 6936768496512700645414) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027202705) (lf 8925839367) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424645268) (lf 1080990361923141676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241804357) (lf 140750105829436) (lf 6241804357) (lf 6241804357)) (node (lf 2023603) (lf 8117450201319434911804) (lf 2023603) (lf 2023603))) (node (node (lf 1270046982567772170) (lf 1144013269854748677) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 68723570860077) (lf 9298086856935755857978) (lf 68723570860077) (lf 68723570860077)) (node (lf 2072797) (lf 1153009475066789902) (lf 2072797) (lf 2072797)) (lf 17249067199)) (node (node (lf 1026919682161262724) (lf 1080989263955099748) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 56630687883331) (lf 1022395190134030348) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805324288167) (lf 1153029266813255702) (lf 135805324288167) (lf 135805324288167)) (lf 3309863)))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 16107044908) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 1022431474152505358) (lf 7047028805) (lf 7047028805)) (node (lf 7584161833) (lf 6936768493214165762080) (lf 7584161833) (lf 7584161833))) (node (node (lf 13624254603) (lf 3506535) (lf 13624254603) (lf 13624254603)) (node (lf 131953274978448) (lf 138554572243056) (lf 131953274978448) (lf 131953274978448)) (node (lf 12322920480632667160590) (lf 1022435873809694758) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 909391) (lf 7231970450385677025328) (lf 909391) (lf 909391))) (node (node (lf 3556974613) (lf 16107233392) (lf 3556974613) (lf 3556974613)) (node (lf 9076626847213796245654) (lf 9371864822732938641460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384919) (lf 140752723771472) (lf 14564384919) (lf 14564384919)) (node (lf 7986667575) (lf 1153035866970128452) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832328845) (lf 963872583764852794) (lf 14832328845) (lf 14832328845)) (node (lf 140200551866551) (lf 8412697194487219961932) (lf 140200551866551) (lf 140200551866551)) (node (lf 1712289) (lf 1153040261392826382) (lf 1712289) (lf 1712289)) (lf 3178761))) (node (node (node (lf 1155205) (lf 3342661) (lf 1155205) (lf 1155205)) (node (lf 3959791659) (lf 117659958689846) (lf 3959791659) (lf 3959791659)) (node (lf 6107537483) (lf 1044959918052671508) (lf 6107537483) (lf 6107537483)) (node (lf 893003) (lf 7969885240535582031904) (lf 893003) (lf 893003))) (node (node (lf 918813498284261508) (lf 3359091) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824083) (lf 963872580610506796) (lf 12550824083) (lf 12550824083)) (node (lf 12396716465226540187664) (lf 140752723509296) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507057856721) (lf 7969930285327948841008) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7896026202252887867526) (lf 119855693643820) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 833265998702641304) (lf 8855473082258443518004) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564384969) (lf 7674566187574735667212) (lf 14564384969) (lf 14564384969)) (node (lf 1007707) (lf 1153049062720471132) (lf 1007707) (lf 1007707))) (node (node (lf 990895282450497676) (lf 1144026463994478597) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1441185969646010400) (lf 9298185947122674466894) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 811043) (lf 8117396136133673811988) (lf 811043) (lf 811043)) (lf 3178773))) (node (node (node (lf 335889) (lf 3260753) (lf 335889) (lf 335889)) (node (lf 90671650296583557193433100) (lf 117661435084876) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 42336231399437) (lf 1022425977399590938) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958059) (lf 7674674287159932289060) (lf 1958059) (lf 1958059))) (node (node (lf 3288604689) (lf 3416479) (lf 3288604689) (lf 3288604689)) (node (lf 134702859493557) (lf 981902372551442476) (lf 134702859493557) (lf 134702859493557)) (node (lf 680003) (lf 891816086956720188) (lf 680003) (lf 680003)) (node (lf 974899) (lf 7969876246530466807864) (lf 974899) (lf 974899))) (node (node (lf 12416393367) (lf 837768495663366196) (lf 12416393367) (lf 12416393367)) (node (lf 105015911211163) (lf 9371972910223507357750) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369947) (lf 5903624714399380570126) (lf 8389369947) (lf 8389369947)) (lf 9445872513900345131228)) (node (node (lf 8338730055520019054755) (lf 1026938371845161046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 9371981937213971415130) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229124) (lf 1153012774138593302) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244321))) (node (node (node (lf 1384601) (lf 3490139) (lf 1384601) (lf 1384601)) (node (lf 7583703085) (lf 126458199326806) (lf 7583703085) (lf 7583703085)) (node (lf 121510062301325) (lf 1044959918857977888) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 8560118003799113007142) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422724115) (lf 1105964) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 1144046255204073516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973254165) (lf 140750239850558) (lf 5973254165) (lf 5973254165)) (node (lf 1728691) (lf 1153035866433257532) (lf 1728691) (lf 1728691))) (node (node (lf 12550627475) (lf 837769595174993974) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810925) (lf 9298122885732774887482) (lf 68723570810925) (lf 68723570810925)) (node (lf 2089179) (lf 1153012773601722382) (lf 2089179) (lf 2089179)) (lf 141304359002353)) (node (node (lf 6912663591) (lf 1080990363466727526) (lf 6912663591) (lf 6912663591)) (node (lf 98531217821732469624815622) (lf 846753702403866636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 1153035863883120662) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440941))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 90119) (lf 90119)) (node (lf 1035920284480454790) (lf 1135039056419192944) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486430125394151096454) (lf 1022438071088152588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 7010555466210603302938) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 7583703057) (lf 126458467762266) (lf 7583703057) (lf 7583703057)) (node (lf 8707800064226900869260) (lf 1022420480512458788) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 1153025969352065062) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 13691314252) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 9371765743541136310324) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531274456344330260) (lf 1044959921273897028) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 138554908639412) (lf 1153029269497610302) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 120409073868947) (lf 1026920779524898870) (lf 120409073868947) (lf 120409073868947)) (node (lf 138551150198964) (lf 8855464078357723643962) (lf 138551150198964) (lf 138551150198964)) (node (lf 17114554583) (lf 1153018271159943182) (lf 17114554583) (lf 17114554583)) (lf 3162371))) (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 112162266251316) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 140754333843470) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388489) (lf 7305739403486046912544) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624369291) (lf 3441003) (lf 13624369291) (lf 13624369291)) (node (lf 3959840803) (lf 918833285130780716) (lf 3959840803) (lf 3959840803)) (node (lf 131405666967751) (lf 1022420481317765168) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911055) (lf 8560136023695180660784) (lf 16040911055) (lf 16040911055))) (node (node (lf 810731505810817156) (lf 17046741118) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772813353) (lf 9371873829932193398836) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430134423) (lf 1044959922884509788) (lf 14430134423) (lf 14430134423)) (node (lf 16577781943) (lf 1153040265150922822) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684894349) (lf 1135009369605242938) (lf 12684894349) (lf 12684894349)) (node (lf 17047216310) (lf 9371972922318135263308) (lf 17047216310) (lf 17047216310)) (node (lf 17248788689) (lf 7674566191972782178324) (lf 17248788689) (lf 17248788689)) (lf 3326217))) (node (node (node (lf 122887) (lf 3293511) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 139650191573046) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 1022431474689376278) (lf 13758980291) (lf 13758980291)) (node (lf 811083) (lf 1153042461624074272) (lf 811083) (lf 811083))) (node (node (lf 927820697673220230) (lf 3252619) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33538930286629) (lf 963882476215304236) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178595473) (lf 1022424879901212728) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419314353) (lf 1153042462697816112) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2214797335) (lf 131948911886343) (lf 2214797335) (lf 2214797335)) (node (lf 101716906541208) (lf 9371783759039157452854) (lf 101716906541208) (lf 101716906541208)) (node (lf 51133398212635) (lf 7231916387398939181068) (lf 51133398212635) (lf 51133398212635)) (lf 2056379)) (node (node (lf 1319057) (lf 981897974504865797) (lf 1319057) (lf 1319057)) (node (lf 13356277955) (lf 8412697199984778100822) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1153025968144105492) (lf 1876069) (lf 1876069)) (lf 3326229))) (node (node (node (lf 1187975) (lf 3473749) (lf 1187975) (lf 1187975)) (node (lf 4228259879) (lf 138552156323916) (lf 4228259879) (lf 4228259879)) (node (lf 51132727140365) (lf 1022408385615937568) (lf 51132727140365) (lf 51132727140365)) (node (lf 9224444023323630321834) (lf 1153025969217847332) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456911) (lf 3359103) (lf 11879456911) (lf 11879456911)) (node (lf 134702859460757) (lf 1026940568519524396) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 1022435875286089788) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 1153035866164822072) (lf 2023669) (lf 2023669))) (node (node (lf 12416458905) (lf 1035926879402246196) (lf 12416458905) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 8043699252721969889338) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353243) (lf 7969669057857863204878) (lf 16980353243) (lf 16980353243)) (lf 2089087)) (node (node (lf 88255274378863047984037892) (lf 1144031962157006934) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 9371981942711529554020) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 7969822184643240591382) (lf 1892455) (lf 1892455)) (lf 3227941)))) (node (node (node (node (lf 286731) (lf 3375413) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 12482723884) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1022407284896333838) (lf 1646665) (lf 1646665)) (node (lf 7047274569) (lf 8117414153830718210074) (lf 7047274569) (lf 7047274569))) (node (node (lf 1812062219) (lf 3457381) (lf 1812062219) (lf 1812062219)) (node (lf 62125695672337) (lf 126459138850916) (lf 62125695672337) (lf 62125695672337)) (node (lf 1695823) (lf 1022438072698765348) (lf 1695823) (lf 1695823)) (node (lf 8523751535) (lf 6936804530807277813808) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403111059) (lf 14362402902) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669463) (lf 8412553066105004310580) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104419557713788950) (lf 1022438074980466758) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 974935) (lf 1153040264614051902) (lf 974935) (lf 974935))) (node (node (lf 10805797005) (lf 1080963975187660854) (lf 10805797005) (lf 10805797005)) (node (lf 8523341883) (lf 9372080998813587701818) (lf 8523341883) (lf 8523341883)) (node (lf 1810641) (lf 8117414147233648443406) (lf 1810641) (lf 1810641)) (lf 3260675))) (node (node (node (lf 1597603) (lf 3522881) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 126455917625396) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 1022407285298987028) (lf 14564270277) (lf 14564270277)) (node (lf 8855486620552901755048) (lf 1153024869437767712) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887652990688889487364) (lf 3285391) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550840499) (lf 1035926877187244076) (lf 12550840499) (lf 12550840499)) (node (lf 13893165199) (lf 1022424879364341808) (lf 13893165199) (lf 13893165199)) (node (lf 13577312605488510992464) (lf 8117423173124600873008) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 84023517546404981246148614) (lf 98965106622508) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655849) (lf 8412697181293080428596) (lf 3825655849) (lf 3825655849)) (node (lf 16577650839) (lf 140753059471464) (lf 16577650839) (lf 16577650839)) (node (lf 7047159865) (lf 1153040265822011472) (lf 7047159865) (lf 7047159865))) (node (node (lf 14832279693) (lf 963882479503720524) (lf 14832279693) (lf 14832279693)) (node (lf 4228325409) (lf 9298239989218691383372) (lf 4228325409) (lf 4228325409)) (node (lf 14564335777) (lf 7674584206371291693076) (lf 14564335777) (lf 14564335777)) (lf 3260685))) (node (node (node (lf 1171591) (lf 3490125) (lf 1171591) (lf 1171591)) (node (lf 24741897609229) (lf 119859250413626) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 1022405086678351898) (lf 14698504387) (lf 14698504387)) (node (lf 109412288176133264657432618) (lf 6936768495413189017636) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1140973581) (lf 3449251) (lf 1140973581) (lf 1140973581)) (node (lf 11363464596172608782372) (lf 1135019264605519916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 132505178579089) (lf 1022438074040942648) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818464107210014896) (lf 8560136028093227171896) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3825410069) (lf 138547525812268) (lf 3825410069) (lf 3825410069)) (node (lf 32439015923739) (lf 8855355989767643299894) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584816600607743361050) (lf 1153024868095590412) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1711436586065559612)) (node (node (lf 3422855203) (lf 1035941173053407310) (lf 3422855203) (lf 3422855203)) (node (lf 14161600707) (lf 9371972927815693402198) (lf 14161600707) (lf 14161600707)) (node (lf 13134550210374361710628) (lf 1153035863748902932) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3277079))) (node (node (node (lf 1187973) (lf 3424599) (lf 1187973) (lf 1187973)) (node (lf 4228177935) (lf 125358150811726) (lf 4228177935) (lf 4228177935)) (node (lf 100344827939107644646129676) (lf 846764697520144416) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194637) (lf 1153040262869221412) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940557) (lf 3473791) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759956) (lf 1144034160575987756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241853523) (lf 1044959920737026108) (lf 6241853523) (lf 6241853523)) (node (lf 2007219) (lf 1153049060304551992) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 1080962875676033076) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 8043708259921224646714) (lf 8389107771) (lf 8389107771)) (node (lf 16980353243) (lf 6789122473134578204686) (lf 16980353243) (lf 16980353243)) (lf 1720444884832075838)) (node (node (lf 810740302977712260) (lf 1144034161180262490) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 47834058006599) (lf 9372026979807314968678) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563297027211302) (lf 1153024868766679062) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162407)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 14630469676) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 846754801915494414) (lf 7047028807) (lf 7047028807)) (node (lf 7047258185) (lf 1153049058291286042) (lf 7047258185) (lf 7047258185))) (node (node (lf 9597722763) (lf 3408231) (lf 9597722763) (lf 9597722763)) (node (lf 131953274978448) (lf 131956831289446) (lf 131953274978448) (lf 131953274978448)) (node (lf 12322920481182758551622) (lf 846767996055027750) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449927759) (lf 8560118009296671146032) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 15301910628) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 8486421107193269551156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 990906273875329104) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800631) (lf 8560181070686570725444) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684845205) (lf 918836587491065914) (lf 12684845205) (lf 12684845205)) (node (lf 69823216705591) (lf 8486466156383682871372) (lf 69823216705591) (lf 69823216705591)) (node (lf 2105561) (lf 1153029266276384782) (lf 2105561) (lf 2105561)) (lf 3514795))) (node (node (node (lf 172037) (lf 3227973) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 102266795671606) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 1022431474555158548) (lf 15638143177) (lf 15638143177)) (node (lf 909421) (lf 8117423164328507850784) (lf 909421) (lf 909421))) (node (node (lf 9887797121270329483268) (lf 3457393) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12282388643) (lf 981884780365135916) (lf 12282388643) (lf 12282388643)) (node (lf 62127843434513) (lf 1022438073504071728) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192074417) (lf 1153029268558086192) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118209782145171) (lf 112159112134700) (lf 118209782145171) (lf 118209782145171)) (node (lf 466969) (lf 8486529193584326639668) (lf 466969) (lf 466969)) (node (lf 729175) (lf 1152999579327774732) (lf 729175) (lf 729175)) (node (lf 206715166064696) (lf 8560280160873489334360) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 990879889287708812) (lf 1026932871938015239) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4094042145) (lf 8486484171881704013902) (lf 4094042145) (lf 4094042145)) (node (lf 827491) (lf 7231952420594004721684) (lf 827491) (lf 827491)) (lf 3211535))) (node (node (node (lf 204807) (lf 3178833) (lf 204807) (lf 204807)) (node (lf 33538124849165) (lf 138550948364346) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921925) (lf 846761398985261082) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941675) (lf 1153018272636338212) (lf 1941675) (lf 1941675))) (node (node (lf 2214731789) (lf 3219847) (lf 2214731789) (lf 2214731789)) (node (lf 99517816152213) (lf 1035941170838618156) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 855787289937690684) (lf 1728595) (lf 1728595)) (node (lf 9445818463007429755056) (lf 7969849224932702535736) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5973155865) (lf 139647037456428) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124557991190806554) (lf 9298122883533751631926) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224362949183415074970) (lf 1153040261258608652) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 141304224719037)) (node (node (lf 12013838499) (lf 1144027564110495822) (lf 12013838499) (lf 12013838499)) (node (lf 6778560579) (lf 9298185953719744233562) (lf 6778560579) (lf 6778560579)) (node (lf 134705812644005) (lf 7305631311597431685142) (lf 134705812644005) (lf 134705812644005)) (lf 3277083))) (node (node (node (lf 1253521) (lf 3391835) (lf 1253521) (lf 1253521)) (node (lf 11142328850567661961230) (lf 139651802185806) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 121510062301381) (lf 1022431475360464928) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693613) (lf 8117360117232259432486) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 131950455947269) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1135033558256893996) (lf 1499191) (lf 1499191)) (node (lf 6241804309) (lf 140754334220348) (lf 6241804309) (lf 6241804309)) (node (lf 2056419) (lf 1153029269363392572) (lf 2056419) (lf 2056419))) (node (node (lf 1270064574753816586) (lf 1144013270325116980) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4094074925) (lf 9371873833230728282170) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 1153011674090078222) (lf 16980353229) (lf 16980353229)) (lf 17114783935)) (node (node (lf 1026919682362613892) (lf 1135032459349426276) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 56630687948871) (lf 1022398488668962828) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 7969885235038023893014) (lf 128108608413863) (lf 128108608413863)) (lf 3326247)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 16912449580) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 1022435872199081998) (lf 5973352521) (lf 5973352521)) (node (lf 108807456308923179341512744) (lf 7674638256163890004000) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403045515) (lf 3260777) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 139654083887216) (lf 1466419) (lf 1466419)) (node (lf 114912858300615) (lf 1022438072832983078) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194343) (lf 7305757426680649449520) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182836929063844724740) (lf 16912449541) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651826838) (lf 8412643138097551884340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 1022438076188426328) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783975) (lf 1153040265016705092) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832607387) (lf 1026922978548154426) (lf 14832607387) (lf 14832607387)) (node (lf 12819316918) (lf 9298140910026889052236) (lf 12819316918) (lf 12819316918)) (node (lf 2105505) (lf 1153042460416114702) (lf 2105505) (lf 2105505)) (lf 3211529))) (node (node (node (lf 1220741) (lf 3162439) (lf 1220741) (lf 1220741)) (node (lf 483371) (lf 119858981978166) (lf 483371) (lf 483371)) (node (lf 6107553867) (lf 140752723279892) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 1153030366995988512) (lf 892971) (lf 892971))) (node (node (lf 1171471) (lf 3391859) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 981886979388424236) (lf 1482805) (lf 1482805)) (node (lf 12396716465226405969936) (lf 140749300523056) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057856689) (lf 1153035865627951152) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963870386017198214) (lf 125353251864620) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717040857256) (lf 9371981916323250487348) (lf 101717040857256) (lf 101717040857256)) (node (lf 14564384921) (lf 1153009474932572172) (lf 14564384921) (lf 14564384921)) (lf 1007675)) (node (node (lf 990895282853150860) (lf 1144026464464650316) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1441185969645944864) (lf 9298194954321929224270) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1876195) (lf 8560117993903508357140) (lf 1876195) (lf 1876195)) (lf 3195157))) (node (node (node (lf 335897) (lf 3342673) (lf 335897) (lf 335897)) (node (lf 90673421238059478307651620) (lf 119860458373196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132458688525) (lf 1022435873004388378) (lf 51132458688525) (lf 51132458688525)) (node (lf 1859787) (lf 8560118002699601379364) (lf 1859787) (lf 1859787))) (node (node (lf 5436088337) (lf 3441021) (lf 5436088337) (lf 5436088337)) (node (lf 101716973625493) (lf 1026938369496236076) (lf 101716973625493) (lf 101716973625493)) (node (lf 679955) (lf 1022425979681292348) (lf 679955) (lf 679955)) (node (lf 811091) (lf 8117450199120411656248) (lf 811091) (lf 811091))) (node (node (lf 14563877015) (lf 918833288956182580) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 8855473083357955145782) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605901) (lf 8117234003248553295886) (lf 68725718605901) (lf 68725718605901)) (lf 9445872513900345131196)) (node (node (lf 1351717) (lf 1035945571099918422) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 9372026973210245202010) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 6789194535126662774806) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277089))) (node (node (node (lf 1646745) (lf 3539291) (lf 1646745) (lf 1646745)) (node (lf 401449) (lf 131955757547606) (lf 401449) (lf 401449)) (node (lf 121509793800333) (lf 140752723378208) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177957) (lf 1153022670817132582) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812127763) (lf 12080685108) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855638) (lf 1144052852273938476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241689621) (lf 1022425980218163268) (lf 6241689621) (lf 6241689621)) (node (lf 9224480056518695862450) (lf 1153040264479834172) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698111123) (lf 918834388467810358) (lf 14698111123) (lf 14698111123)) (node (lf 12685107381) (lf 9371909862027747311674) (lf 12685107381) (lf 12685107381)) (node (lf 1761487) (lf 6936768483318561112078) (lf 1761487) (lf 1761487)) (lf 17249067261)) (node (node (lf 88859811120682653817520134) (lf 1135033558995271782) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848774) (lf 1022420478901846028) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394278) (lf 1153040261929697302) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457325))))) (node (node (node (node (node (lf 155655) (lf 3162419) (lf 155655) (lf 155655)) (node (lf 8486322021408760414342) (lf 1144052852877934716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 140752723214348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 1153018271965249562) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812045835) (lf 3375461) (lf 1812045835) (lf 1812045835)) (node (lf 62125695672361) (lf 131956025983066) (lf 62125695672361) (lf 62125695672361)) (node (lf 8707854109071898132620) (lf 1022424878559035428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 1153030367398641702) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403094675) (lf 13825064965) (lf 10403094675) (lf 10403094675)) (node (lf 135802505339063) (lf 7527109350565335220276) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 140752723673156) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1153030369009254462) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868939) (lf 1026920779659116598) (lf 120409073868939) (lf 120409073868939)) (node (lf 1564735) (lf 9298185936127558189114) (lf 1564735) (lf 1564735)) (node (lf 17114521807) (lf 7010591488410552565774) (lf 17114521807) (lf 17114521807)) (lf 3187075))) (node (node (node (lf 1597579) (lf 3375425) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 113261777895476) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 1022399588717477908) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388457) (lf 7674674284960909033504) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7453250302387237781643) (lf 3457387) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959840787) (lf 927840484519739436) (lf 3959840787) (lf 3959840787)) (node (lf 14027448463) (lf 846773495223779376) (lf 14027448463) (lf 14027448463)) (node (lf 1974385) (lf 1153024870511509552) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 17046683655) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 8043744285419708792884) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 140752253116508) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 1153042464174211142) (lf 16577650871) (lf 16577650871))) (node (node (lf 14832377997) (lf 1135009369739460666) (lf 14832377997) (lf 14832377997)) (node (lf 4228358201) (lf 8855473095452583051340) (lf 4228358201) (lf 4228358201)) (node (lf 14832771233) (lf 1153009475469443092) (lf 14832771233) (lf 14832771233)) (lf 3178765))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (node (lf 102266058326154) (lf 112162668904506) (lf 102266058326154) (lf 102266058326154)) (node (lf 14698520779) (lf 1022435872735952918) (lf 14698520779) (lf 14698520779)) (node (lf 811051) (lf 1153049058693939232) (lf 811051) (lf 811051))) (node (node (lf 113259362508934) (lf 3375481) (lf 113259362508934) (lf 113259362508934)) (node (lf 33538930286613) (lf 981896874993221676) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027432137) (lf 1022431476971077688) (lf 14027432137) (lf 14027432137)) (node (lf 132506789224625) (lf 1153049059767681072) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825410071) (lf 131950455947308) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 7896125297933001785398) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191374922) (lf 8117360102938608271372) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 2072701)) (node (node (lf 1335331) (lf 981897974504865799) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 9298140915524447191126) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 1153029266679037972) (lf 57731139018789) (lf 57731139018789)) (lf 3162391))) (node (node (node (lf 1253511) (lf 3490133) (lf 1253511) (lf 1253511)) (node (lf 3288653839) (lf 139651667968076) (lf 3288653839) (lf 3288653839)) (node (lf 51132458639373) (lf 792721501991600160) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 1153029267752779812) (lf 1941613) (lf 1941613))) (node (node (lf 14026940559) (lf 3383707) (lf 14026940559) (lf 14026940559)) (node (lf 134702322458773) (lf 1035947767908483116) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569923) (lf 990895278759051324) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 8117540271112959230008) (lf 2056437) (lf 2056437))) (node (node (lf 14563942553) (lf 1080962874132037637) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 8412634134196832010298) (lf 1548349) (lf 1548349)) (node (lf 1810651) (lf 1153003977508569102) (lf 1810651) (lf 1810651)) (lf 1720444884832141422)) (node (node (lf 88255274414891845003001860) (lf 1035947770123173978) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878448541828) (lf 9298240002412830916708) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273252903) (lf 8117396137233185439766) (lf 57731273252903) (lf 57731273252903)) (lf 3260709)))) (node (node (node (node (lf 548875) (lf 3391797) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 13690830892) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 1022408384407977998) (lf 4899528773) (lf 4899528773)) (node (lf 7047274537) (lf 1153024869035114522) (lf 7047274537) (lf 7047274537))) (node (node (lf 2885804043) (lf 3506533) (lf 2885804043) (lf 2885804043)) (node (lf 7583703057) (lf 131956697071716) (lf 7583703057) (lf 7583703057)) (node (lf 44535523139599) (lf 1044959919126413348) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584211023) (lf 7674674293757002055728) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 14630469637) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 8855274923874838855732) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511405016791359471638) (lf 1044959921408114758) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974903) (lf 1153042463637340222) (lf 974903) (lf 974903))) (node (node (lf 12684894363) (lf 1135007170581987382) (lf 12684894363) (lf 12684894363)) (node (lf 516151) (lf 9298086866831360507980) (lf 516151) (lf 516151)) (node (lf 2105565) (lf 1153024868229808142) (lf 2105565) (lf 2105565)) (lf 3293443))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 131953475846196) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 792714904921833492) (lf 15638012101) (lf 15638012101)) (node (lf 1049465172316979368) (lf 7305766425083811184672) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887797105876965343236) (lf 3375473) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12148170915) (lf 1080962874132037676) (lf 12148170915) (lf 12148170915)) (node (lf 8781587041621250719886) (lf 936845486160740400) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510992432) (lf 8560145030894435418160) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10256777044238889312262) (lf 100064484048940) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3825639465) (lf 8855419039062914973748) (lf 3825639465) (lf 3825639465)) (node (lf 135804116066455) (lf 5903597691702104670220) (lf 135804116066455) (lf 135804116066455)) (node (lf 206716105719896) (lf 8560280156475442823248) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 14832607381) (lf 981896874993221637) (lf 14832607381) (lf 14832607381)) (node (lf 4228259873) (lf 9372026965513663807564) (lf 4228259873) (lf 4228259873)) (node (lf 17248755873) (lf 8560027921910960783380) (lf 17248755873) (lf 17248755873)) (lf 3293453))) (node (node (node (lf 1237127) (lf 3408207) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 125356808634426) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504331) (lf 1022407285701640218) (lf 14698504331) (lf 14698504331)) (node (lf 1958125) (lf 7231916400593078714404) (lf 1958125) (lf 1958125))) (node (node (lf 2214731791) (lf 3473785) (lf 2214731791) (lf 2214731791)) (node (lf 11363464596172608782356) (lf 1144026463994478636) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16174948553) (lf 140749837197368) (lf 16174948553) (lf 16174948553)) (node (lf 8892402629997261095088) (lf 1153024871048380472) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972893717) (lf 139646432804869) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665770) (lf 9371864823832450269238) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388194831515674) (lf 1153025967607234572) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 14020088513050138345532)) (node (node (lf 3422871587) (lf 1080977169327194190) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 9372026971011221946454) (lf 14161633475) (lf 14161633475)) (node (lf 13134568224772871192612) (lf 1153040261795479572) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3326231))) (node (node (node (lf 1253509) (lf 3473751) (lf 1253509) (lf 1253509)) (node (lf 7449403407) (lf 126457662455886) (lf 7449403407) (lf 7449403407)) (node (lf 114912724082885) (lf 1022420480244023328) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194605) (lf 1153049058962374692) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879587985) (lf 3506559) (lf 11879587985) (lf 11879587985)) (node (lf 9002839869819446395028) (lf 1080989262411497516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973368901) (lf 140750105632828) (lf 5973368901) (lf 5973368901)) (node (lf 2023651) (lf 8117423179721670639676) (lf 2023651) (lf 2023651))) (node (node (lf 50031738707987) (lf 1135006071070359604) (lf 50031738707987) (lf 50031738707987)) (node (lf 33539064504365) (lf 8412643141396086767674) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353229) (lf 7010483402019495477262) (lf 16980353229) (lf 16980353229)) (lf 14093884496544902529086)) (node (node (lf 1026913085091496068) (lf 1035953267681312868) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 56630151028807) (lf 9372081023002843512934) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777095) (lf 1153025968278323222) (lf 131407277777095) (lf 131407277777095)) (lf 3211559)))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 15301640236) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 1022424877082640398) (lf 5436416069) (lf 5436416069)) (node (lf 7047258153) (lf 7305649331493499338784) (lf 7047258153) (lf 7047258153))) (node (node (lf 10403029131) (lf 3424615) (lf 10403029131) (lf 10403029131)) (node (lf 16107577488) (lf 138553901154406) (lf 16107577488) (lf 16107577488)) (node (lf 12322920481182758551566) (lf 1022424878693253158) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735119) (lf 1153022671488221232) (lf 8523735119) (lf 8523735119))) (node (node (lf 7748434236364146507923) (lf 15301927012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 8855355988668131672116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384967) (lf 1022438075651555408) (lf 14564384967) (lf 14564384967)) (node (lf 7986798679) (lf 1153030369411907652) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832328853) (lf 927843786745823290) (lf 14832328853) (lf 14832328853)) (node (lf 8523341883) (lf 9298122895628379537484) (lf 8523341883) (lf 8523341883)) (node (lf 1777825) (lf 1153030365788028942) (lf 1777825) (lf 1777825)) (lf 3547567))) (node (node (node (lf 303109) (lf 3260741) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 112162400469046) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1022435872601735188) (lf 1663051) (lf 1663051)) (node (lf 893027) (lf 1153025968949411872) (lf 893027) (lf 893027))) (node (node (lf 13758472331) (lf 3482023) (lf 13758472331) (lf 13758472331)) (node (lf 12282388627) (lf 1144014369366392876) (lf 12282388627) (lf 12282388627)) (node (lf 12396576851988690042896) (lf 1044959919931719728) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141303419363505) (lf 7969885249331675054128) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 819738705199775878) (lf 113258757996588) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107974313) (lf 8855464075059188760628) (lf 101717107974313) (lf 101717107974313)) (node (lf 729161) (lf 6051198665889813790732) (lf 729161) (lf 729161)) (node (lf 1024123) (lf 1153042465382170712) (lf 1024123) (lf 1024123))) (node (node (lf 990895282853200020) (lf 1035940073541779532) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 3825606689) (lf 9298140911126400680014) (lf 3825606689) (lf 3825606689)) (node (lf 843875) (lf 7674674278363839266836) (lf 843875) (lf 843875)) (lf 3244303))) (node (node (node (lf 204805) (lf 3211601) (lf 204805) (lf 204805)) (node (lf 59926403915789) (lf 139650460008506) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132727140427) (lf 1022420479841370138) (lf 51132727140427) (lf 51132727140427)) (node (lf 1958115) (lf 6936804524210208047140) (lf 1958115) (lf 1958115))) (node (node (lf 3288473613) (lf 3375485) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447589) (lf 1135020364117164076) (lf 103916265447589) (lf 103916265447589)) (node (lf 712787) (lf 882808887701962812) (lf 712787) (lf 712787)) (node (lf 974947) (lf 8560145035292481929272) (lf 974947) (lf 974947))) (node (node (lf 10268893333) (lf 819754097153851444) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559979) (lf 9298140897932261146678) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810525) (lf 1153042460281896972) (lf 1810525) (lf 1810525)) (lf 141304224653501)) (node (node (lf 11476983971) (lf 981902375571374166) (lf 11476983971) (lf 11476983971)) (node (lf 6778593349) (lf 8855473103149164445786) (lf 6778593349) (lf 6778593349)) (node (lf 128108474179749) (lf 7674566193072293806102) (lf 128108474179749) (lf 128108474179749)) (lf 3178785))) (node (node (node (lf 1384593) (lf 3440987) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 119861129461846) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 1022435873407041568) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501005) (lf 8560081975002093977638) (lf 8389501005) (lf 8389501005))) (node (node (lf 1543675923) (lf 138547525812229) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796951) (lf 1144040757645852716) (lf 31339772796951) (lf 31339772796951)) (node (lf 6241853509) (lf 1022424880303865918) (lf 6241853509) (lf 6241853509)) (node (lf 1859795) (lf 1153030368875036732) (lf 1859795) (lf 1859795))) (node (node (lf 1270064576834265106) (lf 1144013269854748679) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8389107765) (lf 8412679170193105797178) (lf 8389107765) (lf 8389107765)) (node (lf 1794263) (lf 7674593210272011567118) (lf 1794263) (lf 1794263)) (lf 17114718399)) (node (node (lf 1368103) (lf 1135032459483644004) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 1022405085738827788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 1153030366324899862) (lf 131407143297191) (lf 131407143297191)) (lf 3375405)))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 7046832169) (lf 17046683692) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 1022438071222370318) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404901) (lf 7969786161343779700768) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476787339) (lf 3342697) (lf 11476787339) (lf 11476787339)) (node (lf 3691421747) (lf 139654889193596) (lf 3691421747) (lf 3691421747)) (node (lf 14027448523) (lf 1044959919260631078) (lf 14027448523) (lf 14027448523)) (node (lf 17114734831) (lf 7674692308155511570480) (lf 17114734831) (lf 17114734831))) (node (node (lf 10268876947) (lf 16912523388) (lf 10268876947) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 8486430114392524308532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 1044959922616074328) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 1153042464039993412) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805747853) (lf 1080966172666970117) (lf 10805747853) (lf 10805747853)) (node (lf 139650796044470) (lf 9371927886321861476428) (lf 139650796044470) (lf 139650796044470)) (node (lf 14832836817) (lf 1153049057485979662) (lf 14832836817) (lf 14832836817)) (lf 3227913))) (node (node (node (lf 1351813) (lf 3211591) (lf 1351813) (lf 1351813)) (node (lf 3959775267) (lf 125356540198966) (lf 3959775267) (lf 3959775267)) (node (lf 5302214667) (lf 1022405086409916438) (lf 5302214667) (lf 5302214667)) (node (lf 909411) (lf 1153035864554209312) (lf 909411) (lf 909411))) (node (node (lf 5301739535) (lf 3424627) (lf 5301739535) (lf 5301739535)) (node (lf 31339638579237) (lf 1026922976333217836) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448525) (lf 140754334122032) (lf 14027448525) (lf 14027448525)) (node (lf 141303419347153) (lf 8117540266714912718896) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 963870385950048390) (lf 126452763508780) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717040857240) (lf 9372026952319524274228) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311374549144) (lf 7231862344203410636812) (lf 119311374549144) (lf 119311374549144)) (lf 2072827)) (node (node (lf 1318945) (lf 1144026463994478599) (lf 1318945) (lf 1318945)) (node (lf 1441185969377509408) (lf 9371981930616901648462) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1892579) (lf 1153022669609173012) (lf 1892579) (lf 1892579)) (lf 3227925))) (node (node (node (lf 598041) (lf 3375445) (lf 598041) (lf 598041)) (node (lf 90673421238059478307651596) (lf 125358016593996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132727140421) (lf 1022438072027676698) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859755) (lf 1153022670682914852) (lf 1859755) (lf 1859755))) (node (node (lf 5436219409) (lf 3473789) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025317) (lf 1080981565829988396) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107619411) (lf 936852083230507068) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 8560172056890246201400) (lf 811059) (lf 811059))) (node (node (lf 10805780629) (lf 927840488345157684) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029082) (lf 9372026953419035902006) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369933) (lf 1153002877996924942) (lf 8389369933) (lf 8389369933)) (lf 9445872513900345000124)) (node (node (lf 55528894308389) (lf 1080981567373705302) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840344261) (lf 9372081016405773746266) (lf 125907840344261) (lf 125907840344261)) (node (lf 8707908163813707907236) (lf 6936768487716607623190) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3326241))) (node (node (node (lf 1646761) (lf 3195229) (lf 1646761) (lf 1646761)) (node (lf 7583703081) (lf 138552827412566) (lf 7583703081) (lf 7583703081)) (node (lf 130305886822541) (lf 1022408385884373028) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980517101) (lf 8560136018197622521894) (lf 16980517101) (lf 16980517101))) (node (node (lf 3422740499) (lf 12214919222) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730988573316399126) (lf 6863008549512073887796) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1531274456747098180) (lf 1022431477776384068) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 16980549861) (lf 8560280145480326545468) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627467) (lf 927841587856785462) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021045) (lf 8412697184591615311930) (lf 139100906021045) (lf 139100906021045)) (node (lf 2089175) (lf 7674638246268285353998) (lf 2089175) (lf 2089175)) (lf 17249067249)) (node (node (lf 127005875314855) (lf 1144040757645852677) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023044291) (lf 1022424876948422668) (lf 127008023044291) (lf 127008023044291)) (node (lf 8781695141208057757862) (lf 1153042460952985622) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522861))))) (node (node (node (node (node (lf 286727) (lf 3227955) (lf 286727) (lf 286727)) (node (lf 1035927981128999046) (lf 12080021548) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8486466157489772093574) (lf 1022398488803180558) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7047274597) (lf 8117396139432208695322) (lf 7047274597) (lf 7047274597))) (node (node (lf 2885787659) (lf 3391845) (lf 2885787659) (lf 2885787659)) (node (lf 3288702993) (lf 138553095848026) (lf 3288702993) (lf 3288702993)) (node (lf 8707854107422429315212) (lf 1022425978070679588) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1153035864956862502) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 13825064967) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 7600896326860307644468) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1022431477910601798) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040503) (lf 1153035866567475262) (lf 1040503) (lf 1040503))) (node (node (lf 981886983751221386) (lf 1035927978779656246) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228341815) (lf 9371972912422530613306) (lf 4228341815) (lf 4228341815)) (node (lf 139652608213198) (lf 7674674275065304383502) (lf 139652608213198) (lf 139652608213198)) (lf 3195139))) (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 119858847760436) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 1022401787740766228) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110461640) (lf 7969822190140798730272) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1155085) (lf 3506539) (lf 1155085) (lf 1155085)) (node (lf 92484965266054652776169490) (lf 981883680853491756) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 13893198023) (lf 1130506872374657072) (lf 13893198023) (lf 13893198023)) (node (lf 62129856913489) (lf 7674701315354766327856) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10256632912558071889926) (lf 17046757502) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3825655849) (lf 9298122882434240004148) (lf 3825655849) (lf 3825655849)) (node (lf 16577650887) (lf 140752723869788) (lf 16577650887) (lf 16577650887)) (node (lf 7986815065) (lf 1153049061244076102) (lf 7986815065) (lf 7986815065))) (node (node (lf 14832607393) (lf 1144016568994218042) (lf 14832607393) (lf 14832607393)) (node (lf 4228358177) (lf 9298194953222417596492) (lf 4228358177) (lf 4228358177)) (node (lf 17248788641) (lf 6789140490831622602772) (lf 17248788641) (lf 17248788641)) (lf 3195149))) (node (node (node (lf 319495) (lf 3375437) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 113262180548666) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 1022438071759241238) (lf 13758980235) (lf 13758980235)) (node (lf 1007659) (lf 1153012775078117412) (lf 1007659) (lf 1007659))) (node (node (lf 113259295359110) (lf 3408249) (lf 113259295359110) (lf 113259295359110)) (node (lf 31339638464533) (lf 1026932871938015276) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178579145) (lf 1022435875017654328) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419117745) (lf 7674692312553558081592) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5972893719) (lf 138546786959365) (lf 5972893719) (lf 5972893719)) (node (lf 33539064487963) (lf 8043699250522946633782) (lf 33539064487963) (lf 33539064487963)) (node (lf 12765696388745191374874) (lf 1153018271025725452) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1711436586065690716)) (node (node (lf 2617548835) (lf 981897977524863054) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 9371927891819419615318) (lf 14161584323) (lf 14161584323)) (node (lf 13134568226422340206660) (lf 1153030366190682132) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3211543))) (node (node (node (lf 1384583) (lf 3359063) (lf 1384583) (lf 1384583)) (node (lf 4228259855) (lf 117661569302606) (lf 4228259855) (lf 4228259855)) (node (lf 59929625468941) (lf 1022413883174158368) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584194661) (lf 1153030367264423972) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715085) (lf 3408255) (lf 10805715085) (lf 10805715085)) (node (lf 6936804533563976614036) (lf 1080983764853276716) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569875) (lf 1022438074309378108) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 1153040264211398712) (lf 2007267) (lf 2007267))) (node (node (lf 14564139161) (lf 1080962875541815348) (lf 14564139161) (lf 14564139161)) (node (lf 4094124085) (lf 8855355991966666555450) (lf 4094124085) (lf 4094124085)) (node (lf 139103053766861) (lf 1153006176531857422) (lf 139103053766861) (lf 139103053766861)) (lf 14093884496544902529086)) (node (node (lf 99517145063587) (lf 1080983766262743130) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026932878649892996) (lf 9372026978707803340900) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563847118798918) (lf 8560117995003019984918) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309861)))) (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 13825065004) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 1022413881966198798) (lf 5436416071) (lf 5436416071)) (node (lf 7584161893) (lf 1153025968546758682) (lf 7584161893) (lf 7584161893))) (node (node (lf 5033287691) (lf 3539301) (lf 5033287691) (lf 5033287691)) (node (lf 11879645328) (lf 138553766936676) (lf 11879645328) (lf 11879645328)) (node (lf 44535523106831) (lf 140752723410980) (lf 44535523106831) (lf 44535523106831)) (node (lf 925807) (lf 7969822198936891752496) (lf 925807) (lf 925807))) (node (node (lf 14161207443) (lf 14630469639) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 9371783757939645825076) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104419007622332438) (lf 140750776721478) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800679) (lf 1153049060707205182) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832378011) (lf 1135007170716205110) (lf 14832378011) (lf 14832378011)) (node (lf 8523341879) (lf 9371873843126332932172) (lf 8523341879) (lf 8523341879)) (node (lf 1810593) (lf 8117423154432903200782) (lf 1810593) (lf 1810593)) (lf 3416479))) (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 12416589993) (lf 138550545711156) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 846758100450377748) (lf 14564335817) (lf 14564335817)) (node (lf 1080992019110232232) (lf 7674701306558673305632) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 81000834017446539126980612) (lf 3408241) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 1144013269854748716) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 1022431476434206768) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 1153025970023153712) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10256777044238822162438) (lf 102263507337260) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 466997) (lf 9298140896832749518900) (lf 466997) (lf 466997)) (node (lf 9076770979996205891734) (lf 6493893502061884063756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 206716105719864) (lf 1153042464845299792) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 14832607373) (lf 981896877879017548) (lf 14832607373) (lf 14832607373)) (node (lf 4094107697) (lf 8412679181188222074958) (lf 4094107697) (lf 4094107697)) (node (lf 17248690337) (lf 6936768486617095995412) (lf 17248690337) (lf 17248690337)) (lf 3326221))) (node (node (node (lf 1368199) (lf 3440975) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 126456320278586) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 792718203456716826) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941731) (lf 8117360116132747804708) (lf 1941731) (lf 1941731))) (node (node (lf 3288473615) (lf 3539321) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740197) (lf 981897974504865836) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948497) (lf 140752723574840) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464107209818288) (lf 7305766438277950718008) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3825475609) (lf 139646903238700) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665754) (lf 9298086854736732602422) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853203) (lf 1153029266142167052) (lf 14832853203) (lf 14832853203)) (lf 14020088513050138345532)) (node (node (lf 11208532131) (lf 1135020364855738446) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 9372081014206750490710) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132933) (lf 1153042460818767892) (lf 130307766132933) (lf 130307766132933)) (lf 3162395))) (node (node (node (lf 1384581) (lf 3490135) (lf 1384581) (lf 1384581)) (node (lf 11142328850567661961254) (lf 131955220676686) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 114912724082829) (lf 1022424878290599968) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 6789194543922755797030) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027071633) (lf 3539327) (lf 14027071633) (lf 14027071633)) (node (lf 9002857884217955877012) (lf 1144039658134208556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973368853) (lf 140752723607612) (lf 5973368853) (lf 5973368853)) (node (lf 2023635) (lf 1153025970828460092) (lf 2023635) (lf 2023635))) (node (node (lf 50031738707979) (lf 1135006071204577332) (lf 50031738707979) (lf 50031738707979)) (node (lf 68723570860085) (lf 8855364999165921312826) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810637) (lf 7674566188674247294990) (lf 1810637) (lf 1810637)) (lf 141304358887615)) (node (node (lf 8412526037914533249156) (lf 1080989263820882020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630151012419) (lf 138001326563388) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805324288199) (lf 8560172038198548529174) (lf 135805324288199) (lf 135805324288199)) (lf 3260711)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 15435874348) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 1022425976594284558) (lf 5973286981) (lf 5973286981)) (node (lf 7584161865) (lf 7969741125347505913888) (lf 7584161865) (lf 7584161865))) (node (node (lf 11476770955) (lf 3457383) (lf 11476770955) (lf 11476770955)) (node (lf 131953274978448) (lf 139653412798566) (lf 131953274978448) (lf 131953274978448)) (node (lf 12322920481182758518798) (lf 1022431475763118118) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1040495) (lf 7010609521500759752752) (lf 1040495) (lf 1040495))) (node (node (lf 1220629) (lf 15436144742) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 9298077846437966217268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577667287) (lf 1044959922079203408) (lf 16577667287) (lf 16577667287)) (node (lf 7986798647) (lf 8560226106682844512324) (lf 7986798647) (lf 7986798647))) (node (node (lf 12684845197) (lf 927843786880041018) (lf 12684845197) (lf 12684845197)) (node (lf 8523341879) (lf 9371909871923351961676) (lf 8523341879) (lf 8523341879)) (node (lf 2105553) (lf 1153035863346249742) (lf 2105553) (lf 2105553)) (lf 3383707))) (node (node (node (lf 565253) (lf 3293509) (lf 565253) (lf 565253)) (node (lf 368683) (lf 113261912113206) (lf 368683) (lf 368683)) (node (lf 5302231115) (lf 1022438071625023508) (lf 5302231115) (lf 5302231115)) (node (lf 1007725) (lf 1153029267484344352) (lf 1007725) (lf 1007725))) (node (node (lf 13758505101) (lf 3539313) (lf 13758505101) (lf 13758505101)) (node (lf 12550824099) (lf 918836583665713196) (lf 12550824099) (lf 12550824099)) (node (lf 101553901283135817486237712) (lf 140749300326448) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191877809) (lf 1153030368069730352) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963853893275631750) (lf 117656804573228) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107974297) (lf 9371972909123995729972) (lf 101717107974297) (lf 101717107974297)) (node (lf 729113) (lf 6493974566855176880140) (lf 729113) (lf 729113)) (node (lf 1040507) (lf 1153049062452035672) (lf 1040507) (lf 1040507))) (node (node (lf 990895282853200012) (lf 1135019265344110668) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1441185969646010416) (lf 9371927887421373104206) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 811075) (lf 7969822183543728963604) (lf 811075) (lf 811075)) (lf 3260687))) (node (node (node (lf 204817) (lf 3244369) (lf 204817) (lf 204817)) (node (lf 59927477723149) (lf 113263388508236) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535388921869) (lf 1022424877887946778) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958091) (lf 7231952429390097743908) (lf 1958091) (lf 1958091))) (node (node (lf 5435957261) (lf 3391869) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447573) (lf 1144027563506122796) (lf 103916265447573) (lf 103916265447573)) (node (lf 745555) (lf 1022424880169648188) (lf 745555) (lf 745555)) (node (lf 974931) (lf 1153025970560024632) (lf 974931) (lf 974931))) (node (node (lf 10805780631) (lf 819754097288069172) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559963) (lf 9371927874227233570870) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869901) (lf 1153049057351761932) (lf 6241869901) (lf 6241869901)) (lf 141304224522429)) (node (node (lf 12013854883) (lf 1026938369496236039) (lf 12013854883) (lf 12013854883)) (node (lf 6778626117) (lf 9298194960918998990938) (lf 6778626117) (lf 6778626117)) (node (lf 134705543946405) (lf 1153009475603660822) (lf 134705543946405) (lf 134705543946405)) (lf 3211553))) (node (node (node (lf 1646737) (lf 3473755) (lf 1646737) (lf 1646737)) (node (lf 401453) (lf 125358687682646) (lf 401453) (lf 401453)) (node (lf 114912724033677) (lf 1022438072430329888) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 1153018272770555942) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812111379) (lf 1089580) (lf 1812111379) (lf 1812111379)) (node (lf 31339772698647) (lf 1135039055815114796) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241853461) (lf 990896378270679102) (lf 6241853461) (lf 6241853461)) (node (lf 1859763) (lf 8117504244514963456060) (lf 1859763) (lf 1859763))) (node (node (lf 1270064576834265098) (lf 1144013270459334708) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 8389107757) (lf 8855401027962940342330) (lf 8389107757) (lf 8389107757)) (node (lf 1794255) (lf 8117315068041846112270) (lf 1794255) (lf 1794255)) (lf 9445881521099734106302)) (node (node (lf 3691323431) (lf 1144039658738401380) (lf 3691323431) (lf 3691323431)) (node (lf 98531217785703672605851654) (lf 1022413881831981068) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 7969930271034297679894) (lf 135805189808295) (lf 135805189808295)) (lf 3391789)))) (node (node (node (node (lf 1597575) (lf 3473723) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 100067638165556) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 1044959917650018318) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404873) (lf 8560081971703559094304) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624270987) (lf 3359083) (lf 13624270987) (lf 13624270987)) (node (lf 3959857203) (lf 819754091852234796) (lf 3959857203) (lf 3959857203)) (node (lf 114912858300559) (lf 1022418282294476848) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194319) (lf 7969840213335401267248) (lf 16175194319) (lf 16175194319))) (node (node (lf 12147925139) (lf 16912449543) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 8855364995867386429492) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 140751984681048) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783927) (lf 8560226107782356140102) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684894357) (lf 1080966174076698682) (lf 12684894357) (lf 12684894357)) (node (lf 139650796044470) (lf 8486529206778466173004) (lf 139650796044470) (lf 139650796044470)) (node (lf 17248788697) (lf 6789077440436839301140) (lf 17248788697) (lf 17248788697)) (lf 3260681))) (node (node (node (lf 1613957) (lf 3227975) (lf 1613957) (lf 1613957)) (node (lf 3959775243) (lf 131953610063926) (lf 3959775243) (lf 3959775243)) (node (lf 6107521091) (lf 846759199962005526) (lf 6107521091) (lf 6107521091)) (node (lf 909387) (lf 8560262115688654241824) (lf 909387) (lf 909387))) (node (node (lf 9961593089371192508422) (lf 3473779) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 31339638579221) (lf 1080966172666970156) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178595533) (lf 846777891659677752) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419347121) (lf 1153040263674527792) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1253401) (lf 126452897726508) (lf 1253401) (lf 1253401)) (node (lf 833265998702641304) (lf 9372080995515052818484) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1794139) (lf 1153011673955860492) (lf 1794139) (lf 1794139)) (lf 2089211)) (node (node (lf 158331889188880) (lf 1144026464598868044) (lf 158331889188880) (lf 158331889188880)) (node (lf 1597507) (lf 9372026966613175435342) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 7674692292762348781588) (lf 1859779) (lf 1859779)) (lf 3277077))) (node (node (node (lf 598057) (lf 3391829) (lf 598057) (lf 598057)) (node (lf 90673421238059478307602444) (lf 126457528238156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162629) (lf 1044959918455324698) (lf 59928820162629) (lf 59928820162629)) (node (lf 2056363) (lf 7674692301558441803812) (lf 2056363) (lf 2056363))) (node (node (lf 9731956877) (lf 3506557) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025301) (lf 1135024762163740716) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698602707) (lf 1022431477239513148) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 1153029269094957112) (lf 679987) (lf 679987))) (node (node (lf 12416393365) (lf 981883683739484212) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150619963546) (lf 7600977394952135344186) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1567320846287716428) (lf 5903633721598635327502) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 9445872513899808129212)) (node (node (lf 55528894341157) (lf 1135024762902249558) (lf 55528894341157) (lf 55528894341157)) (node (lf 918844288368394372) (lf 8855473108646722584676) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003056068993060733092) (lf 1153018271696814102) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178789))) (node (node (node (lf 7379454317793767374980) (lf 3342685) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 401425) (lf 139652339056726) (lf 401425) (lf 401425)) (node (lf 8707854109071898132676) (lf 1022413883442593828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 1153024869840420902) (lf 16175177933) (lf 16175177933))) (node (node (lf 5570224147) (lf 12483338298) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957911) (lf 8043600170231632674868) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531274456747098132) (lf 1022435875822960708) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 16980549813) (lf 1153042463503122492) (lf 16980549813) (lf 16980549813))) (node (node (lf 14698111115) (lf 963870384875814966) (lf 14698111115) (lf 14698111115)) (node (lf 16980091067) (lf 8855419042361449857082) (lf 16980091067) (lf 16980091067)) (node (lf 2089167) (lf 7969786151448175050766) (lf 2089167) (lf 2089167)) (lf 17249050865)) (node (node (lf 127005875298467) (lf 1144040757645852679) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023109831) (lf 1022431474018287628) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076843046387410583718) (lf 1153049058022850582) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359023))))))
set_option maxRecDepth 524288 in
private def p31385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x238a40cc55d13251e5e3cb8818a11719bc3a4c7350e911fee45a87faa11339846e082c71d99421e01c803f09921222842c43b1e8d1d2e39a874a9eaf08ec7ab508383ea09d413750818d361b2a83fc27703be394a83ec39920c53ea626e854691c71d247d488e290a322d4428507b91c21e541db4feb8e6a3fac3a4507583be41d2838c1df20e141e614f82caa0ef00ec01e82ab06f60bba83ac6730b660dcc14e83210b920b2c445c88b116a2042839c23906d23ec2838c5b30ce609dc11b83730b92096c3fcc88911961fe2837c80b059541b632c86ce9edb3db437047ff91ca1ffa835c20d1939414e8298060a0d3018482980b2a0cf1a7c26086c8a0cb01ac037828ea0c71a743bb50618d3617ea44acf6b1049213e44a88cb109d417e45a888a8f0b010c3c2505d8d22179a3cec8c30f3a01823eec85b037e208c3ee505b897240e681c8060a07b018481e81e0a0b3222446588daa0af056403f47c591a21f12821c163208522ee46c88bb0dc1412e0df904b0f911eee46987baa0ab01840559053a08e1e6a828c0f502511e9e0ad813482ef05dc3d3504f899e01fa40bc8cb102d22f646588bd0dc1203646c880ca09b1f543d8c8d10f61412e46187d890071c5428488030bcd412642a904791a61e9a822c165208703b403f504186e20dbc494503f81de01fa81ec7e10f3540ee03084bb20731e744618856a06f08bc14747e391861f8a81ac73f0e860e82819cf43076d40c60b3807ea05f05140a9850aa05b3d1c31c8746a0570c7418a810b02b204da410c821105a21ea814c73f0e361a843bb4ffd9ffa1dda435c8cb10d5227e325889f11ca22b47eb502781e201fa812c82d1041225e45a8896a04709dc13948e391c620643b3c7370ece1b641a6502190ae12e280fc8e511c61d9280ecf6b11a93ec639d83871f61406e7e9866290db16d443650198e1e1a443b2501781c6030a80ac65b0dea154a809c3f30bcd40461178342a01f12fc256500d86ee402e13b83baa013110423f5007885a01fa7efc74309ca0d8479e82b705723f7a7b2c7430eba1d7c3758f648f9f23443e7479f8f3e0182272c7430cc2090412184e4a00b1a5c7e8500389ba142a800c5f30c591e5e3cb87f49fff19fc3644ffd8de20d6a7fdc68b0ec92296452864a91af1cd438887688f1f1e3c46b4ff989621aba7e1c7390cea3f0a7fbc7450f0121c647288708ed71cdc3b54ff58d2a1daa7f9c8d711b2209a7f8c7130ed10a56118828e85230a5403a82909fdf1a5c39b8713072e1d9a7f6c7370e8e3fae7dc8fe98e6e1c3c34887668bd716d42f54fe78ef21dda7f2c797113e192a43cc5bd0b82080a3c9c79310f13f8e39b8747105723543cb887111c620aa7f0c8d910e53f7e226844b00593f76223844300593f6e3b28f699ed221ca7ecc0a3079a044c0164fd785121ab27eacfb711d13f4e2df85c100593f4639b83910ed53f3e3888764909322d44244fcd8ada1a143af4847908e11aa7e5c6ad1f93235c46c88ae8f0b1e143d880be9f8f3d044564fc589ae155c2a24fc391c61e5c46a855b0e8d3f063458fbf8e6e1d9a7dec5bb0dfa1a042ed4fbb84f21aba7dccfa911c51db639b876c9f6f232c44a4fb5847609ba7d9c23704f209ba19ec33d0c9521b61f985ea9007225c45a886c8edb08dc1c8876c8f23192c43b88b511491db63b688eb0f22200c13b826e9f630a841a64faf8c761924357826109291d9639b8764908f21c447288469f5b059c1a14fab90e23ea647288d49f4f22d44014fa58206048a100c04f04011e7e455879e9f470ad437d810f062d3e861e184029f3f00fc04c847101710bc601e8221039e07ba173c2e70dd60bc27cec04f04460802182c305068105de46987d682eb05dc00481749f37042408386fa9f330aac1ad4f97826a1c9409b4f9585520c5a288c5110a2e1bea7c9c03b02be01fa7c8c5f3084e3e122fac5bd0bea198a7c7c1cf03da07ac38082ea9f1b073c0f644a7894e0f242004f8b86b207541224f3b9e763e2c203840509420f0c23f4f8b8842108c23f4f3b894e3cea7c2c04f1f093e26027822500fd3e1e22286629f0b081401584048a43149c29086fa9f070144213807e9c8b39143548e3c9f031dc47104f7f8b7a1cfc38d86fa9efb06240c682ee9ef706740d182ee9ef31b0c1a0807b0c5d1f8646987e09eef088402781cf04093dd60278223040d20ee468883a9ee71cf434086fd0eb53dc6218807e8e9f3dbc3a788d50f2e206445c834d0c8a1b827b7c6350c761b841a68f6d917a232c40e48a79096192c3c988a69ed7239440c4f698f1e239a7b3c737072a1a5c11d876b1eb20d427aac5b30ce63d527b2c65306b53d8e15582ee9ec321c426b83d70f2e217427e45d98b7617627afc7250df53d763a084450aa520ae39b869508761d9436b85448f2b1e544154f5b8cee0de43a44f5991ce206e46c881a9eaf0a7c1a64f5583be17327a9c3510c761d227a8c42d0c5d3d3e39b887110e61e5c3c788d511ce1d1c31987649e9b1cdc34b82370ece228632588e7067b2364450433b867a01e419d4f4b8cea1d227a4c32f0e613d1e39c84d70ab215127a2c2770d2e0e441db87671e8720947a0c8e511c53cfe33b83770e993cf62a986f906c113962a984e509ce00b279dc3c9081118a603980790531189e313807d0c51) (ReplayFast.packedGroup 6 0x239c88051038c661d92880c63f0ec9218e1eb867109aa13f4431885d20be219c2e3850921ff180c1f485f8a1fb3b842838de8a1f73ee43a450f990ca237a87bc3c3080138ee38590d30a663d1c1f488751c7617e287ac4dd0a66410a879c6a10e361094878c4330bf143be350871b0c0217e41138630a1db070c2d850eb8ae21d62874c2270401439e2998508a1cb1a0437e8758a1c7220c4624e3b9112180c3964dd79c8238ec2838dd687bb1a0c1ee85d8a1c322ec47350df863e0ba2821c3d72085437604d80c0a1b71e3c46350d98216056409a50d78c0e1cba86ac37b06c1434e26e85331e8e14244358874a1a3084c3ce4e3f8136031a70bce170bca38fa867c607205719c481550438aae410c44850cd91ce3f8444850cb9f561d32864c3d71e39431e2b4847e9e8b3f843c78f44a18b1e1c3d950c386fe0e6a860c12b0f8a1e2a80bc09b202d42fe04d80c2a17b19d43a350bb8d0a159c3ac50b98cea156c8568fab0e8d42de07280c4a16b1a142b98758a15b13742ad909f8872151283ec22903e541a6118862aa0bb135c828c43b0a89410e27e886110e940b60858134a0570f5c2e3501384760d4a7fec86b0a113fc611b88a29fcf3a242f28f229f8b0f0c2024fb384d2228a7d7c6070e593ea63c1878a9f1f14cc3964891887222427bcc04921593dbe01890689eaf1a647d7474f8e6a1d3a04fc04b013d200e2da88029ea7425c8154f458e6a40b279fc03d1f1d18de31b8f6e9e7b1cd47a94f3b8e6e3d12472c7152025236639f8ffc8edb1a5c3b648d380a23cea468c22f1ef1232e3a18f3c919316d484f48c38e7e41f2460c73b1ead22fe0229050917316d482e48b5845e410a459c7371f5122ae39a8f3e91531a3c7d948a58e7e3f9a44dc7371fe1224639c8fc486a31cec1a845c78b66171a08dc0330235179e2da85e683c700d40f141e5806a07920f0c03503c10f6601b83d8815f00c405740b1806202c2055c031015502b601880ac816700c4059412b808a04aa094c045025104be022812e825b01140964127808a049a05fc043017d07ee02381fa87ef01241fb43f980920fe21fac04907e90fee02483fa8ed31cdc3b445e98b6a17a23fbc8d90fed217e46c885e910f2364443480791ca201a441c8e51121219e4728866802722ac0094835915620d23f7c8ab0fdd1f9645587e48f5722ac3d548599156226a3dbc8ab0f6d21064558858907f22ac42047a191861e823c4c8c30f1120ce46188328f93230c3e447bd91861ef2416c8c3107d204e41688128ffb20b43fe486f910621ba432c88310c9212e441884a914722d4452489d916a22ca444c8cb1191203e465880e90c3232c430487f91962222411c82310fd20e641188389103208c44e485b9046216a422c82310891fc644087f08fcf22043f3478791a61e1a43ec8d310f920c646988308f4723443d1478391a21e0a3f5c8d10fd51b8646086e0901322fc370480791721b82325c8a90c952016451864a854f202415347a3900a0a9a3d0c807054d01863d180608f371e8403047998f3601823c5c79900c1004e3c580128f1b1e3400947898f12004a3c3c787002521ce47388d910e615327fac7371fe90d3639d834c86a71cec1a9434f8e760d3a3a3c7350e8d1d3639a874c9e971cd47a545498e7215222a6c7390a99151639c85448a8f1ce42a3454b8e72152a2e4c5b30b91172e2d985ca8b9b16cc2e6449b80a2126a3d3c04d0f4d418e39f9062a02f012c80b50618b7a418284ac67f2129421e33f90869f2f01347cb50b3844208027d2c03b1f493e860288fa09f9b1cf47e650b18d2a3f3a7ccc7431f31129e02884a69f1b08847c64f8b81423e2a7c8c2271f21080e0278202840b013c1024209809e0822202c05108091026028840888070144201440180a21002203c051080d1dde39f8776840f013c10341ed807a07b21b1c74306c5154e3a085528ebb1cf43ae41d98b8207621e7c5bf079d031e02580c68c0316f43004137809a04da09cc04d027104f6026813c8277013409d40c580960312060c04b0181030e02580c2817300e405c41238076048a09ac04d0269176e2dd85da8bbf16ec2ef45ff8b7a17fa2fec5bd0bf917ee2de85fa8bf316f42fc41eb807a07aa0f9c03d03e507be01e81ee83e300f40f843e1807e0f821efc03f07bd0f9601f83e487c700fc1f143e7807e0f9a1adc74306b50d763a1835c86bf1d0c1af43618e860d827adc7351eb517762dd85dc8bc316ec2f047618e7a1d823afc73d0ebd1d6e39e875a8eb31cf43ac449f8096127a84ec7352139426639a90989c5b00f471650158e82405243cc04f10f134fe128824d1a7d1e0e3c18012a15f122c25c50ad881e416a04fc0c1013a027c33150ab80c2046c3dd879a95ef0a0413b8af6a15310142df83cb0df5429e32e824304821bec270c4e109c600b2052c65d0cb602947e950a59ce23a2c17b8ddca14738ac76683b51d490f361e6844f004213a2850c1bb036a025405c509f8d2217a224fc0e5093e427a24dc49b0792100a84fc09f0185427639c873b1701426e33981df04b5426639c873717b9368e6c882651d0536860b383389ab3368c6ac848f1b4138b6033801d03dd35b67168d6d091e38ba84bc04d009e0c7284ac69f097e1b3a849cf411109424611d908f872a423634b88e38e6a)) (q (ReplayFast.packedGroup 6 0x35e40248d95184630847e28d931f0a3ddc7c88d730bbe36742e2853313ad3e167c2830f06220c1c7d181369f0b01ec03c84051f0a0f2c18891f2a52f08941024fa582aa3e9294ac1cf03d54a4e15b824106b543a630090e90bf14a462f0822d0bb14a3e07480f109051ade36086b70cc54a3626e854ca2630e3c44d8329226223a2945c7131f7d407e80f88c4a2cf08ac0f9513d8cfa0df48b350ada15a156c89e501ba1f61d92369c1df20351b46369864d0da14a2633f84c90d9123962da88e4a50f055c09b45518df2153c2a884e506c54a163a38fab20a14a0e8808fc91fad4a063a3927fa1b61cb293ec29d0e32201a717c0270401386e70d8e2f0752389293dc159027549e686d8730a4ef237444e86aaa4eb15447ef52738c1e1cb28bac74322e94906339832f03be4902938d23d0e5949be396926da1c6179a935c2af1f360bba934cfbf0c820d32933c80f111222f416684ef0e61499644488b0a4c70a2412d5079865e41e2930c2b106b53f5e3368fd6869719141a588baa4bf11a425786c8a4bb187434d86c8a4b73f943fa48099146202292cd1971f7d406e8e5829d2035495e82f8876a4ab08b40f95253885a0f9a928c29d100d493e345838b23a94936194838720e6225644a83b6a4971cfc38f924985521bea923c2390699491639186faa4631a2c383860f24623efa804c4bd2011437e47588e920be22242e4872f03b6437a91bd23711d5221e44388aea487470447452418b9248f4397523f8c1e171a91ec887118d48ee7a08fbea4730abc08f82eaa46f22743565235824a3e521b7c36f0e9148ce26f9112a4633f1c35551fba3f60f7a917c2c703c148b6087810d0df548ae07080c08bdf17bc3c5522982b6147409b52278c9a195c241448989121944240522581b61f7425a5223856e09041b052218fb206fa90fc159044a0c1c19f45ef8f8a049a2e7c03101ae1e2a23ac5cf08ea0f8228dc5ef0a36101290ec6530cc2121290dc2db0245486633d862ca42f167c2ce86cea42b1c042f0521380be016c24783f5025a484642287cc9fcf0e441c4838d16853cde7f38f36a41f109c203520d8c9a195c2424825904a0ee23c2c08b0f093f2e3348fcaa417104c3ce520980fa0a5a903c66906ea1d2218dc6ff0ec10c4e18d86f1062548161199170a407053407a85070255480600f807ea3ff225c40451fd856a0abc19f51c381be470a8fdc4bd080147e608886fa83a7074c0f742e5845a009c7cd82e523ef174c0f751f586160bfc37d51f3861a1bea8f8c7e70f5947be2ea83e2a3db11cc1ef51eb894214a42004009801202b28f4c1e523cf07ec3f587de8f831f9c3e051e585ee071c0fd47b381061eca8c1d1830159477e163811b0f7e1eac3f280ad001607923d9c0bf23be1eca8f1c0fb02e604a43e487d0a3c317441f151dfa08e02b28eec09323b7037c06147679e823dac3b351d9904e209440d8f410ecd475e37b86ed0631475639d91d31146207c4758766a3a71b5436e91d19f7e3d641a64fcb9f961d1a8e7c2eb05de473611581eca3970a7419082caa393071c0f281fb0b86178c3165007807e401a8e3c41b01b6416a8e2c5d507cd470e04980b890bf217c46351c191121cba8dfc6331f7d3db67b688c096a71c343858b52a37b201c46251bb85421d3a8dcd0590b8d46de039828ea36b03ec09351b3819e033470d51b182be0b5c1a151af811602fa8d6c0db01a235a26d4c033006e00d46d451ab8836345a8d4c15f05dd342617983409933342464c85e51a3940d60719035013d469e181813aa34b05641a051a38cee1d228d0c0730181467e3878fe91faa22e28cec56f08fd466e11d82729f8b10847e251998e1e3fa486b9197911223a28cac1c703c1464e071828ea32319bc33b8ada95430ddc1b5837515413c2e7858ee707523afa8c7c4371fe146360ab813aa317046c3dd87c6a313194c1b0518784321e7a8c2c35d06be1bc432c8776a2b319c48ac51838f561efa8c0c29f06ce0d3a8bfc3cb09d145f621c846aa2f7042c09b517991da237c3b586330e8d45de38f83990eed3cf61b58f3ca2eb0ac437d51738e0e453a1ffc6a30e420ffc2fc5171886618c28b7c1df0b9145b614e88bca2d70dbc46051698d2e1daa8b3c6ff0eb5459638488bca2c70acc10151618c761d328afc7010df545760ef82caa28b0e64158871f228a1dda8adc4d70a8d45661eb85cca2af0e8c8a9515586f63e628a9c37b226945461948730a29f1d1c7dc8768a29b429c1b0514b8d06452638085d8a28f190c2a251398cee44e28a2c65906c6066c1ad5143812600b28a0c5330a1544ae150912aa27f14cc27e513d8cea432a89dc155026944e61bc874ca26f16d438b88bca26b0aac1ae4ff18d323fc2899c6030bf544c64448730a25f201c46a512d8f3a1ed2895c29d161944a6150834ea24f056c09d501b90261b82103c225040d061630185da830706140c183592035449613b83b6a247058c1a0512185560baa88fc1570269439e26a90e6a23b0df43b0511b83023f7a88cc1812225445e1b4823906a1445626a84fca22711142b48552a2230aac37d510f90c2222445e84ff057e1cc2886c41d043e442e81c84b6a213239c3c78746a20f19bc3a3409d813a031a7a7c4d71e9d44161e383dea20319dc1bb87489e9f15647a28f4f0a8a) (ReplayFast.packedGroup 6 0x49ae74d85d71c960834738830904323a8c15a82f3234a377402f805b041603cc010801b002e009c0148ca3194e49ac0b3843326761414270812b0df61f2c8f0883f1d320f041fc85e30c5a457c988526b9d363a7c07991a51bba0bcc02d850702561f1c82385d71c960834738830904323a8c15a926b269601640148ca3194e10b41f183df0ba211447cd86fb1b5e044c70084f71d4211ec9938d40a4d7175c725820d1ce20c2410c8ea30052328c653926b0e020b7c6d784f91d324d3621683e28baf00a42eb83090e4a39c41098ea326763a7c9a682db1b5e4d3e27c91ef1d314d36105802703de17549a5ce9909f236bc0af9310a68f109c202533fa68e3a7a2ebcca719460ad499f86fb04160b3c7d68e9f004e082c0f785d71d324d1e9a3934989f236ba9a3c20b02be0d0a99fc2f3234a377402d820b01e6009c0848daf024e1f1c3dd933f03d54d0e215853ca67f0aec08d533b82ce4ce6219853ca34b082c6518ca7234a4cec7458307061639c4109820d1d464ce4725533ba34a4cec6518ca70422085c10f8e711c963a8c188933ea34b082c9a18e8b02b2469419c53458036005c214903ea687082c013821126830804738533fa5e648b299dc20b020646941738027021a0bac38081eca34b4694751933b0416328c653933f060e1c8c7389339041a392a99fc15904160d028d2c20b0426087c7388e8b060e469299dc20b004e4cec7518213043e39c49628e8aa677040c6d7820b1946329c99d922d0e0218b4219842d1d3e4cf627c8e98a677040c086820b0dc60bac0ac830b06814ce60878027245a0b3c8fb5337840a39c299ac4f907be3a628afc2a922bd4cce1e1842107bd4ca60d093291d414cc606b846101594cbe2cd8ea4a65b035c995c46301594ca60ce81891a82380406b8463264f021405653258286412c0945323846601fa990c42b00fd4c7e04180cb017d4c769168136a637082c17983271d164c660b38340a62f109420053158b523a92989c22d1f05249e493892300fd4c461198342a61f08441068e8b05b6392a905c04924154c3600b801b00fd0b7600a801900fd0b3e16e82cf0df54c2e23280aca61311ec1ef5307846618b2982c12305a20b7c37d4fc587863f142008f798d4617ea04cc217006a053c06d8f78812f025c04c8662a5ff146497f51ef885a47ba94ac22125294c0e24780bea60301d403e80b9004a0f7a97fc15b22f54bf601c80e700fd4bee1b3838911811d9e1c582390ecd4be6389838f064240cc7df52f7878e0f9297ac67b20cd47c6283812888df03ac2378099017102c605891f12329097e07b82c7023502be12780ae84b3096431d825ea5e7174c17852f182b6146409b52ef808e104c2f2879b0fe207ea976c07900fa0f8c0148122a5d700ac0f75187806a051c022841f230d4ba60a180fb2096049a973c523021e04da972c10b0f4d4b8e2558400a5c308340e381e4a5bf01cc03b853ca5bb19fc24352db884212ac87b4f7181e23dc296cc037082e1e7a660c42923d931262838c48993f327c65183b51981327e1d883b3193d4b5e04d8fd2a5ab033460c52d38d5231ca968c5710ec14b3e23080d701654b36162814b02354ae60a080f5024d41ae2de860f0c0e0f5c5d24b338b7616f459986091669323695c8d03082a345a63ecc7d20d63232965c2c923294b263618626a58f05440a48c34a58b0c1c10252c381be4b0604980c0a57f034c95ec08501554aee06e80cf183146a619d91a9068131f610c821318f94ae620e841919f940f60e3903ca43f034c06d8bfe993b0b6c90f4c0d808e010c6064c91992232d41078c9c992308741098c90a56f01d40398342a56b01ec03e8342a463199c91852b381961e7a958c0d3010a02ac0bbc177037d487e2dd85c1243d4abe7b5880aa55b171463752ab828604a2954c6ed0dea16f42df852f0942100a953cd2b1a421cac66752a5886618b2951c32f16214a8668284f91a414a7e25291dca53b16ec2df83e2a5370c7c1db529991ce206c1a7521f845607ba8f9cc7b199e0ed465c50018446080a0bfc6fd0ec105ee0bf817b00593e8e345876a9847109c80041d7808a35940238d79009236540eb8c23060e36247d185f71b32487c21391f2a43f1c040238d790092365480091f29f4701246ca8fa30bee36627d1cfa51aba01246ca84f91b2610847d151f38e5636727d1c1d7009236546c885d11f463672800c227200136461e183e2984701246ca8529008e35e40248d951f2236746118d991b2201ec03e872b068236226c8cc231b3201246ca80471af23e446ce91f3027205646c851f383ae00a40818d5d1f461c041f184f91b253e8e0238d79243e3642611c0491b2a275e0ad852c83af01246ca81d70bef056c28e852d884a14f20ebc1d71ae2055c0238d79009236546118c2113ae14b42fb922d026936463958d888a5b011c6bc80491b2a308c610911f0052009c08682050a5a01f420249d783ae35c40ab80471af201246ca8c2318420c3c188830d060e3e8c296813683af011c6bc80491b2a308c61081d70a5a275c8f9830f060e36441d58d88a3e701246ca8c2103ae308c0238d790bee48b409e852d8a4a14b437d41d7808e35e48f9830d03ae4a648d28d88a5330ed47ce8d82a3e7088c1128d83076a36227c2c7d70f76046a4ebcd99008e))) (q (q (ReplayFast.packedGroup 6 0xa474d842126664d3c2398d411d3a034c39585cf0f3e3a2c3e287bf0256046c17982bb06754d46022803305be00a428285071d3610842009315091612843ce8e9d10ae4cd422884b4a3bf09547518c231d3e006c8ef8e9b08424d446a092fd02c64d663958e8aa6a3477c74d84211bba011412a8ea318463a7c20f91ed1b5e00cc16f80290e563a2c0b1930d019203843cc8d7b208e4d429a9c4731d41477e6ee804504aa3a8c6118e9f083e47b46d782df0052477c90187c509ee3a840d28d410b9e3a7421484732669477e6d782551d4647b46118e9f1bba011420f803305be009c179933726a635048ef8d7b26b23a7424780d107f64d6e4228060a6b300a49abc42926ab11dc1ef51df804e095475182f3266e308c74f841f23da36bc0799355214a477c19c82bb23ba046c24587b910760fea9aac2f31c5d4d4e01382f304020bcc6ee804504aa3a8c6118e9f083e47b46d7803305be03cc85291df268a0ce474e82bb01ae42aa99bc5e30bca4cda9a8d33501064d2e22880aca68f170c2e281ef1c954c5620084a125c63a740688d7a9847095475193151d3a10742ca8e1901b6308c74d842523da36bc01982df00524d2c200848b26a23774085815b1c024c349a38d7b008644b48d7535180660b7c06d931aa697036c28e931b1bb94d1e06f8e1901b636bc01982df2636377408581b0a6370114987c79f26131f6c0df4c23a3da09547518daf00660b7c9848e9d085e308c6ee815b261a032490587d9261d308e6d793091d3a10bc8f680f30036005c013931b0192308c03f812702ce1f1c74587bb02360aec16381eb1c954c6e6d782551d46104c02491ed00660b7c98d530984aa3a8c2ca8e1923da36bc01982df01b6482c3ec85951c32036c984531b8f161f14079812705e6012416f82551d46104c8f68daf00661e7c3df80f302360aec1908da11d154c3e2ca8e19261347b40df51fd88a20f7a8f6cdaf027e05240a0814d029638646ee8e9f1d1647f48f68e98a48b10bc98d51fd8052328c653842b261e48b41f1853d0e0204cc19f51ed89f64d2a8c1c48b091e030c6bd42559b5e006c12a91830292053470c92451d3d460e12a91831b5e00cc16f801b002e47b474f8433248a38648fe807f0a7a032406f80eb0a0a35ec74e904b117e3774085851d1c023a6c045840f225a4c0a8fec01b248a059c2c990a2a3db09546d7802905c9477e0ab81632149329601080b88a2f141c96d8e9a85cb13e427b8e991d4210b498442559a82460c1728e4b1b5e00cc16f80f3005232946508ca3194e145c74f814d09f213dc2778e991d4210b41f183df0ba211442398e9d01ae106c3cf87990f3a3dbc3df904710ae0954125811b015a0b0404280891c02044c08886fb0e0a202425d868d0969460e02293471bb9145e1728e4b1b5e00a421991ed1d4213ec74c91e107c60f7c2e1845108660b947258daf05be03cc6518ca726a237740a0851702ca059c70c8e8b01a6477a28bcdaf194e328c21993511bba050422882e51c96008400d8017004e4c3429e80c909c2145c37d811123fa380474580852306097a9a8c15b262348b4987c51f0a7947b621991ed1bba056c9a051ed828200cc07985a11c32034c8f6811b05760b1c9888e8aa3db011421982df01e600a43dc87bf0f8a1e7c9a8930f1d3610342078e9923da3a729a8c5a11c3214f428292aaa48b10cc922534f89f24cd423d8e98a69716847505347804e00a40248047268e3a6c7388133084e17cc20253478092011c74d8f851ce14d0628c853ca67f1f5c0df531b82ca03bc986530f82ca38640b380f3024a4aac093850505e63e44852526b81ae3a72909c7c523e1308e17981250036005c01380c9184601fa8d2c5050a79308e0b3820121490b966d782e51d3e308c74c84fb0b123a828afc5930d9d308e01491ee864f1c8c31642e580524d3a16fc2df1d16087c7518327086610b474f8e99269246946ee82df1d16087c7518327084e3a6c2198e9f0a0e10b474c83c108623a7403b82171c960844738805f00b6082c0798021004e328c65382e50be20814179812b0f96484c41f8d7b07ea122c061432785be3a2c10f8ea3042e392c1088e710416328c653832702120b943718c22864f0b7c74582111ce2082c013820300520b7c74582171c96087c75191ef1d3236bc19384f91d3d0c9e01482df1d16085c725821f1d4647bc74c82111ce217cc74d83c1004e082c8af85f10bc647dc8d28ddd00b2328c653926b0a7a059470c930f0df6044c700832725d14c3e8d28ddd00b20444700931b25d149ae8d28ddd00be016c079850507f221143e68128a48b059497e515f85be3a2c10b8e4b042239c410582af1e7d308e013820104060ad492243098baa18b216fc309041600a48af82af18460b7c6d7930f05de47bc935530f85be36bc611915f0612082c0148701269a49ae74c84f926323a7a16fcc2322be0abc184820b004e328c653810905be4c3c37d8e710be208128afc30906753e162f9820498470c2410580271d46084c9a045d79f0a06fa184c0210036005c01380291946329c2eb8e4b041a08647388ea3061249ac2f9934709c2308c8af933f2623059c988533f994e328c2eb8e4b041a39c418482b50042009c00b801b00520864751926b0be64d1c27086fb1846174474c915f267d) (ReplayFast.packedGroup 6 0x3340688e191d3a308c2d58e9e8f6b012408480171bba040c6d780330216380400082df0f6a0fec1fa85e507823a8c74c822d0466392c74591df0f3e1efc12f51df800201d401080d101963a746a0883d88ee02e23dac0171bba042c700808b009204240818daf0066000403e82df01e600a441e883b0f0e1e2c1e080d101963a6474e93551a81042600b8ddd020636bc000807900fa05349a08e9e802f000403c807d002e141408481470951042600b800100fa141403c8109095314f474f4111822647e2084c0170a0a0114000807d05be03cc01485071d3610042548405262a128474e841b0212380408881051b5e00cc3cf87cb024e1ed41798225045608cc2fd86e305de0cea852c463105b020c41647b59d16005c2838e9b0052000403e85050802128474e841b05be011498a81091c0204146d780330f3e1f2c09280f3024e4294113872b1d45042600b85071d3600a4000807d0a0a10042508e9d08364b8c6bd848b262a011409282df01e646bc3da87c90f3a049c01a8e4b0456088485240178212005c9ae4c23800201f401484f909ee4cd49a98e98905b032c0564109802e386474e91ed0211145e34185da821304246d7801724263862084c033008a000416f802902121f9428b80e70f3e3a6420e8ea3044e08b41198e711c963a2c0e382c703ca170c9a6451781a235ec0008075023b008406041098f9622fa00bc0171af6042474e84a5000201d401080c2821303cc06d932481cf00dc20a879e802f033407993248003308c70c80e700023a7c0b08109002e35ec0818ddd01e646940669324800304246118e19002e35ec07381031bba04147008001023a3a6a12ac48b08010476066814301e600a40df93250faa14143d88401020f122c8d740019846386400b8d7b019a000474e80e7020637740a1804505be03cc8f884110f961e7c96c80311d32350407581068213308c70c80171af603340008e9d01ce040c6ee8143008a0b7c0798423085e10a474d8e9f1d3247c496c87ca802f000474e80e701ca041c74c80171d3e04246a081ab09ea3a82084c0e7020637746118e190286034c08481be802f006c00b8161085e01fa084c1071d3200dc07381031bba308c70c8143008a0b7c3ec87db0f3a4b642058e9f02c24c32083c0011d3a039c214811d261900066118e1901ce040c6ee8109020e0b7c079802901b6146c9228d4123be00dc74c800101be095474f93250a0a145a12ac01b002e05849904001a3be000497e8ea30052039c08381090a36308c70c80db020637740a181051c0203cc0138d7b26523a6c981848f0f6a20b43e483f704aa049a994d1df006e3a64014842107be477c01b8e99084203cc07381031bba308c70c8029020e042428d80db02861144912932926494cbe212807ea3bf0b7c07381031bba308c70c8029020e042428d91dea637036c987530381164c0a97ec02901ce041c084851b1846386406d81031bba050c02282df01e64c6c3c587c525fa04a474d850523e23a7c0b09338a63700a401b80351d3247bc72552fd884e03cc16f80e7020a38040818ddd1846386401481070212146c9228d4101b6050c00d80270f621f14093812905e614147c28401214a122c7c991af01be35ea28dc40b083a103c751851b1d35491601891df81b6050c98d451b9946329c20a841b1d32146c74f4c2381ce0424083801b0052328c653815d18463a748ef930d25fa3504922841d082a106c2078ea31d323a7c74d851ba3c2146c37d524580624912994c48b0a0a1002922c1031bba032402282df26521ea43ce91ed828e165474f51df98463a7407380270816477c74f8433084a10ac7518e9b1d320f0408f81a1033a4ca47508d410f52118c419934707b1477e2058c231d3a039c0818ddd008a0b7c014814723be3a6c2108e99006e4914282931523da1e62922c1031bba051c909c0f302521f1c8f6d0472651477e07381031bba051c6118e9d01e6484c3d293289847039c0ae9245268a3a7c74c84f503423a8212ac2f3266d039e6d78c231d3e477c9b0815701ce3a749a2933c81cf477c9b0815718463a7c6d784f91d32039c02480431d3635ec21080e12619039e6d791df021638049b08c231d3e4cbc12a8ea3083e47b401982df00521e64823936500ee039c99a8d4108a24c9a9b2cdaf0042477c0858e0126c2308c74f84f91d3213dc75091ed04aa3a8c20f82df265e00cc3c587b102ae006c00b807f034a10846a08e9b010a4c0c9b1c0c11af54d8699791df04aa3a8c6118e9f23da36bc70c933d00660b7c9b084211d36482c910536189ee3a840858e0100524cd49a784511a8202149afc17701594d4606d80cd01a63a746bd929f1a814cbe9a88e9d01b64cbc70c535180424d446a0929f1af603349aec5991c314d4606480cb1af649ae25280c288e713e427b8e991d421084999934f08e649ac6a051df98463a7c6d791df26794c5698a84231d3a035c0688d411af612ac8ee51df9bba09547518c231d3e107c8f68daf26a2477c70c841f26c24d44022935f26b94d869a8804500660b7c07984291d3a036c3c5879f0f8a1efc095811b06420aec95a8e8aa6bf13dc750841f00660b7c0149335269e11442398d411d3a034c2e7920b10761ea442b80ad0976003430483f8a6bb13dc750841f26a2011401982df01e6)) (q (ReplayFast.packedGroup 6 0x164c2be8af7052229f42998e9f074e387216cc78115ee0a4454c85e91436166c2c985970afe15f49c98b4f16a629f4341868d0a6638741d58e8f0e620cec16c82d5119a176c44e86031fad17a63c0871f05622a641488af7070a16342c985970afe15f49c986830bd20d8c330824308fe031c87b8a7d0a663ae475a8d7f212f123c5384f538cda09722f4c68305620e1484b8f530bd205e40cb8a9503fe1224242803f1fb94e4e5388a7d14c614cc2588eb88bd33d4c0fa8a990d12182438485e91f6e225c45888cd1fae1cb42998adea7230094274538f8e72135c45d4b4f871a2d3a7a8c5db1ea21782932d2650e594e361a082eca523178494881eaa5170e3c94553218ada4c829c5c57107f54e2611984270c61420e34d86cd210641829c3c6030d594e161409236a707040c09b53818c1e146a0c1c4450cfe060a9bfc66f0b914df630793548a371a3c28d537b83fe07629aac70d26a94de601e806f007601b41a082e6a6ef46a41745375a46e1c1c1d793738c1e490e9218fa2a6e34ad41198630a46f1a2c3338fa30c1e48da957c36703be491c9579078a5f31a2c1b9828925f14dbe1b98277046e426a9b6c36b0e9223547b5838b0e263ec432090faa6a323543209350a237159488d536b8c1e4d9292dd25b04b94da6339860f26ca48f48b7516ba32e3e8a1bcc379046e09e47ad909b0ffa238287dd0fb1f7d413e266904e86df0dbc80e916aa48f0a7c1b69246a6cf004c3e98172a6cb0c94386872ea39308348e4514d8e8645320c1c7430305228639b88a0a21319a488453598cd24d628fcc03f23f102c610680b0a5df084c977530582be4c12898c707226147ee21191faa38f05448e350d38e16434a853c743214d42a602890a8a6a70d9c9a947b58cd21ed228dc6690a351d9e1b48766a64b03ec99252758e0e406a323c143037d0d2e323834a8a9f153c93a51d38c7a474a79fc2211e7d4a2e345928a9ee310a47b8503f809a40fa12fc14b04bd4c0e0689302815f03540574fc588423f128f8c14723e14b2e10692ca8f67032c3d9522f842e48ba7a2c5591e89435e38490d6a67b056c99e4309845a0c2285bc4a5216d49162139244a40308b49004475886211d2251c427094536be1c08dae87f70df41fd51f7845a47da6d0c2331b413e161138f84a32b08348ca523f8cce48fa90dc15f2435239634988e4a4bb19ec92e51eb884647aa9b1c22903d946ce06891b2a35b03748d651a782b2469a464c70f119122fe0a088be91731c3c45c48a58d3a2292461c71f1185075e02181d69b2310846c8536188564a7287bc42121ed126e211849aa167073c8594fa188423e827c6c03d1f1922862da88a11fd14d761b3828126a549861cc9260a213442494551df855e477a9acd0fb25154d56194872ea6a70e2444a92faa6a33dac1a643dd8c460f729a7d3330bf118ce319863b23a14d263918600a06308bc81843e187c2009405c5347845207aa99fc2310c614cf628f8138a66f22ec40a82f88a2f0f7c28b83e2a66b106c06e878aa65310bc29e53218d0a1d82250c4230942101a184c42d06114c5603e807b0402009c09c5311808a051c3ce514983d645240f652fd80fa01dc147524d838e078a922c5f30805484e07284a5217d471621691c4a40317540f751f98992133c90083dea1bb038c86e50efa1de189a7b8c03f01d611dc03f801f07c120f6075883c8bdb08c47b840a38146028433144a38bda128c20151ed88ee4cca8f0c7e1267d477e156802c99830f0c66051838d3e110433f8662a22b19d421c855b08d140fe0ab903ea2231c748314e718e864442700c369249936be2b9831a9a8305f40bc8fd2994f038c04f4c238aba4452401c43708d11ed614491011f921aba28dc2810d5912a6211840284e71a3c13944818afa11ce2bf8a6682ff1a040bf43fb9f321bfc172c6530ec10b7e24084850d06364212ac69b0bf1043e1f98607100504267cb92e70df5005e29481368023056418181348003000403e80790022141425480110a0a042400b8ddd020636bc019810b1c02000403e82df0052043c611933509ee3a742288ea1269e350406b93270f521ebc3ce885b009212d412a8e9a821f10440878e9a8023000428d8ea3044e39c402380111d360fec74f810f0212005c6ee81031b5e00cc0858e0100fa0b7c014847305ca4cd43cc8d4108a217de82393268a37000428d8e9f0f6a17dc74c851b1d3e004474d810f0212005c6ee81031b5e00cc0858e01000201f416f80291c9611cc99a84f708a23a8423d8d41264e1ea43de879d04be011c74582251ce11ed611593588bef146c74f80171bba040c9a4451b80220fec74d410f8052005c6ee810f021a146c74e81031b5e0fec6118e9e87f7005c2fb8ddc8023005c6ee800100f201f40148ca3194e0044208840d08263a7c74c8ea323c24c42008c0171bba040c6d7803305be012408480010f6a39c41108e4b044a3a2c0858e0104be1efc3cf807500424d4470c80112306166474e4011802e37740818daf05be1efc3f287b9107600043da8e71044a3a2c1108e4b058e089c75183fb07ea004430381e48f6b000403a802126c6000403a80210f6a460c74e80171bba012408481031b5e00cc16f85991c32033498747b5802e37740248109020636bc01982df0f6a00441fa883b0f16) (ReplayFast.packedGroup 6 0x48fc35883d1095e11fa406c4b10d551dbe346860f0cce0f5c258923f110e1aaa3a8c66709ae10e41eb8847247e05ac446884b10ca11ac28180a7022e06e2279c543000213cc5a18751272a4eaa3a8c6a50f020e043a84753a77e12123a8cab505120da43a8856d264205fc37f8b59272a0cec58181df0c1e3b2c92a8e548ea308e42b88b4d0cda05fc5ac860f07ae48fc447887f0ffa22c47a986b108c63bf49298ef089e7150c35287810652488427983650ea61d543a8889f26ba2aba3a8c54300022b045878289071a425c0ed8e8a89e7488419d83290a861a943c0800110421d4437e9369113e2abc57783670ede20342798ec8a6d32b045879369170d48862a186a50f02000437f838110413a2e1948e8b076e2e1c41485db1112488275ac6291fbd208699093ad113e3ad4566882115dd4eb69908b6910423ad45c353aba6ba2c0a9cfc87b18c948863019354a2671c5445e4e8f9f4e227413786ad03ea44ca701c1f5063e0c5244ac23b050222541a64db78b6a1c249c74db38d421c6c2fd4be98a6613fa2a1c77d0ef600042a18be8995b04140914be994a62a645f4935d145d21ee39d887510f622f4812864506a532a621583de98cb155c9d645438a861df41484c4f9b6e36cc7474c2d8876152a44fc2891c010b7e244842105bd20861eb937d103f48f491f476f8b661cec15093aa8a87000441093c7279a1dbc2bc856f0e761df43bd8af7279608ec50d8a871c02290438f881f0ee232a47558543113d207e3b88e028f1302dc05a80c08edf4f342bc868f04761cec3be877b15ee4f2c48d891f14364f0c5318a871c02207c2ab8439148205bc0b6871f0ede167c2d385a3189e06b444f85b70b7231946168cad0f12036c0a49220913f19b4347833d113e20049da489f8cda1a3c9cf889f152a180c35085fa989f19b46508e9f067a227c3958827076d1dbe336868f19623aac19e939f113e1dbc4008a950c064eda40fc66b0d1e08ec39d8c4f06a2207c3fd889d11463d4c22bc4570d5d4f363bd8a52a78f1df43bd8a989043000441048a9878e22a28a0c70b228120862bc8820898b13141f148a9885a0f7a410c77b0efa4f1c410845115ee05ac9e582bb279a0edc1988a531532286c88b8239103e1fec7d3889d11514f4625e93cf88821212454c8a90cda3d4c347827304b620b435681c70f52183c3f181e4a79b4f2c413881b14a6445c50d48218ef62a1c0b5877b2796294c50d8a63222e155c41093aca7970e2452953c98052061a9e3c77b27854f160888186a787294c9e0c36914354ea61eb93a89f0f19fc7c353bf886a152a9c5c55727154ef6074828ea2db1c348b651b780f246da9ddc0e901710006000877d0efe2a729d9c67911450b663be83a280030b649d980009db3042c0084db79d1e13dc27d8ed89b6736cc27a8db6a7671dec57b877127653fe63468ff8a77310ec19e53b78bf64ed60fa88a8a7670a443bd85930afa3aa42998a7ca76301d40398340a75f18243564be9865e28ba5f2cbe50c0e2fa29cfc2370cda1a3c9cf447d952a07e4520447188e211f4331538b87ae4e2c9d6c4d70872152a9d5c70d237a4df29d4c6670c1e4ea491f48478aae211a9d4c8870d594e2e92b85cc800300043c052ed8cae11fa84bc3212396425c1db43c5911e1ff49b743a7878a0f92000c3a7052200027efc22f06813a4621583e29c971a1480440018ae20002423c6670c1e135c1eb843925da171a000c00102d60dfc0c08e911c964e2c37f93210ec2193c33293a91fbe2f9c5ed8bad09ae0f5c2ab84391de23ac42a58251108d4ea615583e525ee0f9c0158e7100f601f40f6830505d13f7e54882890c1e4ea47ef8ec124a63ac41eb8a64a753183c5ce83d7247e21fc45893718d1e3f5a7efc55714c93a2e194937d076e1e544674e4b82d63a447ef8b3d17ce0dcc19781df1afe3a2c8b38e4a9fbf05ac7488fdf02d63a44548860f05123a8c92a8e4b03be28c2748caef15f22bac26b8e910dfe4c8456683d70aae10e491f92eda4ae152a748caf915de183c3338aaf065e35fc34786ad116221fc444923f0e6613d476093711d2100061bf85712752000450e8fdf86e628c2000c37f244607c450e8001167a2f9c0ef8d7f1c9500062b89223051200047508e4b27562cdc4b989770c1e3f7c7518b310aae2c642cd85970d0a3f7423f81b525da10b431853ab83be2a429d4c2ab0dfe0b961728360a74f1a3c356480d865e4df414e88c7101a0b321d3c3a71d6a1e02948d2910bd20f7a9d2c3c507bd4e8e030885b09694e861978a30a73b1c2c2998730a733180c0ed85daa12f20344134d7f84ee0a0457c43a786fe1e0216ccd7f05b21dec1d342d99afe0b6484b83a6a1e305840914be38c1e2f8a1fec05107fa00b284bc385271628c49cc8a9a9d7314f429690f09aff0dfc9ce837b15ee0a442cd85930b2e15fc2be8a7d09aa1c2c2998eb91c4e0c7c95b8731018a23146bf8867212e14229cfc609113d49b6936872ea73b0dfc54e539b895e12229ccca911db628729cbc15b026d389e71383a90756387276dc60f20e12f8e3048be29d1f3b946dc84f91db5389e74783ad1c4d0b669c982d8a72b0cbc1948b0290bf217c396539386fe3ad62b8817e96a70e345214b4f8c5e176a2f4d29100fa10b40f585da85b30b641d3c7810b36)))) (q (q (q (ReplayFast.packedGroup 6 0x1cd455a8ae105423ec426a87190c8a22f23f7c4d50fdd4e0609281f506394da620e930e8a9315642a4535f874a02b286ac2ab21a94d7622292d98dd2154a94ac3d7100549961ba922186ee2aba902c23724c5478e4a9911aa3c3180c1e885d8a3830dec5574f0981a212d43c2c78510a51dc60a584fe854f00041538ff68e5312bc3da42a780020a9c39483890ee13a2e80e91008ee31dc42c685930afa15e47458f090a6629ea8ddc6771f8945f61b5917d047e18ec3a4517d86d60ca438682a11f6208fc40e8749111218dc2758730a27f1a644514fc58e9623843ca88db10c223743fd900d04ee0edc12e833106661e340548fc48c8346bc0a786408fdf1c643a747d38e5a13b491f4729854e0e24153800106d619a43a488db102e222446a8f6b11c21e5414688dd113a3e9c394836b04760a0434783512336146c137834d0116186430482a3054a05cc0fd87ef0fa544ce02780510c0144b634493ae8ffb05ac1a8428d86521c3415083870ffa4e741dc83b705f60a34992507986661e327e2c1bf0bae1f6c27f92d90a0508fe46a8f6b11b6222440b83290e1a0a843fe8fb1273a1cc417d823f0a6e478a394c36b0cd21d2446a88710ab241741b5855909ae19a43a488db10c21ca446a8f6b11c21e5446e889d1f4e0dac140868f06a2466c28d83bb076e010c06691af0c2e1864199912c9d971c348dd42a7854e294415380010af23b2a7c7c32927393b2e7658f8f20f23f1446d888922660cbc5165133a73a15f453d509784ee286283ccfc511aa21c48a9816b150a41262ac915a9f8b44043a5855915cd3e3e1bb8a189dfb09dc5564ef184ee2b9a765c399147e0ca41c28ecb11c21e5450c837722493b2e8808a18985b135c6164ea38e1a0a749334e8b8ab22a1272ac1610a590e9682484b4854f00041538e550cd23a2c46e874922020e941d887710b36164c2be85791c6214cc56c4e9f839e080a74bc37b22353a2e44e87710b36164c18f82810a360a443958e271d51395615380010afa15e4509910111b622249ce8a74969b02fc82681be9687050c912478d810a034c9af42a7969a1e3400082a7168538ce1d483b51c650a9e2ac86690e8e114446a88711e8e1a3c26b85590c920a9a5a1c0010cd215643a388db11124e745a14daf8f461f7a5f1d18b024d2d7607b811a8baf03dc0a485d68e5300cc01b8502887f215c41983d8854f190c21f843b065e19a43a388db10c2237444e8fa711aa1cd49c0851b0502185c39587290d5e13f427f880707b203e44188835054e21540e684b501a209c25acc6090e121cba5a6c0010cd215643a388db11120ca49ce86690ab21d1c5a1c8d510e24174240485f8d0617723c6c0010cd215643a388d510e21e342bf905d14ad1e3600086690ab21a9e3a3864b91aa21c44484641883a44b22edc68d0d59150e2da913289e71fc43c6445587ae16cc21c85570cd6417c42488a320561a9c23440018bb6217c34280010a8611542798daf0c960cbc320935286a30e2411d835087bb1c041ee48218e02208259dc723210522de33985c6912b0da457d47fd870e44a22edc58d0002150c22a84f30bb6217c3fe864b065e4d4a3fec77f15f20da47008b5d05522eb437f873d070205fc3b08be70c9e0f5c1488be71d324bdc92986fb1d461c8c3fe485f8a862a723ffc5b50d26228a173cf3f05cd137e26f86fa8ffb181c5f547f78d263f92358c55722f9192e59f877f1679176e2a185db0c831dfc6bf45db8a8609dc57d44f397161dfc5c444558a861a943c0857108aa217c27985430502176c32042b5856a00b22edc6a50f0222343428451155e1a3c336864b166211142ba8b290e1614cc3588b370dfa176c9328fd68bb7180c30485db0bb22cec94a87231f8a17fa325caaf0cda0da4347823b07121cec3258fd7115e22b440d87f70ffe0d3412e82730dba4ee43d9464b955e19b439d86030c1e182459b8b3b0dfa1c8c2ed81db252a096c2fd87f50ffa1a8c7b58b23069a10ec36e864a8c830a0422a885f09e6150c35287810c822236197935c8c832c6434793a9166e05fc1b286810dfa2c64335868f04760e24557888d0c821ab41988333115e22dc40d87f70f2a0d3412e825b07760a8c05491e103c9223630186090bb6176459d92952666207e39185fe9023135489f42cd90220b3427b84fb103e1cca406c68d10192046408881320be233c91f84f50e65221e1eb923e8ea30d9c83c44558a861a943c085710a861a943c08b0308a919061c48895076e1b648e0882888ab150c279885f111a1a943c0838105521bfc5a182e903b61d84332817f0e761a941488751110e0da411c8ca104b61fd43fe88b70c822e8c34786af08aa3f92320c60f0c812d0e37f87610c9a05fc35282910ea2221c1b48b431d46494c9028e9909ea3a7a5a1c60317c61c8c2fd838906023a5a3a8c75106d23a82446c5430d4a1e044468b038d0a36ba446c5430d4a1e042b882890a861a94446878107021d46566817f15de1dbc56b85770ea22baa446c2890d4a1e0437f8381110d20862ed82ed0c06045c41048878aaa4c840bf8acd15de155c30783d70ede2bac91f8ad720be16044668ae110cb1c2c7c7485f8002150c52a46418cda1724447887f0ffa22c412d86410d59212e3fd825c9043217c28046b18c1e1cb4466905f113a) (ReplayFast.packedGroup 6 0x21928d1c3712345434e1f990d2a7e7199c4514b4f887638ea2f4c1eb0bd22d3a9f8c0e101854fbe2ae90bc856b0acc15a53eda2fa1d2a9f5c7670fe94fa633e87790eb14f9e1978707278d3fce33c8ff29da7389c76953e590364ea419e53e38cc2154a9f0c03d00760bba7f9c695086e47527d8cff31f614f7e7b59246a70705549c153dd87221da2450c691114143368668768a69f1a6c9a74fdb9fb622429edcfa32126221a9a7c61d269e176292fc67107ae10e434e867d112221dc82f88492056180c92f53d9a56a0f9a9ebc22f22454f566e78f3509f23c728a3cfe1228d1b8639b86e0a6db18cc9b6523589aa48d29e9d17d047e1d2a7ddc66d1f7548d691a91418e76206c8a053cf91aa3d047d153cd8e4641829e5c60f247e13d4396523ba47623529e3c3731e754e9e1c587070e6e0cbc14f836723a6499c9d0c81d27411b868e986e1117a40949d0c8e924d1474e32291d2a73f3bec77984f91b814e5633b837721f54d4e216929ca4cb088c14747f78b6a10ec3fb5251816e121291ac8c7273948760c09152a41301dc90451e385223b0a8dec685237947862998ee6a383222443251bd8ae60dfc3af51bb830213928c7c71f0eed454605b828ea2834ea445d512589ae1564664500da01a4e72821c67f097e4f3a806c31f246a142a7d8c37716e53bb69d890369c6710a41f34be381ea05045f14aed95da181c5784e0b84ee4d4a5f4caef054d2d4e1b48aa695df23144a9c70d24a1229e39d82a10e1a46f415348218552048419b82ea90071a842fc47fd85024e9a3f7c42b07cd1a9e45388028bc30a042f0463789ae4e7a2f0c68f0d5d139e01f803d0bc10b6630183fe854f1c348a8412589ae410a084c3771c15000616c82a70efa000435381090992158433f8445090a029c23f9087016a15d41b5834516a61354299870b09ce236c46a886b11123dac9ce831f0c6e444c37c86ef0a160e8409283171c163ec231bc36b0ff9139e385853309aa1fbc1e8836b22021d24845895315de0e241ed863705360a7c5578be9063e20840f4817b005a139c8894be987121c2c29984d5273a231c46288cf1036219c3ca8351076e0ee413f92e90a151fbe2ba836b0a7e0e1c8be87ef14fd1d4e26a8be882130b642ba80010d4e0dac153877d0ea6236c46a88e111123dac3ca912506660424566838906a2382c3c6900c82131a9c1c48001054e1df435382d90aca46ec2bb857506d61d4c46e88db11aa3dac44488e10f2a449419493a9231e19d42ae83450e6a1d141d08eed0706042421a8e329f2b13548a04e3391aa3dac9d488dd0476228c34c8a7282130aa418f90150e82154c2cd86e90dde139c7198f951d5646dc084518f8cea1cd47d8918f16a144969ce8ae1071244928ddc16b00021a9c153877d06d61d4c46a8f6b06a145b62ba8b96a2cb132483cc67f1f8b15847a5c44509092d4e7058ae08d4f165c00082a70efa0b64353856516a619fc2228485014e2874705c677220209dc11b884b909623725a9c001054e1df416c86a70ea6237446d88e10ff622243ca8b530aea29fc9d0939c96a70004153877d05b21a9c15d8e0b0cee09dc11b825d014e0b642b282a70efa2d4c1dd81bd14aa06041bd81b696a70e145a98a55055206041bd835c9c172b044a789532382446a3a9d1011e962b32353c36506ee2b044a791e285b31a9c153877d0ea6000416c8ecb1c16235277bc72d09ea171a765d10115d5382e11d838908a20dac7b5835115d619dc880827711ba23843fd879504ba403483c83b68ea7000416c82a70d4e1df477b855906d61d2c1a287450ade1d4c1c18e0b0ab2135c7654ef780020b6415386a70efa3bda099c13309c6045277bc2bb08a2287433b823906d615643a588e10f2a23547b588dd0ff6135c1c4835104ee40347e2825d00a61e32765c36b0e9623547b592fb06d625d45578389047646ea703c5b522c93796299886523c213f26c5c8610e6a16cc81583d7117a1c9c27e4cc986d60e1c76542d985b20a9c3be8a8896e70e3489242d98d4e0b64153877d09ae00042ac8ac12202236c46a886110e22dcc2b7867f20120f4427e85330af62dea5b9d08516e50b6616c86a6956b1c9485342d980020a9c3be82d905622ad493284c90ab21d2c3a988dd0ff615bc6648385143a0d8c33b8235243a029c13b825c999315643a588e10f2a4e841db827714392ad62b784d700021564153867f0992114435282bb06f645b43a58ef711b621843a990d51c161984121921d08fe02dc1e880c109fa140c6c5841b029a03dc06884bb02361ef442b475391aa21c40b5904885b30a9c2b784d70002156433f84c90efa0b6419d939524ca1d2c76488d510e21d4c7038ab5054e1df45a94ab58ab21d2c470879511b64e5426b873507720edc19d939519922ad23a9c16b032e1d4a16cc56f00021564153877d06f6379416c8b531dd90b6616c82a68d4f0a9c3be8a65054e1df43538a88a77f056480846a780020a9c3be93b50d4e00027e2c2371f8945b600082a70efa37961bb8a1c9b73192c3a540a98152175a55ac2771569332606c8cc911124e748b693250bae37947d28db88d4f19d435353b98a6e4c3a9dbcfab220d4ed62ae855917394ebe24284c5898a121a9d6cf6b27511fbe15087eea7571a8c2fc53a98c8a1b741a64fb186d6)) (q (ReplayFast.packedGroup 6 0x2b7e82992be90f719fc43d4add8efe1b2a56dce8b20e52aae21c88a2955316eca0347f78e721fda4a3c7411f0d232e1c893848bd71c3c2f542b385664dea17dc56b06fe06041b086eb05f6232a2f7c0470bdd229e30186070bf22faa44fc6730c0e45bc91e90d690071c6c401489589921214244920d08864d34944487b89921b3a413c4af09092076513855714450b3603d82cc902f18243038b348edf0e043b7477b8ef620562b890e48edf15c4a1c450d8092011428646a790c222246f2439f8d02139a1c3c4f51b890d3e21b86a685f719443b042cd80e61342146ca950c122a6211fc34f05f60a843868329070e48d4166857d051a08fc1cf857917890e7e17d838727d90d3e166834f0af20da41b5828d15d10d3e1b582cd05f200042be828d06520a8426b8a7d273a14cc46388a71b6e333468f8a9502ce43cc29e428d859a15e41a782fb05421c341948387246a0a3416687790cfa15c43ad90e50afa2c9456c92af17850d3e14682cd0cfa1de41b282fc859b0e1c16682fb27a61dbc1cf82f900020d3a1cfc2f900020a341c38329068a0bcc33e876f0ac61d6437f833b073e3b5a3b7c76f04ee0b3417d82f915d51dbe16682fb05f2380457542cd85f20ca4179836b06d22bec000881710390a3614685790ede0bec1c382cd27a62a1a3b7c28d0af20dac166876f150e0dac17c8001051a0b3419482a1068a0bcca088a95073640a23b7c36b059a2a6231bc66b1ff10a361468565051a14fc166878115560d3e1c382f9068a0bcc2ba839f179e33e426a8533114d0a36166838705f20a8431b8555069e2f745ed836b0e96458446a8815104e231c7b5828c8c6f0b343c082f9069e2aac5ee434f859a0be4892889505f50b3631b85790ae20d3c166463785f200041a78637070e0ca438682a1103a48d443d856321ca227c40d91412252134c0b585751eba2f2c5e68bb10ede2e5a44fc8c70aea251c548487b85f20d3c5ed889f15d520761b2836706d22bac2b1875d0dfe2aba1a7c32905f20bcc40b82fb89ae0e1c194870d05421cec91a9141102a209c17d83b9076e0364992887b069e207445e86430a99205e00083650ae2205a31bc577155218dc1c38adb06d64f4a56dc2f90afe2f72555c38706520a84179836b22fa33248b08ee91dfe231ca17833a955315fc89282f9153a18de2bb8636928f4df45e646378ae218dc166c2f900020bcc194894706ca43941c382a107020cec7748aa9113e2b8c553860f05992aa65e88ae7283e2cb24a3c75d0dfe0cec766836716a518de2b884d705f200041c383290e1a0a84179881706ca450440a8827118e0bec1dc83b7273a0a9c0de80d90a624c942d886370afe15ec25e8b96902f3f343ae86ff06763ba4766855706ce0da455143938cfa1dfc17ec5710ebd0be6386941311d2205c1c982a10e1a0ca417c81f511ce206c83982fd111250cc9d393550c0615c40bf8adb0dc61bfc55489470c0e41845554adb85fa50cc47488890ae205fc473881b20e60e4c38682a1068a0bcc990875d0efe2b6c56e85b326fa4e3c5734add8ec62b1c571938f0aae0e7467b4adb85fa23a4444857128661d743bf817f06524e74473881b20e623bc3ca8817072615d4a188adb26ea2b724a3caad26fa2aa2322c67d0efe1d7a17ec2fd06a70dac9b642fd91ce206c474888905fa0ca4839939d15bd0bf6a2182a10e1a0e4c474881705fa239c40d88890a0a0ca483982fb271e0a9c32285b70b7214dc1a9816f02da04a43e389470f0d510ea2188e911120ca49ce8a7ca887239c40d857520e62ba2a20c69f095950fe3358acaa87b0ffc53b51bf918e23143c78f41237d0bf6023804505f950ee39d86970476228aa1cc6ff0eb9507e150832503be491c1b6941f10394e8644493a0a5db19fc264843308564bb49445437952a4974547536d8e1a4db2a1ac60911c950ce1b2870d05424742a18c575051a2b72a17c2a709d613bca1782d71b9d50be19482a709d63ba2a16c695163d50ae34a8fbea6db0a841c9936ca8531ab435593350e59509e08290f0a84b1a6c2fe54238d16506634a8a6ea6d702d42238484910f221c91e936aa8171c046f245678d0a159c3af54018c6643ea31ac4d70c694ece00d9418a47716cc9d9463d8d36500231ac5590c6907be091807903dd18d6a0586350c7a48ec3a354218dd219442a953598d164d62a0fc80f0595507634d93f4a83719a43a3541980ca048aa0bc22f1f2544be2d9912f220d50562998862a8270e5c3b454119b6e231c5ac48a58dc6229287fc4370d5643fc24950d38876434aa07d0bd1f7242c28b0c81b0f1e45841a654018cf65002a06c68b22114ffe11d93fea4e3183c938923ea76710dc9d9540b8e6a22ec45e88e711b646faa04c6090bcd3fee3838ffa916722cc7b48fcea80f16f43138d2aa7571c8c9d54de589aa3792a02c69b28071c8c9fa51d1872a1a5c11d91d08fa7183c333870711d623a43e9905f11120af62e482bd0e5d0c6e1c0831a8fa7183c2d987070e6e23ac474905f11121f4c45e475b8dfe0e043ad54018c3a1b2a9ffc699086e3f9289fc43b227d3ff67fe88e8a7fb19ec2ec51bfa37e1d1a1edc3db079d49a67a08f6b24d14fee30388c88bd71a442f5508f86e208e433b908ea7f30e543b453f791b64fd6385853309aa21ac444850921fe) (ReplayFast.packedGroup 6 0x15340b5835d21aa2b2c5798385046a194c264869721051e8e37f843b15962b9456a45cb8dfe2b949b68bba89d7239c2d9938f09ae3f84474888911d6417c396872f1dee13d431c85cb0a9a085c0e581e1020236ba0e6c8890e0e1cdc2d9860727f6433c3968ef709d613d431c8673117a172c0e691950fbe1fa43d18823020215342af4ab985ce4a1437f8a531572155c2aa82e70dfe1ba49578a86957322ac55882e70dfe2a6417386ff14c617342aa8ab309ae0b9c38386ff15ca29c421d8ab895cb132433f870115b34f4422090090f123644a204ab98ec645f44738fe10a9a05ac8ab4ab385ce4a1437f8a528b9b0b9c94286ff0b9a294a558d1251ff5173617386ff15722a1a173d2850e0e1ba47a782e70b9a15549ee88e70f1e440455891310a662acc9918a1295731ba49914ab395722aea558cab10dd24abc55945cd91561c1c3378391229d0ff677b910685cf4a1437482e70b9a2b64455866f0e0e181c80c83fd11d623a41c2905f11123bdc8a74ad9a646293a2e6c2e70e0e3d3c455866f0b9a453c3b488eb11d2239c82f88890f1e3bdc303910115c9173617387071e9e0e1454183fda032380c47442e7872222ac383866f229e1da4473878f220215748068f4f158a22ac383866f229e1da4475905f11d2222477b860311ce1e3c8458365220244942aa900d05e63d3c37586e30b9a1cc418f8ae70d3619fc264908720c24fd42fc8ad926d607fc173811f07f9173645587070cde453c3b488eb20be23a44448ef70c2a184c30188e70f1e44048928f4f250a1cdc2d982bb0a6e13ac27a88bd0b9a00d40e581e10fbe1f843d180050f320324542936d8dc61a6c33f84c920c24994366500d8dd24034991c565255d40363b183a1250a1c1c34b839127ba4e54474900d157315d455c52ef8aaa4abe0c093e321a94a1638388ab255e4a1417c86ff14821d8c1a283a125dd380e4448fb711561bac37193fb1c06435a977c7070dfe1a5c97788ab201a4c8c3398a1aa6471bfc455870707163efc47585b314fa50ec9918575150d4c8e21d857b14e14bbe1c588e922d14abe1b586ff2781403629984d520194a1684588d51e824fe2933ccf711a9406e34b901aa47b1c1c7fd919724e53ee67dc876a8c93196412286c900564d32125c649049545e62ac8f470f2645e2287d3810a1d0d3e1eb834ea46b08ec89f5221a10a156486551cb8c5a1b42281c4d707ae155c28151c98fe21f9c8e4518b81ea05048c5519183ea3de28b7c7111e9d407626b901ca1a71374942501d8ab24a127d8d20901e213425e1c56f1dfd2df639a85b30ab244fc46e910695c73ec48804ac786d60d4480e874891572b1c46a8f41200a22aa563c6e916fa2b8c8b78701158e444c0b58a4d115645bc5d7c36b1ecd2b1e9f78b6523462b1a5becae311561c1c8b787011e9e434c5be4ae38e0245bc45593ef0e0e3d3c88091cb15c52af6213822d0c6122ae3718abd24421a848b787010afa15e4455855917864fd446d910115c522ae91085790afa1b8c55e86a122de1c045d78bc327ea236c4558ae2975f48842bf857d157a1a848b7870109ae38ec5d79191250938ee3718e3b27ea18e446d8746a1a7468c5714fab86d61d2a79ecc651f564fba35dc6bb0cc52af691a916f21a61c1c9ee88e70f1e4fbc40d869707224e5438086e91e9e2af45718f3d158d48d68b790d30e0e4f74473878f27de1a5c1c893950e02472c7a78ae2a1a7434c910c7011521472e3749119158d46ee86d93eea1a715fc8b78701151615f42bc8a7714d6434c5404f3d9e7a444a806c6e310d62224806517d8d2a1d928b7c7010dfe2a3a79ec16b1e79449647588e920be222489251618d4a1e028a0c7630001092e125846aa2531f4c7fd51258e0e4f2a829c89124ae456281ec0a327893fe607682989f0f09446aa4f69899212227aec43126453a8e197872e9d170a2431b4e01853a22ea6e2cf4511cd36de4628cf79e824f72668cf691135333611181d504012fa6106903c97bb10ac01f804b01c640c25cec1c725dd2dce75f8db109f23aca570c80f1112472c9cc936493770eb476b488781d20a62054c23f110e02a44dd837f161d26ee054888705e60cec11f89bb0c060a741b283290e1a0dfc5608ae12396202c40988cf054e00046688ccd100e13ac5ce4ae183b6077c7de8b8693770d94194823f26aa233c3ca837f16e62b024bbcbdd15c102a6000888705e60cec1948977199a26ec1948ccd0e6a0d940548ea311b644043a58ae10ab22f762ba8aea81530ca45948aaf0aea2cc42ac8ee9033606bc0d681a70ade38246a48dbd1c5202a458c49bb8e6a0ca429984d5273a2fa4463878f22022aba4bbc001110e0d94179833b167e2bec14e83290e1a3344666926710522dca443c88700020bcc19d83291d9a25dc1ba837315f525de4438b3f05e60cec194800124423b32443c2f306760ca411f89bb110e2c3c4b9897717962cc42ab80011739221e4dd82f3067600047b98329047e2f742b1875f0ca619f417d8b89110e2e1a5eec00117ba2bac1b98ecc97bb155c5cec5711dd126ee11f870d19ee00045ee8f7316d226ec4df8ba3223616cc5ce8acd0e72135c369c3730da533de5ee8b189993110425f847e97bb00047e64bcb85f615ac8dd4b5382d64352592c4bf0d3e3ffa574c4dd20a1))) (q (q (ReplayFast.packedGroup 6 0x7240f042b383961b5c06188db1112219443088dd113a417c45582e105c60acc33786ad0d5603749bf82150b8e0f5401a87a127450b8e29b87710e650b860e6855905c22ec42bb8bc685c307342ba857b176d0ace0e689e10af627420e5c8ab0cde030c46e905f0b8e0f4c1ea937f006a236c4448865113a23543d08735039a16cc15d8ef70e5a1cbc29b84ed0b9a44bc0e582b305c23f2c35580dd087a0ff425a82e310ae27843ce443da6fe072c2e68035000a1e6c3f38fd703c10b8e2bd82e287fb1cb429b8735124a1aac06e803528521e6c3c187e7087a07841238fe485c712d44e89038856704cc15942e182661a3c159c1cd153504ce06188ab15861e844558ac30cde04cc06181cd054e2ea438482b3110a231446a83fc8567220c0e68133054e2ea415980c322da23942bb8b8e85672b0c09980c3039a22ac9da910711ba417c8158a6483a30744122413382660acc1e88aca856704cc06181cd11561bfc2ba82b3179e21944668afb20be22da159c5750a7e030c0e688ab0dd219bc2e3887f20be236c466908b10ca44645bd837112ed04ce0e68a8905c60b8425f81330cc219fc06188ab158619bc1598ab085c71bfc09981cd05c622aa275c66f20390b8e11a8a9d0cde2df2170c1330cc219fc06181cd11561bfc5e0866f15621324159c8dd20be14d42e34133839a1b9c372918314e622ac561866f0dfe073409982b3213216cc3758a89156210ec46e88d510e215240b58361246a2952159c6e70dca460c4a386870d36030c0e688ab0dfe1ba42ba8acb07a20acc33785c710fe417c46d88cd2116219488c836b16f50ace5e08bed09d62f3a099c6ff039a2a742b788ab039a030c33f866f06ca422c46e905f0b8e0f4426489fd05661b9c37291830d4a421c099847e856715645444133915619bc06183652116237482f85c707a212248ee88db11120b8c22882b30e1a04ca159c66f0b8e0f549bf80350e5a1cbc29b84f90b9a37246ad804301a240ea099c657086a030c45583652116236c444886511aa21c433782e305c2073437586e30dae1c2454b913305661614544813314850ace21a8b5117622edc099c2b30a963f740b5813293fb111486347a18f4240aa453c36b16d1218e33387fc818722ac30781cd10c62b0c4538bad0c0e2fac3018823179a0ffc0618bbe90c722ac5618863114e07344fe82a70c97192c9f749fd8c2a181c30982bb175227fc4fe83d709ae155c33793ef1e7a237446d905f109221846c591150d62140c27e810101ae053485548639156181c0e6886317b22bcc2bb8bbc95e72b0c4558607039a229c43180c31751218e43188a7054e2b0c30181cd11562bcc1ff8823178d2bce4318ac3114e0a9c0e680c3176d218e34d85771586229c153855d11561b8c0e6857510c6030c5d84ad58cc211fa453caf315aa22ac561866f0e6a183c30181cd0b661c043718b4517b6000455888dd172a229c2fd8d911f1a0a445c84b958d462efc21d8ff115f12e466bf8b479d6617147294b4595e60734301869b00024a22579cad5158622ac30381cd17b2135c2ac93b715e641445de4af39156181c0e6860f17d6180c0008b2495ab22ac30381cd152e1ba4889816b039a22ac30786e30c062b542fc869b158619bc3749119158e2e2256ac8ab0c1e073456a8a9a95cb1c2c8734ad58e023644565c4450cfe13248634ac38dfe073454e48638a661c2c4314ab381c64992061c55d11560f5c228866f039a1c04000910711ba212494a8ab30aca030a559c8ab039a19bc80e8a888b0b40745e340c389163c746c883e507ce3c940128077091e030c6cd42a7854e073453242a795660a9c455866f0ab21a8480e8e3b14ae161452c42a791562acc33782a70dc615e43508b630afa0dac5c893f70e912ace37f8a62854f1bfc53182a715662ae62ac8a5a95671ba497745838aaa4abc9da42a7839a29944558583054e441c46a887115724122153c57d07320a9a2c1cab30732160c153cac30a6622ac88388db11120a9c51a4ac3968a0ca45718ac28b0722ac55983990b062d1c194910711b622249ce857d17212ace90e8ab2957305ac8a94ab3915619bc37186a1220e236c9fa8a5914b6161480e8a568fd31c1c3f448b98c0e22e2411c53310452ac62ac910690470f5c9f790f918451fa68b592728f47181c93747a1a0b24fba31fc70724cd18e61cb940c8b9b185410b937e8b970dac5b5453587a24672173c6731fe1073617386ff039a173429a900511ce3f84448905d14e2298c2b78ae48a6b40142e681cd05ce4a1445586ff11ce3f848ad84d70a8a18fc31c85b30e0e1cdc47488bd02024174448888911d6227482f876305761e0429a8bab0ade2bdc8f145358c1e48f435586ad0b9214d406e84b50396215c9be87a089d714cc26a810e839b0b9c4558ab10dfe2a6438393dd1566155417386ff0dd24abc0e68557150d07361738ab30dd2155495786ff150e0aec455928505ce2ae417988e911d6417c44b88e71fc2073455988890aaa1c1c37f86e309d619cc77b86030f4610d421d85cb171a2e9c2bd941d1729172e33f84c924a2172a3d1c8ab0ce6135c1bd87070b661bac2a6816b06ba0e147a644eb89ae0aec455928505ce2ae417988e911d6417c44b88e71fc20734559837b1f4e155438386ff0dd61b8c27586030f46) (ReplayFast.packedGroup 6 0x16ec2de900c8c5733d43158caa99eb33d406480d5019e362e5fe92c1182933d664a820f1fba33d400a8c95008e00cc2dd85bd201e1e642058d8aa01f19740a68cff25ca0e6c86a833aa01b4c1c6464fdd82b2005464a82631fbe32aa468c5bb0b7a1a9435486271a0518ae682822f02b2005464a8047006616f4468862b1a060ce498c821319fe05343cc80c91fba33f47ffc6c7052d3f7637b85bb0b821b9c06d80d718de2ff49b18f7a802b325400a8fdc818b036c0df4015802a05240a68fb318dd00561818cf505e61fb401985bb0b823ffc80480151a0603140e38fd1a39a3212062c26b03f630542f280c5095633ea00acfff060633d40ac8047046609ac60a8263018232ac00a809305ba2ff42058fd10f313ffe7ff9009841a083c801cc85171a32aa7ffc0c900ee011c2dd85bd0f32362e6c593071a053f7617987c71fb93f8e18382f31fbb4ae46204fd5808e084c3cc4fd181ae032c67e8c15009617b2315c5bb0b7a102c6c5862b1a05362e2058d8b08263f265e68cfa9f5f3ebc681872b1f6733fc2d68d049f5f16ec2de92c91a092eb663785af1a091b0e32d864f175a470a315c2310d8618aa7afc14902353cf612991949def193c37392d0981f033406c8c0e9d971ab47e485c6840b16f42e08223040938ee01d85c10b7e026c082802c9c1716f42e082270409325e64b8d069b9337246384e039c06107c20e8d109c0746ac68e4c979a2e179464b4dc998c6179463c4daf88a20f926c5c419083e33fa6adc5bd0b824a5a5f9cbfd180213e45f94c8f9a5634142e28c8e97672ecc63c4bbd8cba1bdc5de4cdf8866333a579c23315e5333e1188632993f0cbc7054c3b97fa118c67e4c2381d240da5f6cbfb19ae118466f4beba54230ea5f4cbf518ce093c6304bd995422bec1b48b8a979f089c1014bcd8b7a16fc28e8404978f16f42e09000978310a494e4bbfa0f6422a5decd4106c12ede2de85c12002475a5d9d2ad18c12e9e2e085bf174d2ec632786e7034606943b04bad834a11fa5d5cc8f1972093c6024ba9991e333c1638c3a974f05ec80a4b958d5232e25c8cc9f18da31a41d78c66971b16ec2e0936296fb31e49698c6696f7196c2dd864f0b7e10a45a8c48507c92b7e6378bfd18ae034c0a48ade969b042c96b4b45886618aa579c4310c652b3e32986590d952b2e3348fe28bd740647ea85ea95873c341d68e42856b0ad47af4abd8cea182493b90bc93ff0fcc79249e18d3e01440258441201d27463848fae92ef1a547e849258d421c6c89948e380ca01a429e449d8d3e194424e86c8919b00f498948c9846e408a455d0c5017d095e12b80aa914f020c5a6488385ee07ea436c1032275219e028932e90c74d7485d47a382b245ea3d0c38b248d1e5e97d879726dd1dc622084bd09591d3e2ad90bc8e033fa47ea88c88dff108c20246e18c06239229ac7150a691b7626a87110dc107fe0ff93488db70e04a1c46d789ae22f236ac5b327e51aae39d874911ba23549d692348c931b6c36a86dd0e9d18ce2de85bb0c59184e11c83710716238a2e6d0290405171e33487488b0b08cc19f4583818642cc100822505d1152e11681ec856f0adc12083628a8b08948d4453781860bbc175822b224514d6349886c830b1d540c286ac84db09b47d944ff812a00b226fc74109bd13b61c5863328024d443a444eb818600f401d82ec887b030c91c811f239a3d8a1eac0c300de00f401d806d2719091e7c68601157a17ea061c8ab07aa1c2c26a8533048e1ce4061866f0ab22ac489788dd11b6235482f886110d6222443882e309fa13fc398872d210a0f4c07c814b0c0e0a9e284900307ee0bd49088126818722ac37f80c3054e183c54c42a781860f54299870b11561bfc39688cd113a218c54c410f847e2902061c0c30efa030c12383d50a66135445586ff21ea15fc21e8b8d021e0a9a21ec0c307aa091c34e853309aa1c2c380887b2512132411886030e5a231c4628fe110ce14241f4843d086a110c2a2934d0aaa4ef4244443d8d3a4a2443d8231099219fc37190630dce1b94331919d269a10b4012802b0c5a43a41cc8648848f091c37f8a870dc6030c27586a1087a0f542bf93f511b613b2275c43d01861bfc27585350afe2ed229ac3d50e1614cc45586070e5a231c3c7843d018615fc276d101159d13ae2bf8bb2887b22ac1ea8533039a030c3718579150613ac46d843c89d71a849fa443d887a030c2bc910114250a9e37f82a7174d043e349810e87fb292c11f8a3a87ab0f541fe88ab09d6030c2be80c30af229d2239c04717d10ff606183fd08e510f606186ff0af22a1a1fec57d01850f56061857d0dfe29f2173c77d20c50b8e1ea86130b8d0b8634e8ffe8567181c47242478af2030a0e6c70b07e61a4c3d141cb8b660b9a099c73b27fd030e0e686ff153a22ac0998ab1039a3b2c45580c30f4204cc8459107039a1ba40e58583114d072e37488ab0266422c0e6910106d6446456041338266073454d80c311b6222443281cb0d1a0734123857b14e5091e0e68a7e8397237444e80c30396236c444855910ca07347eb89768397237444e80c3115619bc15986ad0d56037482f937f042a072c36b85c707aa00d446d888910ca23544308735039a16cc15d82e3124a1e6c3f382471fca10ec0e6897701863f5a123c215048e)) (q (ReplayFast.packedGroup 6 0x4d3417680bb0caa196c32e86f70b7616f43d584ad1a1a1ee446884510316068c5d88c5919b60d843c286051776293c1b88ad28f0b2ee4568837116d9181620e80d10c0a1e1425b47b98f722342176c5bb1b22341a0bdc00302f62acc5e082ed0b9706740d085ca85db4d4c5e08d1708260fa4619865b0caa02ec25686f70b7a17043738ab92002325c45a8cc5171a322417682c7163922d62de89cb186600fc2dd85bf116a10ac68883e509ee15bc68a4ab98066345c02180bb195e4aec10e93611a2205343ce87a90b7616fc27b83e51a2a114423d882d17fd2a9e2dd85bd154d2ace5e08c72954f1b1483441f1860e356a0bdc003081e05ec0f88c7726a612bc06885bb0b7e4a741f2845108f62fd404180ad0f5e216c25b86a524122df20f8c17b03e2000a552cd1b0a0e311a0f8c65b07d2195405d84af095a16ec2df81f107ca1ee62b785ca83e3197437b85bb0b821b9c0c581a51762068c0ce836119ce30dc8e785bb0b8207c45528c8a82f70fa4257840f000615543dc817b0b96062c0ce8c27154e4a72552c2c9160e2c841b88aa4954f10ac27b8c5a8b97196c2dd864f0b7e2d420bdcc4b02f603445fa808308c64d7a0bdc5550cb6195405d84af095a00fc32786e7032e1d84538865b0caa02ec25784ad0b8216fc553817b0ab2172a553c65b0caa02ec25685bb0b7a01a4033804f139618b46e445cb832e31b44e38d410b9523462dd85bf07c91ee62dd85bf1b5e103c06884b510a61ec498147b39a562e5468c47ab8b763642361c2f712fd18ce2cd8d1882ef055c8bd4005891e1eca001c0030b263412001c0030b2e3412001ccff0c6631bc0a880051a02000c6188cfd01b61b0c62b800f032230545fe8c3b02ee20b2361c0050c9e196c23f86f51a02000c618816b0aa61b0c0d48ef70d8f1b1c37fc5570aba2a1a363cab914c51b0e319800518de33fc0a88d0117fa30ec3c646338b363412002c00318620684637800502a233fc2cf8d04800b000c61881a118de06ac5fe819518ae06b466b8005256118ae37686f509ff0134028852e880b019c034863284a3012c8a1401582064bc2007c04b1c75001e2de85bf0dfd001612982512005000e00180151986086c10b9002800718ac00a8cc30296000c62080f5000e046c3618004800f005466185bb0b820aec468400581ea011467e80151986052c01985bd0b7e1ee43df87c50f3e102c646840f19f61014282812b05e60bdc7058c94800718ac67e80151986052c019804d0d8e000c3df8007000a30540218799208e1f843d58c85058e097c08d8c5701e6003c0f084ff17fa20b41298c3b1fc6335a27fc5c10b7e00e427f47ab8c5633f400380330d8e0054661814b000a30540218799208e000c3df804d022e1bdc2e085bf0dce00f43d582bb05d6046c07980f7005a315c04a8bfd201220b23d5cb8d195616ec17882651929001600187bf009a0054661814b0b7617040028c85007a2d3462b80f702360aec0f8400580061efc3d58cab0c5633f400386c7009a0054661814b00660b1c12f811b18ae00140078b4d0f3200e43f08bfd049e07823d5c01519862e34642825f21ba315a003c0c901a2035c6c540038c561b0c3158cfd0d8e0054661814b00661e7c0238c95000601f443c4003806618ac67e86c7002a330c0a5879f009233ec00380030fca1eac42085bd0b7e100c5e6848b19fe12e427b8d01154e48bc0558c8517fa2e340d281af17212a9e0218c15008e32541448ab319551b1e205841b081e3f2467f462b802a045c37b86e70c560bb45c68cab19860ed45d6462b802a330c31586c718dd18ae00a8cc31f5e308c642862b18ae03dc00a8cc302962a9c08d87bf0f5632ac5798bfd049e2b7a579ccab002a330c0d18af2984716ec2e081f095e70ebc66b4adf810a03540554aa7802a330c2dd85c111a30b1c0f88c848c57005466188d118de18ac162818d19ad18ae4688c6f002a045c32d86f70c9e17042df86e715be2ff45798c8505da18ac66b8253125624a40c7817b1a02121c553855715452bce2dd85c103e2005437b81170dce0bac315c8d10c552b7e468818b18dd234600a8cc30d8f0ed46828cab0d8e0a4200acd05002a16a42d18cff09ee3402315c18d18dd00565798c95184632ac1328c152586234400a8af3192a308c655820f008e18ac0198bfd19ea2b7a468cc2319562bcc64a8033008e1b0c107801518de052467e862b04ca3054468879d10ae42bc71f4fb388c602ca00acc231956005436190471fa22ff40d28d0109ee3eca7e8c0a719ea4af40598c571876063c6804cf58b7617041278fd0984700543f08af3192a308c5fe900d18de2e3467a8c84a01b2bcc64a86c3008e18ac0198149171a3214106930e9ebf03dc7af500998763f8e0cd8d009fbb038c81b4d038b7617040f64cf599ea335c12992ca99eb2ff400a86c3208e06340d38c571a0230ec99346c399fa034406b80db182a2ff43618c6e95e7089443c462b881633d200ac7c7002a3f8c6ad40158f8e00cc64a8047002a18ac620814120122bcc3cc8d03201a33f2681c62b188203d47ee87c7085e108c6818cfea01b037406d8cab27ae31ba7eec62b18821f1c07a86ed0dee1bcc2de86e70b2233fc95490a91a0747c467d4af3988216f42df840b19ea2bcc681841319f6101428288be99eb) (q (ReplayFast.packedGroup 6 0x421c49943d58c7e44044a043538c6a0d4c5db8697072e1c4c179939512520f544974bb79fde1c4c179806d00de0aec19f88e9111200ec01f83250e6214c42b28c4e8c6b2edc389838f0c6a1a5c9ca89388c6b0e3c3898635053a1a5c9ca8928976f1c4c1a9838f17621a5c9ca892e9763030c83b4bad8ab236e25cac949073e24ea5bec38f051240cc94546ad8d161ab25bdc039007a00fc7268d431d62094c3ab8e9896a31a2c7eb4b4da27241647aa4983807200fc222856925b9255601e803f1306262433d85dd242a180c4aa872e95a30c7c56843719eb61d241b889589673258430789669667011486043d585560f5258ec38f06520eda45ec5b311792c1e230882c95e712a49bc495586520cbc4aa4adf8cd240724d1c99b073e268a569c983073e2632568c2a909d52a9e337867712751cce86d87328f83077c73247aba376219226fc72501860aa426f478987ae3d52319c6691fd90e7e37e839e8b470e04254c0c305524f8218ec04f009a1be4377831c874b20b424783a484a300c402192b2822b0ffc52740078126000c0038115187a06940ce8c4709f63092102c707237e1cba08ac0070126032408a819d040a31cc06892c1181108160038115033a024c2cb8c7a822b001c0498003022a062c0cc86331851045625480070072024c02b80c900060f4437a86f70b76170408a82510b4630a460480f501a2033c6398c67085e4d8c553820518c22ecc6318789035e31b4164811b0f824b823c4c0931852000c319c4fb18ed168e37a86f7022a12a400381a51762168c06885ab0c65168e1288c07000609440d284fb183912a600385a3034a000c2548c3509f6346a319c6f50cb6154c00183d10c9e11fc3638d148953000c25484f5186d168e0498c75095230a2128c0390b8216fc12844a989f2000a003c789000e164406b809318e616b468c40078f12035c04986ed0dea001c297857b095218cc63940078f12024c00387ab0b462b4c568859918792b4e2cc8c748b47000c1e8865b0c9e121c2d285a318f52b4606a8093000616ec2de859918ce31c45538bc70a0e37245c983d717911eae3c480d7012631cc2c78d11000613d468a40078f12032c06b85bd0b7e001c20484ab18311e263c4800301262fd41e8859517e51e260498bf50006068460184f50b2a3002049c09301a603345f890b7243d024e049878901924b02049c0cd012616443d58aa701922b441178fff18412b4660d8c1f0e56304255cc1c700b21fc43f381fb064a4b82102c04f040a40c45db44a98b7a16fc2544aa788622a9a049c093019249aa3d5c0d9181e1eac06d929f195d2ace207879e8177104c3cf400380064d8405d4aa58b761704648936318f917de2fb8798817702ec00185bb0b7e15bc1f249438466401a43cc5bb0b7a183c30489ec8177000c2dd85bf269a000c5e080ba8f5703640698bf68f0b05440a18c448bdf2a9468540bb817617bc0018785253a01ec03b87ab10f123462bf91dc90f3193c32a88790c9e0d0c18d88b5a2821e0243cd0370d991e160de85b08bdf000c3d58d030bde1e123d5c07d25391e1605d878910f2380c0018785183e3044605821f006a4c3c02487ab182d1e1605d878510f305440a78cc68f0b1e1405d87891c06000c32d85bb0c9e16fc43c88b503222d4243cc0430176000c2de81bf0faa1f6c3d891af09163e8443c879f006a32249818c8690f3082c43c8c7c916b010c62f8c51189a087c01a930e8f13036c96a478580064a7403e80bb0b8216ec0f6887918fa1e243c28c0d258e380c98d8d110e5633123dcc48f24491e26019803518551e1668e8d2309ee30e22f7c00311a24a743c48b7a8b9734746248d0c844b16f459986070c1e2ce205dc0bb0b36172a05dc0bb000616ec2df8c09269a2f0463c878518c2086401a804b007e16f42e08c73083a22d49b08c750bde319c5be87b901ba250c3f19311187a040c7e9809317d22acc11292c49567318c8ca82bb1f49250e06e88570b7616fc6d784ba8bdf31cc2f780d717ea024c07180c08bdf1e146308bc718c622d49b08c75001e31e4639841d043200d4025803f0b8216fc4a18bf5012600b40798103187a051c2f782f305ee31a40af8fde9287318c0238c4b18f231cc20e8c61043200d42dd85bf010a250c3cc904726960f924a1cc4b010a318c9b08c7502a6051c6348c3d11a211447d282bb05ae02c41298c6c916b31e4639841d18524b0c5fa80d7116a250c0a5814d18d22f7463a49438f0a31845e38c63008e31e410c80350b7616fc3cc904721ba312c6d79326916b31cc9618bf501ae30a463c841d0f0a318410c8035009600fc32a864f16fa1b345f48943116a2d3461e81410b7616fc6d78f6e916b250c5fa8c2918964af43d4879d029a4d8463a47b998d21cac63c478598f21e1463493610e5631d23c2c5bb0b8247322e5c5cb18f518161198f928b97000c9b0800326a6000c2e5858f253a181494e807d0cb61bdc2dd864f0b8216fc37383e5090a07b47bd45cb9782000a0bdc6550b76193c2de8627199e1b3a05dc0030cb61bdc2dd864f0b8216fc37380bb02f64a741f2934d26c201f4214858f0b364ebc2e581a303da0bbc302d2b5254d0bb668b848f1a1905ee2de848b1f4231c42478ab28177000c2dd817b0176364463840bb80062f0400185bb0b7e) (ReplayFast.packedGroup 6 0x2506061924a85d3030c17442ef81860bba175c0c305d51c0e0618702927b030c8fb46e58dca1b9c37486e3260924ee06190de912b19fc44a49398e6a44ba499c739227d24be33d934e925b19b493144558e721152494c7072485248e3839372923b13348fc4913a0d6000a47fc3c323f523ee01784330462411247bc0f5023523c61e3934c9183217c446c5f32151217e06192f2909f036c559483fa78620661b58377141513b638884ec8f6f1c8489947b59ff6424c91f47ad86fe05fa3abc64d0ca212b2394c051009601346af848f1ba518e637186e90a5d18d60f58fbc8c3f1a0418d45f786fa05fa2e9c151029e1cc22d1ca17141e0fcc50845499122495c815451b8a32449a275c0c31f4904ee0ac92e723ea04d409d852b2459139e3109080815f00bc7ae400b849e02bc00581e2898b00c42fb43f59a92355c3958d52817f1edc41f80bf001a0fd20ffc22b0df60b3c8fb85d30c624c1c34d81fe8953071c970860703f511660b09342888f01dc03a862e87ab1c2c34683f30c12179c4278492862f0c4c8b18316873f094c0584397882a107478942af8d1a227442884b121fd0a9613382651d0109fe6c08d7704c6363a13dc66d240906e614e832522b9023e0478e35075238a2047c3b5137501c606182af05dd01be0a3812880db38946b5848f1c4501ae017804d20ad00fe2ac90cb0a9100f60128447098a4daa01dc61f0d9100e62bf8400805f00bc0378071125d00be01c807111e200ba01cc06d00d600f401f8665242a2a9a017c06d07120dac11d807100d60aec01d8039005e00f43a48ac711b62354470808f11123dac3ca827f04f60d3414d86d905460a94275831f07721cbc398841f02a21e7c3cd87990f7e1f9c823811b03c24afc69a407180de01c41c488fe80e301c413b806d06ee01bc03581b913362efc18f84eb05520ca44bc41b9846e09dc03683770cee1d24047c06b11aa23847b58795069a0edc14d831f09d501c60388389011d01c601e803f00d6030c2ef8603242a19ec036806f00e2267a047c03d007e01ac90a867b04ee01b41bb8677011e2b6c3a4898911c20aa43ca929b09d5023e01e803f00d6030c2ef860300da01c6347928280df2ec4035406d83722472035c06b00de01c414b88fb011e01b41cf894104ee0e5a1cfc06b00de01c414b88fb011e01b4140839786860cbc0008e9480e323ec038808f124501c6037806d06860cbc3be857d007636f401f8edf00da01c429e84f91dcd0de67528d4704a6394a1a9c67d0d3a1b2a0dcc08f00024194037806d0ede0d0c1cf81b912c224ec19782771d2906e6832876f073e01bc0388353125209dc0dc863116723b120dcc76f011e25cc2bc895f03720de44ad4353a0ca01bc036876f06860d4c197839712820a0474a4397811e253c2bc8939037224cc1bcc55724bd0d4e01e907e837315b4843408f872e0d4c04783790371023e1a9808f072e25049f383d512cd0d4e1cb839f06a6232c22c89a312764f9c1ea896088b3232c1cb839f06a60be44468ad30b4625821eac37d15e506e63838397073e023c01d803913de267c4b385b3072a0a7c1b7876906ca239c40d901302d64e3c0dc856b13cd0e5e1a9808f14060a041a989490e0e0d4c0478a030d2e232c9f393dd13e625b447580c3113a00f401f84e70bbe19949c3437181863d8a1b7c29f23a1023e1b7835304ee0dc438393dd11de1e54047896d15e60d9458e8f3b15a22632047c371073e023c1bc8960811f0dc4047836515e623ea047c3910d2e0dbc38393dd11d63e9c46485b30ce63d34047867d046e09dc13788ef0f2a1fec1b89065007600e401f8b1d0776097412d81bd019a0e5c74c8af308b2256c2b981ba872f00f401f806f00e20e5c7598b4708b23b1405691c90f590e5e21a8039007e1d5c243839708b611645bd43978702256a1bcc38115e50dc69f3836f86de0d4c4a48af30cfa2e54494870720ca0cbc9ee88e91112435c397893d0c061a6c56e436f86a625241c8838112520d9438393dd11ce206c460837f125d0d4e1cb837106a60dec254435386de0d4c34588f704f20f542aa8fcb0c0623ec1bc8913007a00fc42f43d5807200fc394848886e30e5c1a9866906e20f5431a892e86e30e5c1b783530cd21a2c01e803f211e09e41ea895906e20de446e899b113a1a0c9c385dc872f0d4c28d892d05020e5a28dc35304f208dc1b786690d1600e401f8397072244041bb87b5272a3fac46e84af0e0a261c9138e8e872f0dbc1a986690d1600e401f8fef072e23aca06889d0aaa4e6c357436f872218e41b783530cd21a2c3838fa321f6239c1b2851b12a918e631c835286df0d4c1b7897b0c734f3c9f7436f86de0d4c345803b00724d6488483650aaa15742ac89af030206e228dc3530f1e481a1b7c35306de146c40c863912f1146e1a986690a350dbe1a9866906de146e1b5909086df0dbc40c839106a64fbc46a8f4111ba22743348fed1f82293c38889990502146c31b860307fe26521eac3530cd21a2c254836524e90dbe1a9866913260e541ea836f06ca2556254895a8c6b410484843d5847642321a9c3d506a618d41c887070ed223a447388890f1e25549f78ab112f6260c4c04635976e12a41b2863f220218d25dbc391176e23547a09168976f440431a8375125118d69f7874b0aaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16445dd8c910fde46c40d48c5e98ff049c0b093390b1215e42c885931985317e6248cab18fe30443c64c499a8e355c3548d50824f16240934397996a36c2093c6a5024e32442ca88870365049e2bc8cc50b2a15fc96f8c910d4a16442c990e50fde45c46578cab03661dbc8ee8fad03e602e46208da9004a008498b93971006010c1cb8c49261e2a2c62f812709f637ba662c5930d8e0a047614cc38d8e32ba65acdd10d52372a643cc871822295c531922114b532be7978ec30d523ce25a2cec315ab36c427d8eb28f671a942de85bb168a1eca152cda5076a36f213fc2a504fe2b547554cab9c8a3882651c6850909325e04a80b899134d8432d4c679f360b4c0f686fb005613a232dc64f0cb611fa56ac26b1ce50b7640182dd21ee2b524d7c9af05d5049e0df87d70f761f543e280f5024e23dc27d832318cd010e022804298fb31f4644930e992301f46484c95886618bc648c0790a79323690486290a792e7e1188bdc854b0a9413f45f58c1e18245cf42dda1e60b721e4c425080d0b7639f8db310060f242fa4187a61a0b740c34c898832104c7884c4d9c3631341da83ad1da132166448c851b7e0b1c72f4c89990a0b141618daa990f19a4336943e97c318243078be0990b39646da82c91d8d31be0118c868c2f07ac0e98c6e872f185c1cb8f1f081a3c5a021c0490085312e62583ad076a3b5263fcc850286053c6ed86a91bcd2fa601293c897672ecc5f48a1497ef000c5fb8ca3196a2ef463f4a8b8c1e18245454397881e0e5a643c027030d2b563298ad4990b050c0a78de0862f1c7c18b40e781b601140a180e726111cce52f8609141a298c511866d0e6531f606d81bf0fb21f6c3ce884f072d073652f8a5d039a2962620c0d91881309e6138c4098f3036c0668d86989305246244c2781ba309a638c0a3005931be2e086fa98d3085c10f8e5087930f242004c679dba086472b4c638fc20792630c04f044601fa62fcc5f1b7608646d34c5f842e087c6d64c4581b631125eec04b17b9316e16e80b898b3388475283b11d29315e62b8f3108263c8262bc41d081e3c9a61dcc3b1ad2032c69b4c5198a2315c06b80d11a59315e69c80cb1add314606980db019a34c2626ce8d07563a9a625ce9307563ab2624c14f0286367a06fc04b01be01fa622c0cd1b2d31068d991ad1af920f6214883c9877034c0668d2e838307040e1807e987319a47654c339d2a38841d58eae907b03ac41e4c31a372422a615c27521460ecc1d78e2898533b8c1da8e3c984f033c6b74c2580a2108403f4c2382b20c1c09c4c21849e02ca021c0431ac1307606780d51a59306e07a812a907b0b7441e40bb809202ea4a4c9490269306633f8cc88907193c32d8482982f030c16986fa982b305460b821d041e39e260bcc151cde084c7494c158422087c10d8e7493e70ac44f9473386ea0cbc39987489823304460a8d5508ba353a60ac46108c63c72608cf191aa211947974c0f9b06123c75b4c0d9aba123c6e349839bfa13ec6f8437986f234fc4c14b7d86522df21aac3550735058e0b180ef015d302e10f80330296482a604c65b0caa12b221fc415087e12d2603c0e50096059c0574bff8baa3e325fed22d250d13b614f836709d92fd6061911c95e742cc1138af297e7009c01082448ff3077c84d87f922b12fc6327875897bb038c03f4bcd8baa49525e5c68b28592f2622086a309590c4e026804f06252f06027822700fd2efe7b08c64911745744458f54977b094c2e28a149777381470886a91c252ee601b8035006234f2172c0c305560df41724bb78cfa1dfc3ad4bb1887215325d3c77f2279172643f88890b921cbc0ed831f05d10c96192870d0e612e563ae875f0dd6462222bc68b04720a241c583690ece17c48ea88ad08ad1b7614f86dc96f718749fe4b4787163efc7ac9180967302140b847798cfa1a743bc86c895e71aac17482ad04012bbe07a92cc95bb00c406a879e91c3036c398872d0ba64432451c0fb02e51aae15482e88c9300cc0a480d90f15190611482e88be308e4345828927d63d4a2f0c38906d61aaa110c2211d3d0d4639e869b0cfa198a04bc097017107f60fe8621279909ce2f88f7684df192411d87350cd21a3c140874d11ba23544708fa7113a228c7b5879504e609bc2f087fd06a20eec1db80d1091a084c3204aab8e722aaa56dce6d1cce1794723433984560ce2569c4cf21d92b467cd90f0958f0dd41b58b04956b4b2c16487e50f7e23da017c02f17792ace0178ba690cf00bc43342b5805e0ad2553c02f1d2d280e0178bca93e700bc55a4183805e060a4f7c02f2235279e017904e937700bc81f49af805e477a4d1c02f206117b601785ec8aa300bc2a8454f805e153a4cfc02f2299138601784e0933700bc8534999805e4282052c02f014926560178fd8932700bc82244e5805e13924c6c02f1f1126260178f82805b00bc016407f805e01fa4c3ce9d1d36123c6bd49839a96093c730498195de4d924bdc5b31c0125e67dc85c692e700bc217902692db0514093496788ee4c02427c049109d1b5e39c86d680170854005463b81a6191a239c03508e5092e31d824a887b009c21e49618ce24e2a4afc0c31ef923de0a088f692b703dc96643538ef20d4a4acc56d1c952086061882092ab030c890494f818639c24a4c0c32471) (ReplayFast.packedGroup 6 0x1daa696c48f01311ece32886570d91127624e944085e31ecc1788e5b042a3a4a686d0350cfa0a42683c355019635c2178c21d05e1120e00183d1090515462a8855298af08ac0f54aa19542315a682c3692579340e21491049a0310a49d24cff810a022c6994cfd8cfa1d7a67dc42d178133d620f841b1e59336e77f8f871d85335e15482ea999f43947194cc99da6389c71883b51d51331e0a6811a80474eec0119346998703a404b4caf820a00b25d8c4dd176132ae1f383e500fa4baa654c4fb1b99325e0a781431bc5325679a8dfd0a0e3c92646c0fb23e1322670b8e38990f030c9244c7f81d6325a638c42908460f3a568c67715a10e561ca8a5298df1c1c80f872e9627181c5894c69949a0f5c5224c6786ce0da45574c5f82462662309c6690d16184a62bca5306ce28ba628c691099719dc30944c78996131c03f47dd8fba12e2624c0eb012d21ce21d8873285530ee32886570d9d30ce52982f9148130c634d8c15239505ee32a864f02f61b22615c70707160a7c9d08f489843059c8084c1d9bea37fc2f28dd8983731bc5f4810b18e1188634d86210bf13056219842f0da12fc60338bbf80c60a3a5dec39514a12d165228125149920ae2ac882a96871cdc38790e1203120ae415874a95df09dc5644ad5975a295c52e866f24412b463378a14957b0e2c51042639b46098c1338d7894db0f0420683f8930f20ec1fc42f18432087c60a82f11c91260e30883d880131f543eb87c5208e0024094497981f64aaa2e6c5cd091102d63458978807b02d401e48d181ae3eca156c2070559035606a8c20914f19bc61848a38aae2efa22bc66b08ad221e10691e4887b0dec21e47b98282306a3d9c21b18d10d462de83508dbf083492643db88860f6a153c6df054d1a3e3478e8e830b1bf40c244a9842612a2262c0d309891dde3448abc8e670e341c48a328e071b9c5f8408f811e30ca2e8c08b11451736872842b198a1fba2d1cfc11f8e1ab2156d0b304120ab4174452d8cce19b450a447183b609ea1d2ce43072f34ec2328e3683a73b040e98d4486af31fc721431796e20d9c5904315875e3baa16ec0d101ba360a169c60f1429073606a80d71d7506d60da8e84824f307461d403f887200fa021c127008606440e68127008606540b0853d26520b720e9cea11c9e2ef475841cd8086049c0828161024614f421990f30b2606540c994390afe4b7c85f85790a5a16440e6409585a608b40e9404380862344093804303321a942c98127062a1654021873f19224b7c99d8c950afe40a4350871b032e025414c831718562d1218bccc721ee3e2c3004315824e010c0cc80430d4a324444381270086065c04a84510b2216542bf92ff0b2632ac6138caf072e00cc0a481bf09f61f5c3dd83170ee61dd418a88031d7243dc0b389831de62bbc76f4315837e1f6c0eb83c918ae1e7c18a821d050a168c79343178b2632ac81483c90502315c18a4095824e010c04a92df017107363638d9b1e723cbc792848f0c1229b2021c127008615fc2e64043839a049c2c986a50ade010c64a8595205206ec1ab8591192a1c6c35085bd0e7e122418b87330afe43da18bc4890d0617447a5903c808707342b785910b26073422880430b2a12242bf90f71006314462b8a8b1e62355c6ce83a51e4d0b7621584888087073409392ff0b261a0c64885790afe16542c8858905ba06ec906848911a610ac29e8167062e0d5c63782030d4a010a18bc6a50eee0c5c3718f511eee010e3148cab189230540188042839b049c35284710af215fc5f493170e061dec0e68733886643ba0e6c1270b2215e42bf858908e22fa4381877b0b264c5c2988803195230440e68a568e0716542c481bb06ca15fc09384710af22fa42c885931952321a238c5890b2a15fc09381bb06fe0d5c1bd84710b9b4b7c85f44718b2a16446288593205216242bc812725fe14c439984710d8e366c6aa8f2f1bfa12c40a188a688e334ec72184631c790d5606680d31a6506d617b8df4824f049c2bc857f0b2216240da816106aa1dcc3ba933902c2164c39f86a519224b7c2968eb90a7a3224215848903523f3414c85cd0e062a2c5688c6708e1173634185dd229607ac01390f088e33b147808e6d18be3c9a021c04318ae3104622930e86ab06d40b085890b2216542bf812706aa47749a1848886ab1a94646859320520f242c9938302c2114429e842b091206a47e69185050220fc74e8e9b1c3237744c3840f16850c566c18ebb0f723ada0dac593024e16542c88589198615fc64886a5110e02dc18a8775036a4bc40ad930d086610ac657828115a906d635291dd1922221c0da859306a90c562c981270b2a1644661857f23ba324435288870f6602dc81483c919924bc40ad912725ce009c086930d0e3e25042e692b506290d56613873f050232e47c08ddf1c0a3b0c56a92e908e20bcc1aa4cc98502309c7108ddf1c0a360c75b8ebb0c8e41349814cc7a6c211c2662c4890d0a4394242844307c5330e2c485950365307606c8c1c9883050c0a78de8984f310461341278b26049c2c892df0af216542c481b5036e058465285930a7a10cc66186a5191932963b78ca5024532d61088e7c98ff0ecc77f4c5f849a168a62cc7750cc52eee6158c58824f1a94646812702c24ce42c4859318fe439409393830b2a)) (q (ReplayFast.packedGroup 6 0x27144e1801687ab298c21c857f0afa29c420283d514f9120e5ac870909050f5657483d510ee353c54a459f94ca42e453f452f94b2434c52b44838d125022236c75314b110262998a48880b29c42588a6284033e74100440386ce2092176c4af19e90a9e0538d0684df0d9c61541f186d217c20bdc151192d02962368d00805f1b64153401786d609ba003c4271181000e0038595000607c400b4003800e000c32a864f05da100c0bd8403014a0bb455980070006193c373840909ea2764600819f08ca1d8401784048813001c0ce89d8880b338c531836b0ab22d8a201c0070b361702176c007014a000c1e8865b0b5e16ac2e5417b8b5a16ac0bd86c9187a10220bdc5bd0b76189c00385ad0b5610cc0bd424d8b8a27b2007c9870f15001e00780070b2207c605280030b761b9c12682ed099207c42ae83d717c227d2176c24d080a120c43c8bea849b18ac2028051009e013405285bd1a46326c68585ef191d001e00784050caa193c00386c90b26005e052800307a2196c028804d0c561e142f7801703e30144202862b0f0a013c2de89b50a663262003c00f014a000c1e8865b0b3e0134003840500a2013c020803703e20934201845d154a31cc621814318f9093602580511812029400183d10cb6101468b8c1f08ba0bb44d4400f814a003c3818597001e02943818593014a000c00785bd0b761b9c5f086270c9e1d841268bb3014a000c1e8865b0806005e27a8016849b029400183d10cb616f42dd86271a2a348c32e840308c206a4601400f849a164400744099552100e2de85bb0bea2e843038ba4849b100c32a864f001e164c364824d014a000c1e8865b172222f45544403801e19542dd864f0b7a337c8af8626849b003c0f8c0a50b26349a007c5cb0b2e000c1e8800f014a196c55986c68127117425d401788ba3442007c5cb0b2e029463b8d1b02a2000c20b8bab0d4a345400781f100f609340498c470206005a049c093014a000c2de85bf08061024282932518ba06446018461001206fa201c09309161f72126c0a50c2e000a0f8c6ed0dee1bcc2de85bf0dce42a42bd8402801f029463b8d1b02a2000c20b80930b962eac3be80370caa193c685865d001e21b47d282f3057607c469186cd171a2f1c6458b9d193507c604980a50b7616f49648cb3076a332c08f8c9d03e2339c6458c9b049a11ca007c0a51566024c37686f5188e17bc297932518ba003c6048586917b16ec2de88bd122615742ac8b9897d7000c5d9c4f51a392eae45a85ca97230294559465d814a000c68d861789f230da2e5c003186a17060528d268b3f013402884050b3d02962b780a5080a014402680690b1a16242c5817b0b3f18ac241878510f2172a241c62b080a014402685bb0b7a27744f889f90c0e172a16ac0f1085e268a112c6071275047e11991b0814b162c08f84830caa02942cf80030b76193c2de822519be1b246958d19180a244c2308c54844b047c32a80a50b3e16843279217175647cc2de85bb05a9047e0d580a50b3e195432781af023e16ec2e093630dee0bbc66f86c91842089208fc0a50b3e06bc2d08baa814b163c30b8beb032a06b45fd8571014a1bdc5c682e90cb902960af9011023e3f74052461797d606b45fd8617176632745c84bb38c9e1954366800307a216ec5fb8bb307662fb230bc64f0caa16ec2de86270b1a1b3a16ac62705aa185a5fdc1ab17d7163400183d117d52fb6241800307a216ec2de8bed17f633ac62ac5f5174130f622e8d18986b13d469049d993b2000a5fdc003190617146754bab97f631ea30bc00307a216ec5d542d58dda1bd437985bb0dce08ac16a861697f732e41d98cee93b313d427d8c348f0b000c2dd89ab07ae276216bc2d72765197632e86f706c23e94550878500060f446368bed17f61e3462a47858f0a30f263ac22d05d130f663a81471879323e2f289da9757323c5d58a149adf089c18c4d698d3a35a26a2d25d1ad1329e2478d448d770a0484b44a58d3e129465386ce8d671acc35d4c598e860d6462c4a1f865e0ca450f470d8e1a1c1c52148a5914a4fa26b5d2d90eb135a636892190d9d358633f8f4a9abf1c9418c4d5b9416287417c8a088e631c1c92c87309753084c05d456d8ada1a149e842639dd637441638e6c844b2aa45d482248413098c7578e7704d6360a100c2090401139e329906c8413139c1044d578822105c78a4cb5843e32d25e7c5f3179d35561408bd499eb33d420e8f329aa738743958e1e9aa30a0477e4d438d2a350a69ecd3b20b92096383832f053e0e2c93488248df30e4469e8f430ed1143e37c84d307e61c544358fb70a1d353e350871b055d3516207910a9a871c1c7ed4aff865e0ca457f438d8b6a0a740fc8321071a4cda6a0c2371555096e13b823704b534fe33b8ff0890b132433f84849a7b0e448054d3b8f2623b44bb4b5f887610e45af4be58cda09e411b825c97c319f43bf8758968716d45a14b59a1c62d62413d24f0d5e029c21a8826869f16cc1a748bd97c22f9239dc3f315c9199e39d829f1ed904ce7b58389275204ca15ec8890cce183c15e88bc8a1f143c29a426f871209ba3c8c43b0f222ba269cc321278d34de47488e7228e1b5a157c66b055d34d684587490cee285261cc609187134c626a91fe9a5f49fc3a54c3198621b3a3b5c38b2532) (ReplayFast.packedGroup 6 0xa240c2c7fb113a061214dc0cd01b6125209ec47114b20a6c1c8813d0ae21eb41b382b105f50d9e5a485330fd10bee09e85710f5a2964388829b07223f04477879511d622743fd850d05122d4430185f50e460bec061836706e60edc9b792a285f70dfc39e87610c9a194c17d836102f217e48bf85f08a1b232c50a447194b21c4414d83911f820dbe29788e886cf2a8c588860f16a10a6e09e8a610ae20dfc322413d827a0dbc1b38bb708e20d9c1c0839114b21c443b488e911ce206c2b8831b0c3e19945d08ac906d208e41a6829b0b9111c61b3839114b22edc3888ac90ed223a4473881b20e62d2c2b8831b0c3e19345d0860728062e921b7c13d06de0d9c1c88a5909aa15c430f82d30e223f04477879511ce206c474886b11d622743fd8369051213141db872b0a190dbe52c871107223f048e088e886cf0e4452c836706de11c458a44c58d1619b41b4823903e20a2488b892d076e1abc1dd8217083a053c26244718e223f04474888911d61fec2b888650c06183c588817f1f7a0d942388aa286df0d9c1c88a590ae21dfc5f090e50dc62c448b4836f11d22c4c8e0436fa2d25074474436794b20d9c388836e827b296438893dd11d2222409e854b160904f61c8813c8a9721bc7a4413d8ae2030c30f8be110de2d943f48b66821b04f4086854a8def16d438a8d3111c91a863888fcf09ba3ff231fc7231ef1167e5888457166d151e1978730830b24b40ed818488db0f44938439ba586351a05fc0d1091e02fa157c39b08da45142b2856f0afe155415785471f56235443888910c7d0abe5258a5b14d20dac7d58675055d151e5af8f4710ea1e4c430888911be1d2c8838747217a2d943328ac728162d82236c0170aaa1a942c4856f0aca162c2c3848b08da0ddc2a3839122d2239c3c78f4507ab0f543a3454795d6192c7a289b9137a2e5c463870b0a663cac4708e4088db15942b787450aaa1d2c46a8f41200a167a21ed38303610e6e2c4839a86e319943019280855b005c2b2856f0ae2151c2be877d071a0e6c156858b021e1c6c1b842ad87360e3400b85470efa15f42b8810f06f60ab45208a7d152a14cc350439b871a005c2a3877d0afa15942b7846d0b160e6a1b8c3710cb90e6e1cd82ab087a0ff21cdc0c320523dfc1cd83718e36030c49783708b97030c9bb446d8b1615bc2b280170a8e15f43be857f071a11b438b454b90da49ec175446d8aaa172c82e887510c210f44a087730cba0f344a087730cba0dec34e873f0aaa0dc433d86cf00061bdc0d881170c9611b221ec64b10490dc6155837b087a13a401589470da2139c2a590d5032a0dc24a3d1b726c63f7c174494186f6454c8aa819509ce3bb44aa471787fa2a0c53a8a3b06f614cc15686a183f23a221c6c0170a8e1df42be85650ade15c4350838d0b16497438d869d0aaa1c5c5318a7d21ea2a3a38bcb5517362f145e9871928290e362be85650ae22a1c52084d70e7229f45178a950e320e32350c0170a8e25042b787170afe162c3be857d0ade1a8492e8ad50c960dd41bb8aa28d43192c26b873514be288c350838c9283159457f833b0efa15f48f08a74913718b4364478594d229d44728a828e2f28d45d6837506ee2a7a350c7190e2e2e4a2a3c5710d422a74350857114821a844a085550ae215bc3c285550ae20e3c26b8c3322ae05ac66885468f0b0e3c26b8713219a226c3c28b1692831a843bbc5650ae22a1a350c6a10eee15bc489c64b14c9230607890370c820a3a3bbc6a10aca2d5c1948ae315d51a8631b85550ade15941c883d522e518de3838f4e869f1a641a7440586ee48821eac6770cea2b1216cc5d3261d005e2b2857107aa2a1c1ea82d90aca230400b8a84855f04cc46a40178b1a15fc8a2871f0aca15bc2aa8405002e12c49f7877711ba227431b8d550d420aba460c3d505b2159451d856f14b615f453a93ef11b614be4448f8e87ab0b642978571153215bc2b8855507a914be16c857d0a5e15bc53090b914f514be2b785550afa15fc334864b0a5d18fe8428a5685b315c42b282d9150e0b642b28a851182155431f941a91830b642b28a888c67180c535943d15150b662b785710aaa23044898a6314c245bc3458acb07220a043198a5914ae3f2c16c8a5e922715c43258a9911220e443c988ed1f4523062b788c114c902a60548a42918315c43258a9c917b0a0477841158c06182408a487985022bba437c53316c12096522823f14691f768198fa28f0b0a7469b410f821e294a0b4c31902d22f02381c0e5217d000e0018c588d67000c35946fb8006343237bc00319851bd60018c168de7000c62446ed8006321a373c00318351b66001931c8d9b000c5fe40978006025a09dc003027507fe00181fe89bf000c26f42b580060ad2051c00301451ade00189468cc7000c8c1465d8006253a088c00302210b3e00182ce8cb7000c982465580061ada327c003245918ae00191748c4f000c4a0409f8006027a290c0030a41144600185108c2f000c33145f180061bea2f7c6770cea2b322e5ca67146e3d144638f8e8b8b171469d8a708b8b417453844a580061a7c3298661094912b632986590d91129625284ac8973210425c45c190de2b922dfc7090662183439745bd8a6629fa2cfca9d0b3e2a222ddcb4b05f22d9a00bc9b1135a005c5b1440596d6))) (q (q (ReplayFast.packedGroup 6 0x366420d85ce854306740d482a11ae1095e00e80670576095c168c1eb1ae50a861d88d8c84af07340268d65058e0b0c6ae8d8d033e06a40c98d7106aa4c946b34203a3de364a0e6c04d1aca01446ca85071b32141447141afa766357206ac04f1af201346b2806300ce193c0d78d5d27660aec97087e30f5203540e2c297000906be16381ada3161ee20d3c21105ee2cca0cdc4f909f636642ce8d9a831f0b2447b4175808e43420b8c161270621b40818fa51f2e144c3764137a42225e208bc2f7018f050c8da4089838a080a008c049006e1034987400d82a2107c9874005800a377c04481171d7e05346d8810302a63a540a88e21018e04fc0068123033e1b6c16880111d4a0d7441f4117811200146ef8cbd0b2a38840a781490d1e3a52063c0c704ae3882063c6e5011102fe289865a811300146ef80bf1d7e022497f8e04811302fc75f8591001a022471080bf1d7e3b0c0028ddf1d761d1c28c8d47018e122c0ad813723ba00a498b8c0e818f00340448e211d863aec06287d50f621d1c6a380db235e0be2044c089017f031c6d88531001a02fc0028ddf018e4e0c6d8410788622f02063c00d09ee3b0a006c571001a38842d285a1031e06940d081a71d7e351c6d881cd029a031a05dc21f0175031e70280f71d4a351c06387bd16ba256c15d8e951542488c46340c78f521f4438a400d8dca003470281990336351c06981bf0fae411c0638d83010620b40558379002e162c75d886f0da1031e0068e05000a377c04d91a122f6021e2bd80c6801b15c42b2856f001a284c50d864b141900360b58571000a377c026800d1b6213ac0d6810302aa21b49c18fa51d4a3e5c154899f107d00362b780870dca15c400685d6810f034c0668d472386360a006c0f7037e1f543e7800d1a8e06bc8e18ea51b060db438b400d837e1f543e780f70576045c0b581bd014e02140d88171068a0e0a002c005010e00342c58eba801b003400280870356351c00680051c42036c0a181bf0faa1f5c3e29047020e4cc40568eb308a24ccc75b8005010e06542c48e05191a3afa083c005010e02140ca8e04801b001471080db010e15540a18cbb196e36c407a81071a8e06fc3ea87d70fb61f1482387bb1062210495592b911ee13541798719053a380440388af10ba0ab429884fd082a11840739331259e489425d800d0cda260c2ed4107800a021c08385891d7d041e0028e21010e041c0cc8e04820f14c406d86470faa4c943d885050a0e2dcc0838eb6800b163c2cc81751b6200140e682a0800b166412b8ec30b2a3afc0ba8db109ea3acc75d841b02ba381416e8eb7073606746a38031010a00140568d830f521ebc02580e12622216c10584bb0c32401c762439b88c60a8216ec59904ae3b0c2ca8ebf02ea36c427a8eb31d7610841e18ebf0836381405f933325c610042288d8309163c22150c19d1a8d041e96d90f71b060b740834257831236c40c781759d8613dc044c5951d7d021e7618e21010e16440448ebf1d6614ac12b892c810f021c2d840899d86164427a8ebe810f38840a18ec31d7603143ea87d70f8a411c3dd81751c0a021c6c190a51a8e06440cb8db11d4a03d447b92b9259a0aec16482f31d2a394c0b38338810f050c76180c50fb621043eb887d208e036c65d8cb7104a0a848ee8d4708c6234400480ad244a12ec2828089010e010c346866d067a3f942c388e711aa14fc0c090b10abe468c52a42a1904a050c76180c50fb6210406d848b096a118c1cd41759c42050c7618ebb02d61d1c0ba8d470a820a8417cd2c31b050a8606d932525d21c6407d8143018a1f543e787b10a6232ec65b9303011614240b88869054222ea0bace2102863b0c2c88ebb018a1f543e78e0501b64ba43a38d470ba205d46c191dd0aee15fc17c8a88817f3b0c75f84f51d6623846ef8ebf1d8614142bd852b1d7616c420d880903123adc70280fb00de1f1c3e59047017e360c9f891dd0102351c0e6932a90133b0c27b8db1101213d475948098842166475d841b0a52377c0a3804500a214140c48e0501f601bc3e2819d0382351c10585ce8a5715ec2ba85050b32388476188091a8e14ac496c4f71b6120262cc8e2102a23b0c069892d037e38143eb9213208e360c4168451199e1bfa295ccbd032247747028d83019a4c942958dde84af10a476182571a8e11dc0c888ff1d6e141c52c855d0aae44149d28e330aa643945e242579d86054465d8cb7014e034c49681bf1c0a1f543eb921303261ec43e290471b063a94041882d263e095c0558699046e114422d848b06f243dc8e28eb71d8a47c439380fd01fe2022496cec302a2034c0df84f51d661f543e284f71b6223846ef80fb264a47c428288ff1d6d238665e852b90da040c0aa93830a4614ac3768122918f3a9415d82c918ae394a437c45108c2471475948258836103c20a8ebf1d6e3acc255851521ed1b9665e8151029e050c0a48ebf1d2a377c347cdb110da040c9c1830b05fe1b9428985f084f308dc13c868e880b19dc20246e79f4a1b9c0d947e9920624442a489148ed3036c9b4474788c61e3238bc08b02e11c566828b388d5f0a24169464f9af20bdc6b245d38c9e1e9a01cc57917d215f401c454b8ba60ccc1dc43ed87da182c8cf452f8e6a34fa262d27f220111c622b84c486cf0dac2e342fb8cda) (ReplayFast.packedGroup 6 0x15dc2bd89dd13aa27847e189aa86db0a5c000901911ce1e3c9f782fd052e000480c88e70f1e0db42bb833886db141400087630b0e24644f089028673440449a42fd852e000417e8dc520310bf680c88e70f1e0be44888575220224da17cc3f3203223a44358ae4852f0a5c17c80010efe014402782fd05ae509430e8603067225f47f7919726a90ce62bb89e10fd10bf64e589fb0aee15ec4f089e513b642e44da42f9852e1634028804f0096019c03482f9124a0bf44e985770af62f2435189eb13c626fc9a485fd0c6242e44c88a050f5a08fc4d342fd85fa2464383858d00a2013c0258ffb11d2222419c8bc9139e1a14581895d1d46180c307881f0bfe27244be86e302fe0d9457043399ff623ac44e858d003a019c19c89cf135219ac3fe86030c1e272430f863486733fec475889d00a2013c2bd86a30bfa180c19c813d136d0ce633582810d590bf64928ff685f31634028804b139627e42bf875714021c1c7fd88e911120be47fb89fa85f30bf418d8ea312c50a5e14b9141140216344bb88e70f1e0be417e89fb0627440449f42fd803a019c3bf89f90c1e27b434086fd0c3e17a217cc97711d22224475889d0e0e1634751896305f227ec3bf8b03063627e44da866510190be64bb88e911121c1c17c872c852f166c2c9858d00a2013c49282970c060bf43bf82d70d36187430086f106261c14000869512ee31bc47488e7065e0ca43c7898512ae422c33783650b910c4e502898f0d2a0ca463742fd8b36018c033858d0b2624943c0829700d218c414c80650c3e0d0c3d682fd07420c4a17ecfe7073a313417e832f0652255a17ec05100960bf214bc92500ca018c028804f0096019c40f85ff0bfa50941a082970dc619343c0876106fe3f9c1ce8c4d199235b4625872b05fb3b3c2478d8485f71d9c4568b5085f31c1c2998f4f13b615d44f242dd80a2012c0268df71ac6123c6f942d780a2013c34d9348838b1a94031806705020712168c69509950b260db942703750ad61488d7f00090a9e30e8db2854303ac05c425790be17c2129c73d0ae6306433184bf1b221292101c37f05f90736345866d051208e43b3836903e222b441341af851206b61488004834f1c9427f82b4833728845278a0b149a0cbc44f4139846e0bea095c5d30a3e449a06ac68b071611c47eb403f8cea00fa05fc10b223d02ce2ea88f10de902c60818139267a02fa008c0111b1a03546c480b105ae3572058c04d1aca03546c4806500ce02c41798be305760d0a058c0d51b1201940338340802304ac1b5812b06ee02cc0088d71016206946cd819d1aba062c032806300ce24c486a84fb051e364c0028281107a139c4a2412b802235c4058819d1aba02cc0d286db1b36062c032806300ce13ec6c9883d0256269486a828f09ce063e57b800482570da40088d71016202cc0d286db129502ce0088d71016206746ae804f1af201346b2801d00ce02cc55a82d0816700446b880b1033a35741b280d51b120194031801d00ce01a462b8c5b1ae63f34164837712dd02c605993b31a6600446b880b30342366c0588d9308ca06246b38cff01aa36240278d7905760b6c1cf8d72816300446b880b30312359c67f8d3301aa36240278d79003e01a409582bb05b635cc1ef825308a202c2095d3b3016734cc1b280d51b1201446ca804f1af201346b28065003a35740958d730166063c71692011ee636742f28339103e258c1ba89fa831f007c03483e31aba01346b282bb11ee1efc42c804f1af204ac6b98141002235c40288d9500ce075c2e185d51b3a084c2f2841315ba186c00286a51ff104ae1298ab48167364c0088d7109f613e46cd85a11b31004600e806700220b44008804d1aca050c0288d95009e35e40328067006a08340598d9302564ecc6ae818f0f7e20f44278d968257013c6bc8011009a35946998253156a06ba059c04f1af2083401a804d1aca050c0288d9503ae10340598d3306aa094c7b78799156a11948238d5d1b364afc0ca8d66816702cc6ae8011276502ce0278d79041a00d40268d65028601446ca806500c6019c034818f0f7e316c427812b1b2d0046032806300ce01a40088d5d01660d54622883d0336316a095c4790255066e23c8d93025713ec6cd40b3857601346b280111aba23dc3df88350066050c0288d95009e35e40328063003e019c0348ba91b3a02cc6b9812b23de364c1e081a70b860f640cd84511b2e316c2308d32834f007403381ec825701446ca801f081a080a059c2bb009a35940088d5d11ee1efc3f28033028601446ca804f1af2019403381d7041a071c79e81e5109e1e7c69985c31b2e10347b88d9280230aec0268d65028603546c480511b2a013c6bc801f00d20b6c6b9812b002234cc1298f3d08e61f8c20687a91b2647f405940118256013c6bc80d51b120b6c6b9820d006a01346b2814300a2365400f81d7034e365c9ab8010834f103c98740118022364a095c0d917e2001206ac04f009a359432781cd04ae03540d68d5c81ab0a846998031039a01446ca8065003e019c034812b1ae20a9c0d38413081a103c6ce8d931b2e0f7c8f7934d08a235cc2e1891d01a9069e0e6804f009a35e46b28145034e03ec1d88d6703263632095cd33039a013c026864f1af208446b2814503ae06246b380fb02561f142cc85951b2e)) (q (ReplayFast.packedGroup 6 0x4200ec1b5003e0072027ce7f05ee3b3200fc57d00221324260801f0af224944908909122e244447c890312161cd434985b5046e19e42ad8790803f15fc00885910ae201b4034801100c6134485a804f0dc6019c032876f0686013437583190ef6007c1f1801b0246019c0328343143e313a036c5790ef6249439f801100c6006400f806700d21304264869d0cfa113c30b862d051e2b3a025c051009a3252008c06d002201060e2806300ce0a644a2827700090076492806700d218bc02089190afa242c48b86090039010648c857d00850076028804f009a3c9c79b850718390046036826900220924028804b05ae0e444e9401180da069c134808d003a15e40e390630e3e1a940328051009e0104025804d002237b47838e831e0a0344207824d096e370c42b803301ea05043de81750f3a046c78782110576161476b41c7838e15fc4e341c7a0c61c7c8888925009e3a0c85c897f03f2276a00ec08d0e6a09a40d3806d00a2013c025801d13a62784a2089bf086a112433a89eb0e9e004467c8e8304da237200ec269034e1a940368051003e012c03480111e0e3c14207801d1b86093422881c707be3c0a00ec01d0576069c0368f0700a23c14207804b002203440268ded04d21a9447b84b90f7d00760d3806d1e0e0144782804b002203440278e83009a37b404682690d4a010400e80672766370c0198141040a329c10681eb1cc508160288f05081e012c00880d10d4a40840268ded028200cc0278e8300821e740ba82110aba0812126c0d1096e214c42a87b1208e46bc4168e0f032235320e3c45d08c23c340d58d4c811b09a40d386a500da0194028804f0082006c00f804b009a01a400882dd0cfa1d6c14b824d024638b41f18da905fa37b47838e831e0a370c7318f0301a2103c07a8141038e08341e080610f32329c3c3884508a60f5c22f808d07ee22844fb42fd85ba0a5c1c881b485bb273c025805105af1d5c34f8bf10d9d09a60d3806d04d2012c008805104d63c1c2478f04852f19f4126806700d22494316877884d3012c0088051009e3a142478e86834f069c0da806d0493019c0348925177e35a20dac06500c6019c0348926834f01b40d386a5070a27840258051093a180ca208449036a45a44738fe1049223a44448865073509264db889113d106d60258051093a1a7c3ab804f00ce01a4126862d0c021b8c87541a7870a01b40d3867d0eb606d44ae916911ce3f841248cfd06fe4e9c4cb42498ae615ac4d48891138d06d6036867d0eb60934034801f07c6006c03281230096004402881b5091e303478a84fb0ae23c920dac249036909363ad801d003e439437e8573252106d600f806907c638b478c81b51cd10926025801100ca0144033806905ae1a6c3db833f0a7a0a5c1a08f2a836b0144790804b0022013c03380690c5a3cc419c824c834f01b40258011070a013c026806700d2069c7fa88eb11d2239c44b888905ba0bf412489f5036a123c6fc8e8705ee263c16b862d063a27ea0dac051009e01340da88b9131e0b5c4fd42498e0e1e3c34a873700da012c008838500a2013c026806700d2092413486030c5a1cb416b869b0f6e0d042478d0f036a2614337831286830144027804d1e4237e474385070d8509a634a873700960044028804f284a27b42d9866f06263c84743849104d10c4e025801100a2013c247848d1d0a09a6134833c8493225c39b806d00960044028804f00ce01a42f1862d063a0c4c19c8f21091a34d4028804f003a019c56881ed142a1ffc1248ada8673123c2f28e8686270c4c8cf431d8c0e22e4189c48f1e610bf61c28ff511ce1e3c47488890d2a0144027870705fa31bc3019425220224fc86b891485fb014402789f50e5e435c301942513f50b761c28ff511d6225c03682fd063a01b492e89fb009e013418f8329065e263c4b782a91abe0b7437089de85fb01b492e83851fea239c3c782fd06250c7634a804b0022018c0288c6f052e180c81b86d085fb0e14036804b0022018c03382dd051e180c00282650e010b760318067051e1b4214bcee3091e3b820d3c385139e45a4473878f067105ee00c801f063a069a036c2fd073a0a5c000901911d222242c68051009601b43ab892106360db2036c2fd073a05ec1cf829700024064474886b0b1a0074033806d063e0ca416e877f0702187c4c581ed0d550b76027804d131e0aa46af873b13bd05ee4e7877f139901b614b8001203223a4444870f0e5e0a5c000901911d2222486b82bb05fa0e7423888eb112e166c2c9806500a2013c020804b00ce180c306860b00da0d04179847305ba32240bd814717c61e6c3cf8d590fe21f9c3e582db025a0fcc29a84a91c290b76020930f0286054416e44738c060a5c000901911d62144348859b009e012c23980db019a125c2f28d7488e7012c17980c30576014400f806902f62f8c6ac82db0a2e177c48a417b809a1ca46ea406d80a20104025804d00da05ec63c930e88e323d43bf88f2873f0e7417e829700024064474888912420db62f1801d00ce1dfc4b5832f21ae0db44f8439d85fa0a5c000901911d22224475889d0e1e18241ce8ea316a224aa1ced01911d622742c689210c3e14b4140912c86db1a0437e85e885fb00043a2876322c20a5c000901911ce0bf41b6839b138215d47a289108737) (ReplayFast.packedGroup 6 0x4c6358149029e050c6178cbf187e014c17983071f4a324c8f3805c80a7004c6358143187e0524617814f197e0544670813f17de02c2009c01300a602fc61f8141031230ba029c053197e054c0a5814519c230bc00a8c3e80a7314c0298c2f028230fc0a68ce100262fbc02a80c302550156009833a80a7004c02b805500a616e42db81a1033a33945fc808510da30fc0a380fb19c21e0c3d280ad08c616ac66e405d8b7216cc070401380ae016c2dc85b505e6004c670814d028e054c6178c3f197e062408183070616314c64981fb0fda411c02e40e185760b6c070405d97de06840ce8ce517f20214056930b08a2118c66a8cdd1a06196a009c05d187e050461782f300ae015402985b90b6e06840c4819d19ca314c5fc80fb010a1e0c00987a50f964c2c0978cd50a0a1162160c085052b06745fc411d8116042e0c48c5281c30794640405d85e60154029805b0b7216dc2da80e118260174079810b0206314c617808b02961e1c65f87ed060e07ec649405d85e6017402d813f17de16e42db85b5250e48a47cb85050a26336437683f910861fc40fd82c081c3017402d813f17de16dc2da80e1023a4a1c9148f970a0a144c66c86ed07f2210c3f882950583324c1838cbf1f4a052c61742958b7216d40fd82f3018200843d3425387160cbc494424b871608e41b48ff2848b2cdc8728b3e83932e1c8728b8a807b170c01f81c90cfe13242b78ad9007907763bf8252807b00fc0e481dd007a0004264856f0cfe11fc05b8c3b052a1eca01ec5c3039200fc0ee80b707a23e7c125877f099215bc7e681a30b623a4401583650cfe080c053803d09ae16cc39c824516462abc587843b0ce608e434c827724b509163bf8fcd06ca16cc1608ac1048a0d441c486670e122bd2125c24b0ab22cfc57d82c1878a3d52125c24b167e2c8c2028aae84972a745a68a1c83bb00fc2b781c90b86000444a41c980020ad201fc1c903ba00fc566879716d100fe0e4803f03be414a01fc1dd0aae0f5c338843906be07244a6895104962f6401f8afa84970774560835f0aae1ce433886030c1e181c57c800115ea19f434d906703c22b5c257823b069d0776532835f03920dac4a6895103ba2bec1bf824b02d615c40008b94849716cc6328961114621d4430850305821c9c36b41dd8aae0f5c338843906ea00fe3a6803f11ba236c82f884910c24564235911504960774042841d01ae41521b5c1c9078a1e221afc549039241c456641c983922c62125c4d70aae0f5c281814d09f90726338855707ae10e44b889750b6622442a4812520a621dc43a87930c06086420f884910c2237c23486b10a0612bc06b814d0f321f840e48aab08aa1a1c59e81e115622cfa0f0c0010cfa1b220e4c1c9049607821accedb17110d0e76d8bda868308e414f83d70f121fe4445888507524f7a19cc7131a710c760d78a148627090c0be835e85fb163c17dc5890559027e33e86fb013e1b3a16ed27922010b5e18086aa85ab2d949d38b1080cb0ac43158319039e0192166c2a901864e0c36c830b05d50a9e39286ec85331a9414bc281035904e61b2813884db0b342d8403b8d36133401d42698d160bea126c3810b9109261e1802c840b139c0b18ace840319a4a1a83f311263edc241878f1162171c1d7912c83f31a241b58c38825b050c825812c83d71964329809f81ca027a0d7c6a5035d004600886e683d3004416a41638022058a0e3c0110aa107160089416838300444d741b5802207020d3c0111285061e00889728307004447d40af802202ba0bdc0110c0905d60088aa682470044501411b802227ca088c01113dd028e00889e6814300444d1408d802217b203fc0110a9d01b6008900680d3004427040678022266a032c0111329018e0088992809b0044272404b80223e4a016c01100590106008807e803f1df41bd80110556012c00f91110d3a1c74061899f0e7e46dc290917700823f7c3008af31005012e34e887a803f0044155869d22ee19fc00f922306c208048db89470cc23f7c15382e904520a3c263928f06121b2200fc011003e0aac061867f0d3a1cfc1ac81830c2e110c020871b1efe044427440418e7e1a7433f83590c2e110c05182ab22ee004433f91b71fbe0bac1748105045200b414784c703d201dc44d401f85561a748bb90632052461446c92930dde02842bf8011128e46dc1ee8fdf080e0bac1ed8cae803b1a7430b401b8ac635aa00cc14302a237ea008c01b1216006400e80110b2e16442c5857b0aea24444848921087645e42ac8d290099006600885990b16165c00c84c90081006e00e801b2162239c3c780110b2e162c2cc848b0a0a007c3b185870096248443180188097440447c401b80ce00442cb85990b22162c03184bd00321b1c0254019803e0044032801b00321dbc09182a10365018e008858b0b32165c033801d138e45bc4e7876f00da018a033c5771211014634281cc803f007c0284063932e4e9c4ae401f802216642cb855500ca018c0338069003e061c488806d0ab22482036c06500c6006c1bf876f237a317a028c01f122200442c8858b0b2e05ac00e806500c6019c03481870e86012c485857b121230b43c988ed22d20136028804d0c720e141c7817b11f9007e0b5801d030224041c5801f204a23bc8b4401fa22e23e200ec01d0b2e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c1c5fc40818b6e16d40504059804231ac02a8ce110621f5c02c80808143123c1fb4059804231ac41c87c3106e1f9c0038c3f00b2036406980db19422fe466e81e911ee13ec65f82bb19ca03dc23c8023190102060038647187d015602a84f9185d01de2838a6c80e3034c035c19117f1015601b882f004231ac02a8c53004231ac41887d7000e30fc0c8863b17f101563e28007187e01142dc85b712f203ec283878319b20204045808518262fe425591da804320bc01b859519c213e40108c2e80a720e441b8007187e011400985b50b661094433820b00c203746508c61014208a46498cbf15723202023c007187e16d420b8415083210346708cdd19d233640b280ef020e058c4668c93197e221c6404021800e30fc02285b90b6e06740c48bf918a6021407d8782800f008466a800710da146c0958c2e804f16a46764021800e21b40238cdd00a632842da85b300aa055c8c6911f00d621643f2802119d2087420e86a90c3500860108027005230bc5f78071197e070410d80f724023202035c00700aa447c0108027005246340ab806b18a621b46178bef0f7e01dc6748071197e0704900825f190101c6271858500e20b3c390830880ef001c02a918d10da30bc01980531942011c66e80dd043a02b40628ce080d7001c4368c2f017e4b940358ce0808f011c2c88ce0808f10a40298ca100ee31ac02380e102b201b2007c5b70b6a104400740e1800e21b4020902d01d606c2060c3c3094611d47c285f303aa126c30b406d876a32fa023c20b00f201d403b8c6b0852014c65080070b7216dc816813510da314c01080f3185e01b40198cbf034e26346748c93083e011c06086491826022c3c140778852014c6508007002616e42db8157137602fc077820b18a6447c436802101e630bc019806d197e069c4c68ce91926107c02380c11826033c0458fa880db00843958ce9020e324c13280c1182501ae298806a80a7014c02ac055000e21b46708007185e01ae27b82ad19c9018e5ff8c9280ab056c215934080a7014c65f800700d63384215818300c602c46748cb50452324c6409127006a16d42d98055015a2ae4421406b81da055c0298cbf00d60104118805680d710b402b4053800e05647ef4007800e324c07081590606334c03b8cd500a6082c109820f19d2328403680e304d6304a029c12f185e00cc03b8cd501c205640038c93008e014c67082f3002616e42db85b503f61fcc3f587f1108a04c4115813f194201ac66e841b0b9e1e6c5fc80c901a230946098cd923ba122c1fb406b885203c4035413f81c204c411582f30b7216d40038c9303f61fac0978c2f006601dc66a830319a6011c0298ce100264cd466e842913760eb4635413185e616e42da8007192607ec3f687e100ee3354070815900a633842d98c810dbe04c420d841f19ba33a40468233194220f41278bf880171f8482385b323da4ccc5fc8451001504c617985b90b6a001c64981fb0fda1f842d98c810dbe038417f812f05de1fcc44087f1185e00cc03b8cd502b2011c009879b0192069c674861b05164efc650412f81c2001c64982f30b7216d42d981031f4a486c15d8c81041a47a203bc0e1000e324c0978c2f020601dc106921b190104be029812b89f23382070c05319c20384617812b09f23352095ccbf000e324c10882f30b7216d40fd87ed0fc2038461780f71902335c0298ce10e562f3467440f78b7216cc16381e481c3014c6708cbf000e324c108872b19d22fbc03b8cd51f4a02ce21686ab016608b42ea832680ef0bcc2dc85b5000e324c0fd87eb008e014c6708013006e105c3c584f519ca06840d58c6b00bb034c5fc4007860e32fc0298ce1000e015e3958ce8800f0c3c6698307197e038403b8131011a3374003852519b2015c06880d700b9001e0298ce100ee04c40468cdd083614140038227061e334c1838cbf06220c345f785b90b6e16d42d982a70be23e9442f8c2f19020b1c0f287df10760fe466c83ab131203b46354077861e334c1838cbf0622014c6708bef00ee1bb47d28c2f075631ac062cced0b4e13dc672407786220c345f786e900ee015c66c8427111901de1888bef00ee337406d86cd18d501de1138431137631ac06980cd00bb2fe49618c1280af014c67084110092001c1838cbf002616e42d9805719aa2ffc3558c811f4a00d46178799058e318a02bc05319c2104402480130b6e16d401b8061108a14cc1fc4007844e0c1c65f8311061a2fbc02c8057042e086c6408ca1039e2ffc66a8523000e336479f81ed02aa017403b8623052501762db85b3011a2e7c0208cdd182603a42478bf908c210fa029c15b00a601746498307197e015c10f8513267233a202ec05317de0844106821300ba32fc6408ce90e4a144c28e82ff086607fa02ec211042632fc99d8ce880a714640298c6b05e616e42da805d192607ec3f587d502b6004c062932919b9014e28c82f30b7216d402e8c9303f61fb40238053185e00cc2db817718a603dc3c38081011648ac609405d80ba31ac2d68cec81c30ea465040b18446018a056c51d19b20124009805508264d6a02ec30f19a60c1c1d58cbe80b7036c06c8cdd1942088c0c3405797de084410f8217192633a4640830d0622095a02ac5b70b6a141428e8cd908260fe2029cbef02e1004e2dc85b500b6) (ReplayFast.packedGroup 6 0x5c2b28ef90d4a0b9c8578586801f4e7c0148ecd042e003a014cefb1b8200cc9dc8e2a804738ac28c85291df63bd40148dc1006a3b3401183b509ee3a9477f8ecd1b8200cc0248efb1c564e7c00b858b0af61a940d88ef9202e363424791c70132003e0078e60804700d401485190a523bd47668dc11df638ac1da84f71d4a3bfc9cf847b1d9a38ac00b858b05f615ec3528ef919ae47740118d8d1a5a398201accf30276030c01a80291b82146477d84f71dfe0e342bd8303060e47740238eee806b00a40d88ed921b200d47778307008f36341358e7e806b026c043403181b6034c0668ef91a964a7c6c6402982aa040c2918cf3026a00861538fa48027106c00591eb1df1003e7668211043e39fc5ff8f008017104420b8ef507863bca003c05519c200d40038c3f001630bc07a80530042335403787c70f9a003c5fc84f719ca47b402c841119b1003e02a8ce1000e30fc0058c2f01ea00c402980450b7216dc3c384f7010a020c6728c531826005c260870280170154029802119aa001c61f8ce1006a003c5fc800b19ca330466c8411008e06844228c6b0f9a25e402d400f806a014c0108cd5000e30fc8f6819d032233646358c53082204dc023400b8aaa014c0108cd5014e002c64080130456003a009c555014e002c6408013004233540038c3f17de16e42da8cbf00521cac67491ef0baa00ac1e383c3012a07bc49e8cd90be202cc208804704e6210c64987f1110500a60108cd5005247bc02b401380a6008466a820b001e32fc10f821100c633a2007c15f243604149a281b68017008466a80530852002c10a8217194232fc07881c48017014c0038c3f001633a420f872b197e003c3ed8ced0b5e18ec635400f8062008466a80530852001c61f804500261e7c56e80c9038a3282005c03100a6008466a8007187e01142dc85b70b6a002c65f800f18d603bc0ae818919f6314c64980fb010a13cc443400f806a00c4029802119aa001c61f804500262fbc069800f025a336417982f70182324a005c0350062008466a80530852001c61f80450026057c0b1817b011a31ac0648ca1001e06fc66c800b0fad00d62828053004233540038c3f0a0e23fc66c4031804233540298033185e00d4640803117f2017c67080eb08ee10a44b391c5009633a43958cbe80bf03ac214816112ce010202ed1a52649014e0298ce100ab164c676405380a631ac0628c2f000e30fc02a80fb021501560298c6b018a30bc02e8c1300aa017c0c482c118a5017e0038c3f008a16e42db806f0f8e01843c3405d99ba014c63580c5185e017c02e806180620a5202ec0d1004233540038c3f008a004c2dc85b70f0e01743e3848b091e04a466c850521ed017e062811d185d01762dc85b71155014e66e841b01b6014c617802119aa001c61f805d17f2017c2838cd909ee4ccc23d8ce480bf001c61f84f7117e339402c87cc80bb001c61f80f50066011400985b90b6e06fc3ea87c50f0622fc0418055182501660108cd5000e30fc422804719b215bc9994055804233540038c3f0a0a141c96d8cd880a7337406d841b004233540038c3f002606fc3ea883b008e33649998451244a122c87b8505264a00240358c52808f16dc2da850707f100860108ce109ea339427c8c2f000e30fc0ca8c53034231ac15682f3035601749744027a3e2484403b4021804233740138052804300842db85b3082a0f640138c2f09f633942308bf9008e06646294047804216dc2d9841507b2009c61784fb19ca11845fc81a518d6036c0238cbf000e30fc2eb92e90646039a023c5b70b66008420a83d908c22fe40138c2f09f6339402381a518d5011e2db85b3004210541ec846117f2009c61784fb19ca00dc06d8167000e30fc02280130332314c02387bb1ebe0aec0df87d50fb21f143ce80c704160bcc19f4047808a1f1c3cc80c704163422013c0210b6e16cc0238ce908320f640138058808f058402a8cdd011a32840238cbf076a16ac635405b832a314a023c05519ba16dc2d98021008e0f640b080af0b3a03ac672846517f101562d985b70042011c02a83d880b3337402ac46108ba2fe40d58ce4808f05842dc85b300be10542068cdd19b20234650805518d6011c07787ed119a1f8464081e3049e0a5202ac161011a328402a8c13180e01b202ac161011a328421980551782016202ac05500b3099464940558be601842618446804320dc41788390fe21ec43e180210816017c20b8415083210346708cdd19d2336402a8ca100b230bc02d80e501d6304c5fc931f04ca122c6498061a48a00ac5e740598f8a016202dc007187e16e42da816102f62f0465f8883192501660038c3f257223dc17982bb0642368465f405580421064674841519ba105c670808d02c2014e61784fb0b3a3392010c02118d620bc3e28007187e01546708059185e058402980d901b6016c0388ca119ba324c62981e9022e32fa029c059185e00dc41c805519c2001c61f80450026018410580531942086c10a8cbf19020b6c7d64053800e30fc0228013107200dc030820b00aa338402c8c2f02c20084635882f0f8a20ec41885b70b6a061c66e80531826038c5ee88670866336467483f71faa08642458c93190242fc8598c5305e6031a029c05519c20164617816110661ea4417883b006e020466c805301d2)) (q (ReplayFast.packedGroup 6 0x2160388d5e810701dc0c34081854206da03bc22f0c8101c619a8337008101be31285ca80db06341b1406b8d0a1584222864522ca1dfc0cb8d6a80c7166c1fa406197b600f45f3405f862a001200ec73f0039015e02b93d480b315c402c405d962a016e0d78aa280b31dfc36d8a22807f00fc5d1405789ee0e1a02ac0370b61014e166810c809f09f4141879e80971df417040478efa21ea022c23115a60a3a007c047009e133c00785b30b6a2a3c54a81fd051e18f2007c0470afa011453e804b0e3e0b9c1c2869d001e298a027c57d14fa012c38f804705ce0e1434e804514c6013c007ca1b04ee294c11d869908721ce49e18a1b0cf204cc3fa825d27ca20044268fb503ea003c231849307d20fcc3008a94809f16cc2da9436809715fc53840478afe29c42bf857d14c6011453e8579006e1a645298a9915ee08ec33584b10d8e003c6898fb1196101164618291031d00de2aa858d05fa162c2b785710aca005c02280370afa15fc0238a8714c61a748bb804b16f243d45c2404b951e16cc3388a7104761a640078a7c808f1a748c7838522ee19ec92e86c90d9e180c023909d00962f145da8b8117ae2cbc14f86f68097135c54a85b50e12012c5b88b21062e199a025c4d720ba21dc43a88971c0e2394593829f16f1011e33d873f0c4e22a41e692150d6607445f99390806f011401b85711539011602480370b1a163c02380450ade192c5c785ef203901262c7858d0af60aba023c57d055d01162b280370b1e1634157857d151100de2b2856f0b1e16342aa8037008a0abc2bd804711ce1e3c1ea404792ee29a2022c777006f1c1c01b857b0b1e1634157857114fa01142aa84dd213e1e4c47693dc808b00dc2bd858f0b1a0abc2b8856f14c500de2b880370aaa171201bc56f0aaa192c69e8a56806b0e0c550800680630cbc5144029a4a638cc36840279aae3c6c2068f22804715e436340218cbe07aa00ac87f0579004e377850e801f1ce43c8400b807a2a42004cdcf058a3ba2003c007002a00c4715400780163bec0078deb0012370407a803319e2001c27780131dea104401087bd0f924c446639203053a26044a9832b043241ba010c0091b82003c6f581410fb200540df8e2a802b002c77d80090029004e004800b273e3bec6e084f717864cca005c00f1bd600246e0814119e2001c2ca8e2b0062002c0df87d50fae1f143dd88bf257223dc28284d5053a0c8c93e8ecd10164cec16582191e01002e2ca8e2b0062003c6f580091b8205040198045261e002c2c88ef8801716547158031001e37ac0048dc10282103c20e8ef51e0206fc3ea87c5117e4ae428280228013002401a800f1bd603ec009800b00423bca005c00b1df200a4004800f1bd616ac77d91f111fe3bd2010c00900163be40108009034213d477f401380163be40048013004316ac77d40138026363400590b71df1004e00480210196004a010c08b001e37ac0a387cb0f8e03ec004800b1df203bc0ae804500423a940468f01230e398411480410852108c7798ef5006e0f040138ba90f0e178c0448e7e8043003c6f581470012002c77c80ef02ba099473f81071e02107c10e82510025002e02480090342002c77d841b1a96035c77f8463008e383499387af10b612d4245800f1bd61ea43e480fb005247c477a90f7004101262ca8008805300242ca8028808f0624004403583123832014c00f1bd600240c48e0d01f6002c6a58efb0a0a01bc3e39047010a16642c78ef9265a3bfa005c19d0013003c6f58e2b00123bec0058e0d00624c9497485050a0e0bcc77a82fd1dfe16c447f802189ea3bca005c1951c5600c40048efb001e37ac0a18cf1000e3bfc2d892131b1a06fc3ea87d710761ec43e290470322352c4168083263e1144232846708b61a640558ef3046e10a499983df100a3bd41df800b0a0e47c409683f901fe03f489b400980423bcc2158e2b006205840078deb00120174706400980423bcc21581610a7a164477c85891dfe06446a584631c5600c42828008804338ac018800f1bd6008428293251c1a064401440218b223be42c48eff08ba1054715803102c2003c6f58143005206fc91280e70fae1f6c1058831108239540498ef50782123c1ec8d8d0c220082014c5911df2162477f8e2b0062352c0db845d082a003c6f58143037e489407387d70fb6122c8238841259e42940498d8d050a405c7524009801e37ac0a181bf264a002470681911a95008e179800f1bd64cec7c8804e8043037c2198f00802706746a5400f801e165477d800f02ae4b9c6798013002b370427b858f1dfd004e9c1802110d9003e011800f0f46469c77780151dea004c6c6826704d63a9473f822f060e38bc61140138956477421e400f802a3bd40118029001e4b6c9c1939e801f005477a80291df6004c71580230062075c9c1800e8053005477a802313ad005601a8ecd00524bfc70680151b8238ac0a4815b0062175c0df90890faa1f643d88c0b0b223c0477c8433045a4c0c02083b51b1a038c752403580524bfc70680151b8238ac0a4803302b6008c01881bf0faa1f6c3d8859126763be47809303109e2ea410e8d8d041639fc7528bdd060e4c52014c02327063bec2088e2b0092008c0188dc1001e469c27b8eff1df6104471580311df6054401181bf0fb6210493d830b0b16) (ReplayFast.packedGroup 6 0x46643bf8a9281031dfc2c6800d00ea0fec1c282e502d6030c990817f010a2f7c5d08fe911ce3f840918c6517a101d63bf8085010601d41c78a3e80eb1dfc042808327ce1c1c58089691aa2259419493dd0d2e1db447588e911de01d40fb8fa711121e544649355077a033420f82d8801b021404080830e0e1cdc3bf858d16820ca404385b3001a022419d8b0d22561b4c1b9888b09e23b22044c00d01021dfc041808501864c842dd8b41071e1c1c8b488e9111202248668b7e81132d042ba8f8f16ed0036040877f010602145a080870b1a1d5418d8365071e0ca44d0899d161a41d40dc8615101e204c41488cf163a0ee419282870019021e040877f010602145a083290e0e16345c1817f06ca3cea042c08101061c1c2c691410d160a24336808506524a2c5be92f9071e248c47588e906ca168c44e888902fe3eec043805116062d949ce84b116ea04545b6408786520e3c5be892325f2021c1d183fa810f0d940bf8a28810b0e441448081010616347d1923711de28f43ca868102fe0d941db832f27260c6c57e40818106163411f838b0472021434582891f4648dc4758a3d010205fa042c23f01061dfc51f40838d2e0e44041823b06d21c1c7df88e710360d34151911702021e844758fa723b21d9c462854b0fea474c13b919b1e761be40458331019a06fc3ea87d70f621f3c3f091af02e6092c499878d0ce6079412c4083810a1dfc04187070b1a4f9c9ee876d161a23ac0fa82a9010e0c6c1c0861f0cca2e0c49d86030c0e18fc52740878d2e08dc39b8b6f0c3e2c0c5c1923b16cd0216041877f0b1a021404393e71459021e15887070bee2fd41be83fb0c9a199434280870b664014475893b0c0602245d28697046e2aac0918bd481131c8c2fd824705ad021e5ef876d0e4607d412386010bf64e2417440858562020c383877f0b1a16d434880850bee2fd41be83fb0cca1a141c28fbf11d6048c044893b010d02262da8607010f2e846a08bd0810b4e4c383808527ce205a042ca8d248228b2041c58d010605fc34583911f4604e447540838cda1c1c04282a90106183c5a8824d1161020e0418085018619b4144868b0e0e1cdc2c6808701123e8c2d188eb11ce23bc30487fb113a206c3ca8fbb095e02340f8836904724f9406a80a7086a328c4d9408d8ff619b42c68b65149e4c84391836504f22f94053920c81130e2c5818b64810f0e4422b866d05121c1c7d185a311d6180c304889d149e3a2c391876d23222db2041c085018619b414487070b1a0df41fd9321070a3e8c91b85a311d623a444e888901064e7452e8e8b0c65020e3bf858d010a0fec1c28fa311d61fec144866d0e0e168c301829106fa0b94154831f05d61aac0ed827b076206242c98d5280630a240418031149a0e2c3ee408591964f9c5144051961601442cf40839db6183c1348a20810319b41b2818480ff1f4c7e0407b86ca05fc03d83731656183c596407b85a62b9a03cd20f080e1334368401d9876139c33e801c80ef170444c4075871e0ca43984073865228e2038c2df266501be92a907d0d9501a650a803d15d5019e44489d080433974735872b1cd9000e0108067182a0aac00186d101861d0c03482eb0a224cea034c1610a2214f2033c021055601dc155874301861444015d2df051d008602a800380ce01a42cb800300422b3c7cc8bbb099e133403883a28043165c0348bbb0006008403a8431099e01c4156802b00fe4aba034c597055613340da807700e60d84567820518e900ae260858680071df4001871f0e361bbc155801f004200ac03481050ee612847cc92930cc2090c0338acf005a0f3c71991c500dd01a6001871f05560bac9d882ef00561c6c3778021206e1dcc2508f99252619841218acf06120f3c0bc802c8057000c38f802b05561a7400f874306c2194c0338acf0de610c45dd93b102f606c2015c0030e3e0aac29b818902420d84911806706ba194c1028acf00f231d40da40038e86030c15585f100fe007c3a180c3055617c46818021006e000c329867b0d7a1b0435c836124c2044c274802b079601ec0398069177501ee0f685ca80d30084086801f18fe0aac03a822b00e601a400380050766375c1cb8a5880d30d5c0e940038186007c01b8743055617c401084c105ce0f342cc8003003a090c04040218afa0082032c2ab01860ba42a28082804301ec155802106c201943a182a7010a028c0f38068810b1d0c15382ab06c23e6416b808383b201a60be806880f7021c010c0670186046c1d1802080f301f4218842922920c141744021a26a090c12080690cc201941558179005a31c401080ef00e60102010c241226a0604061811b00420aac2c18075174e0ab426486c704fd01ce0c4895f04560baa033c2ab1181019615580c300ca019c3908243048201a408d86610b2e01cc03c807b226a020c8d49037159e0c240bc802d0a4e0f3a03dc0650186046c1d140658b2e01cc03d82ab01861d0c7cc8361011202141d180710e4a0b5c03282210caa18f47c64085855601ec0398089010a021a044c2ab06c23e6476c815512a9021e1d18f98810704844aa4075855601d4175816705de08ac051407582c2028c1558161010601d42d48acf046631d203ac161085e01d42be853c80eb0aac1b08f99031201d40b08083085e0e8c03885a91775))) (q (q (ReplayFast.packedGroup 6 0x2400e800510f230443bd876f1aa20cbc9ec8ee91dc6118c6a4401585221aec002400b801a0a62004c571001602140048083001a009c7e683930ebe1d7432686e3000e009409e80150a72006c00c8ac906e62c5200cc281000a41f4610933f0031006e00a80270ae2021400d82c8803314fc05885fb0bea3bac7368f390586207200ac009001a009c7e6802509ae002c0418085072615c400c87390b6200a402b8189172a0b540328ffb11d21c1c00a805a80530f9c03e8ff910f20012012c027001a020c0428393000e15c43ae86e30ebe19443268fcd0032009460880710fde0f9c9298cab0bf216c403e92b51ff20de4002805f142a181c3578af0804b009c00680830ae23f3400d819d038602e401283e50b2a015a00dc0270ae20064042800d0b62006c95b80e91775006e0068fcd0ae2006c4cc40278052003400c8571004e16c4298837f00160024041803d04de2d1201ec0850012020c5148125013500c6648802a8053002c00690b50dc6020c2b88019004e16c4298837f010a002429f8029112a077497680b70b0e14ec28a80410c42066c1c5826f22d228a4515806711d100a600580830ae200341bf8365010a002401483d112b200c402e40298ae20dfc0058085010600a43da8051274e2932014c00b06fe0d94042800901062ef4031857b0119009e1bf83650ae2002c00c80850012020c00681a3004e22542b68489198a0f4403e8ff9000a02540314027837a0dfc0058085004e026c2018a44804f068c1bf85710016006404280090106003401380291821009e60883e700fa3fe40028095177a1c1c866400b80120214041800a8033006401e800d06fe0e4c15a4019801a002401e837f237a0e4c01383850ae22e5463f816b0106001c01f855700320a4466d403f8e0e0214041809b06e6285403f8ac8807b02142b880090a7e020c0068745007e00f403481c9193e091201fc03f09821324004808300d601645b28d4316d901660418009007e132403585711c660034030805927ce2ada035c085007e1304264808300d628549d380a105a901ae0418e330ae20214004800d274e026c030c557219100fe042800d010600242b8803f1f9a0d9425e853f00d6018402ec05d161a4f9c55f406b801a0a5a031c53f00c201745868b83157e2dbc7aa909312ed01761c593a717962c7c59a8aad087619cc11c91d4807f38cc01f855700c63c7201fc4af007e0174032cb67274e2c52031c53f07ae0c7403080651669017601f82d500c60172032d3a71705018e1c5923105a901768948b0480af015c9ea8ca91e35006650a8847143100260048083001a1dbc2b88063004e0dfc8de8385072600645958b3100ba4f6c5964019803228541b980068033019400c832f0e0e248c9208ae680cb01ec0034063801a1dbc0048a89010e0024006876f15124e9c5134027801a15c41bf8f6480370584652401986862baa004c5750ac600243228365001a19f404480a300d61b6c0418123027a018c7198065003205ac00d8f1d1ece31a200dc32f0036459c9d38a0b18d21f04526401b9dbe11946a44019801a158c2cc867d0c8a01941d28591099a15d436d801b0366195c24f84a71f4a01bc0eb8355004e00645dc930f04160cb48d88d491dd2119476f4065801a065c237801a80c715d4035813d001a19f4041806300aa32440158c3080c7158c322867d001a06340d180ad0035002604480650aea1664035813d0106028c00685630db6022c0c6818903161654608800707ce494c65592b5190a00242318062811701ac09e8083001a158c04581a301261d64328855325ee3042049c6e9015a154a032c08900ca158c006808b06ca15d4091809880cb020c2b1808900d601942ba800d027a024c0418563011201ac051812300ca15dc2ba80ab1f62003436d8095000902ae09e816b015631fc0dd836514a20a7ca0c876a81570034049c0550fde4b7c4cc8197182100c636d803080cb00342b186db0246020c03585770aea02ac656808b06ca024c018c03100c902b61d38c108157058413640a3801a158c36d8a070ac6003436d8123144200342b186db00d6026c2bb824b14490286585824b1635014655e809500ca48dc028409b801a016402e406b80d6048c2b1800d0ace0d942ba80998db6020c0d68093012b0a240324093977a02365288a7b0dba28b2045c75d28421d7a044c089001a158c36d81230106022c3228a91011a2b041ac8b0e811b319c0468a1c81170d940458089001a158c36d8123143a2954046c3411461022e0418a908113020c548800d0ac61b6c04180891632159c3428575088a2ca46b5870b0a66065c44a848708da2cf2044ca1d14ca048c2b18083001a159c34284451ad6065c44a848707a23d54447881303be3b6c3a88b88810f2c249f38aba810b00343b7402987ce4bf40144083801a2052040c291117a001203ac277140d0036000877f001a28642c6807502fe0034286407587020dfc0068a07274e282a032ca150c1e281c1298a0a801b00341bf800d010a020c3bf858d02fe01d40618bf505ca4c843268653010201941fd82e5070a05ac8b488e71fc2298453d812317622a12032c7210cba091c032408181021dfc2c6800d00ea0fec1c28bf50cca0aac04280830e0e021c1948b5b044a3fa2043c58d001a01d41fd8385010a) (ReplayFast.packedGroup 6 0x365479083310666034420a903a802f1a7402384c90cfe006c8c9857f007a007c17086030afa3c646c988a7091e2a0478a925d006e234a009c03d14ea0f444538a8124ba2a0c3c283f300ed003e007867f09923f140538109005d003e007857914c9003e2bb803d0d2a1c1c3b288e70f1e44040094009a282003c2bc857d007e450434e80090066230c01b80390652005c299802b15a600c402b90371dc900c602292888057005c2be803080130d14015805f228215e40048034805715f48a0869d003621ec944856f0056011201ec06b146e00f400f804b14de171c46a8f4125160074539406b80d601b45398391009601ac0368a73007a007c05a8a6e80db0e64001406b807a012c537806b14e645040d7802e80d7012c537803d003e291c1c580b4809700f402584c914ae01ac533870b104601c433d8a6a80d700f42be806914e5012e01e801f00da29cc2be8a670e1614cc0378a6900d6156452b8d2f0c06012a037c57914e501b6036803d00d21c1c533916f14d201bc35a86bf00e2295c35b823520f201ce13a801f014e00bc33b884b220101c6299803d0aba208c9f78a6b11b622243538f4900e501be383803d00d2299c8b78a690a66135439a807100de295c2ae882327de349453588db0cf6443c353807381862892038c03d00d2299c8b7856514d101b601e801714e601a43838a6700da180c368801714e600f40348a6722de29a42c985650e0e00f48b78a6900da180c29986a5120e24140378a570aba4fbc75e8f2911b6087417680dd1112416c199939c80df00f46b080a70212283a036c533007a1314507406b807a42e453440698c6e15d434b83910e0e4e545094067a2821a74944860310f6006c00f88a707a245447b4402f80d628440098a1d00d2007c017806d215a2832017c013143a01a42ac806b1422137400f8ad1142a1d3446e88db11aa417c430886b111221c4842870b0a660b8c4088753273a24e403383d3029603e4017406d8d06004c50e80690ab201ac508801f0e1614cc3a588db11121a9c7a4806c80d7004c035406d8186281a010c8712109004e00980210af6283a010c013003e15d44158a1280272844009916f1425004e3b18021140e05d4505838b00da28345088baf11ae05ac47488e70aee444c3c78a0f06ce28646ad83a1280a004c50b402180da28342b48a1109da282c0c085770042283c1c286950a66151a036ca1122de1574509940f0aee283a034c5791425007e0348377142618dc1bb801f00d715f450e401f86ea0ddc50388190c6e01ac1bb90b9143a007400f8a0c80d70ddc508406990320d940884067a116436c4e84003a282007434e918f006e15e4173800307fa017c39985591e1901962d082ae80071c7c0328eed0e3e1c6c0328f750de215fc033914100d20a440018a1f1dae36241358e7a80d301948a086f10b3203b4148828f046212b4036835a80cb1c7c38e914100d2023c2bf80650e361654785808f231a0014035832904ee2822035c00521fa01e435d4069a2821bc42bf80670e3e1c6c103820880070dec00140418082003a032c0650e3a2842033c09d1c7e0d8a032c71f0e3a018e01f8a3900e62b8a030d10106ee09dc83d40518e0e236c47491030e91003e02881ac80130024007405f8012043a02ec0090b89016e004839480b30024146405780121b1a02ac0090dfd01460048af6809b002448f40438012246a020c009116900fe0048a7c807b002453840398012290201ac009150d00ce0048a52805b002454a4029801228ba013c00914c500960048a1a804700245474021809a0adc0e383630896113415c802c803b0a4400b401b89921a7402382310095005e00d8017001215e42be848114ea29ec56f8a7c802f00248a0800500362bdc00d857f0a6614148a080050af2005c01087750ee6008c79a804314de2a145a7801c8047156445e4021802e15e42999141205200842ac8a69150a080454140219e6a1654561401d8a0a3cd402183c913fe2a4a00dc01b00121a74023857d228215e401b8023003a29643258a74803b14cc3858f350b221b441b886ce803700242be8a7d0a661a740238a63228215e401b8023150e3cd487a8c91182a16446a28a8e8033002423e400d8012003200ac009006900460048a9c801b1a9445a400b80121a9445a81ae8013003400a800d0ede00242bc857117c21b8c33e869d0016133c39e84c9012e080c2cc8011114a027c00c85910dd61dec1a984cd0726430c00d801d023e0c040d980390c0100761798127000a05a40c98075065e37a471492e91c11006e9838d6f0c59006600580090ae200343b785790e7a03c4148867d07261a745f088a50992080c37186eb24ca025c2cc8011218640dc18c400b8032002c004877b0ae21d8c006867d072615f434e81e10462006c01d81b50056015200dc62d254a10b42d8819f00ad0066148800b801600243bd8571001a1dbc00e800500323f3400d8cc50912173403e92b5085a10842d881f307ea00844018d51033e093c5768262803715fc00281a3035201542be8c9123ba3eb40f991711aa20bc4613800518520a9401981d7065e098c08c93691c510066004800d003a001400c887900121dec2b8800d0ede15e46a8832f003609dc50a401b87ae006c2ab808080373ba478e92b5256e0f8200cc571001a)) (q (ReplayFast.packedGroup 6 0x4438393dd000a002c0198009002600a4061811b16a60044002800b0066004c014839100121c9432e84d309be00d4383801880270074008400b8026002c008838b006a0024008870709ae0066439804a8027002c01b80050012004438384df168e00a2005c00902d600640138039001600640138025068a239c01b80110e0e013402184d702de05b41a5802f007a01740248013005a2d0c1a482a3068e0fb4477879511d2222447588510e0e16fc2a5803f07de1e1c3cc829b0776037406784948027015c4758fa70022004c02d804e802723a444488eb20be0044383860300ce1cb401184f50025013e01b807f000900fe477879511d6225c42885e70bd6124c24c876904ca0eea017c57b00110066004857b002200642ab805c80330064004400b804a239c0088707009a010c0058091069608f4017402582d623a400480050c860094013803f09be00d421d804b8af600f2012c009086e10e401e85810069002e47580370012004439b86d500460094025803500aa002a025c575001100960138683004e00442b781cd004900fe00480110e0e00a414f86d7007348cc01a40378d2e0042004c0110d2e002401f80110e0e0014179804d008600dc01e90b111d623a47d38851113a21ac4448039005a13547ca8ae5273a219403e80fb07d20fac817896d0c06207c3e581f5009e02ec05e84b31eae09c201cc011007e00dc17c803c806f15dc01b802700221c1c7ed8034806f00dc011803f00221c1c01c88e90ec900e629980110e0e001444489d124e601f401640378aee00fc29984d50b86114400480110e0e00141798737006a3f3c35088e907d2218443588890a164e7443280fb12da180c20987c727561eec418802d0a860fc41ec8501057e23da004c0370012004401988e710360e2c88b8044806f002401b8039003600fc004803700720044016869111ce3f8401a88b3251a155421c843b004e012c01e403991d600e4012404b80ae01bc03288d325861dc201cc89d00b24dc201bc0050e8600244748889007e00dc1bd882100a6011400280110e460ac4383876d03ea0c6418f939c806f00dc008401da7ce0092004d0050021001601c8005007e0dbc04040058072002404088e71fc200142ba857b006a00f421d8082801715ec02e4005800a008c01c80290016135c00cc5750069002e00887130e6e25ec47380808013002c0124005807200441c78713009a010c01280090d163f0414492f90cda23ac47780290b4622743ca8fbb083a00341948b7d0c3200141de8365009601b406d894918824c3a004c03900be007401480c3004a0024008871306520e8c3b68f3b03ea00641b2806700ee44d4949831300e205e4124408380be006c01a800922ae05ac26b854c81033fbc008401d804a0ce400840038006007200dc01b0039005e00b801c801f003c00e407f9676007203ed405003901ee242801c80f3095400e40598d4a016203bcb7b003901d643d801c80e3509400e406fa0860072036c6a51d6901ae944801c80cf187400e40658d3e0072030c69b0039015e33f801c80a319ec00e404b8d4a18a2024c4c90039011e00f80508083007c3a4402f89ae136c26c9366803b00740178041003e2a6c034874b14f623543888cf6805f01042aa85590aba2a145308575088a29ec024801d008e15dc54d8385284600bc3889394809329440208559150a00bc88088d5003a2a6c3b385772845011e0c081c6802300240084045805e0092018d0050001000e8a088c32282007c0038003070a0dec0178a1f00c1006e29f800f000215dc2ba853f001e00c401f801b007719dc0174031806204441bd8037804a4f9c0144031807a42c4473878f00574404017401b807a007c3a488d51e8225dc0004017802e19dc5094017801e45045448707003e406a007c031005600f400d800f002e4fbc46a8f41006e29d42bc897714fd00de9f788db111221842ae867b0e6a1c2c29984d5281e37940618037221e289c2bc8a30806f34940328d1e806300c4015803d0036005c0078a7715021574a078579152100c6007802b007a10dc00d80170b664fbc41188dd0a5e2842015c01b002e003c2bb8a750f56208c30192f51501006e00b85750afa006a00bc00f006a15dc2ba803f0012004439b803d086e42c447580170cf600940e58022802f005c34d803f0012004401e90b111d6214482f88e70d2a10dc3a08737007600ac01185b30ce20cf411a86170896100401886c90c0640aa018c00900221a5439b85b32162239c21b8671067a23a4444886b11d6214438384af092a00c412a8723007213547ca939d05ea22ea018c6c504c20012015c69b0012004434a874124ba18f430e84af09260fa412a94250dc61c8c66685d9014a185a00bc03f0012004401e90b111d221ac015400f801e00240088027006a19fc264857513fa15dc01f83d1007a42c4474886b002e008c92e802b8e7600b200bc009002242c4475889720be0acc016869b2512180c009c8b70049003e0078a5b0026005c00dc0691511005e54480170b0e1c1c2648b250c0610b4024801b0b6214c46db872c8037425459282310369005e2c3856f1831004e52d84c90d4a1a742be801b008e0b848c986030afe007c00980170056497401b8067150100ae01e8a750e16180c486890f1506483c1f9869324da) (q (ReplayFast.packedGroup 4 0x28c2001c00b001a000c002400b8016003c52a800722820052007c0050016004c0058707000e28841978db72739001e003800d801a0a62003c0070022002c003800f14aa2924005800522de292c2998047226221ac5198ae500fa293c2bb83f30079004e0348a48801f004c0029141001e01042bf88d5004200f2009c03b0009001e002801f06f6001c01588d51e8200c2008c00b000a01a42be8a54801701140059141000a19dc008800f0afe178401e4011801645040d7400b800a002c3098001035d002e0028677002200f4168800100150046008857b00c2001488088db047e004c521940314fd004e8478004802300140098a97002200f40348a7922de15dc54140138bc6005c00880130079005e002828903f1004e0028c510472004c00b891300ca110403a856f00e601ea00bc00518a20002008c005008a08e488088d50cee0b440088a970fee004e000800e802300148a0800b8bc2003a004c005008a3d6c46d8889065e0024005939d14f1002e002857d00d22a5a004c32f000a01147ad88d51ed60aec38482dd0016005400480010f421022004c0090009002e0058005008a3d6c384832f05ba23547a08011007a15fc9ee85bc80230014001917d0b79002e00280451eb6235433b857b007a006c00b82370fed00260348000800b) (ReplayFast.packedGroup 2 0x14022910111ba1fec33b800d003e000c005800900c2001c39193e726de096c54881db00a2019c2ee8079266600040354007801a002c0048003000a011488088d51e821c34007803d22fa000c00380a8801f001488088db11121c347518603065e0ffc9ce80628017001c0028045220223547a08003200a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31385 : (runProg 6 (evenMask 217) (s31385,get4 s31385 0) p31385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h42 h60 h64 h78 h79 h86 h87 h96 h106 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have good : Claims4 f s31385 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3538,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u87 87),Z4708,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1813,Z6010,Z1813,Z1813⟩,⟨Z2665,Z7333,Z2665,Z2665⟩⟩,⟨⟨Z175,Z3756,Z175,Z175⟩,⟨(R u32 (R u23 Z1191 23) 32),(R (R Z5030 u15 15) u79 79),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z1972,Z6361,Z1972,Z1972⟩,⟨(R u117 Z2784 117),Z7601,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4068 u15 15) u79 79),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1372,Z5323,Z1372,Z1372⟩,⟨(R (R u42 Z2160 42) u58 58),Z6614,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u121 Z2981 121),(R Z7768 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4338,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1545 78),Z5564,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u111 Z2438 111),Z6978,(R u111 Z2438 111),(R u111 Z2438 111)⟩,(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R (R Z4938 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),(R Z6098 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2699,(R Z7433 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z218 65),Z3803,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1248 57),(R Z5074 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2008 111),Z6453,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2843 117),Z7648,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4116 u15 15) u79 79),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1395 32),Z5371,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 Z2226 111),(R Z6686 u64 64),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z3039 121),(R Z7822 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4407,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5694,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R u112 Z2493 112),Z7075,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3357⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,⟨(R u117 Z1067 117),(R (R Z4964 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),Z6202,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2729 53),(R Z7482 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3841,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1296,(R Z5114 u86 86),Z1296,Z1296⟩,⟨(R u112 Z2064 112),Z6494,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2901,Z7683,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z548 4),(R Z4174 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5427,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2302,Z6819,Z2302,Z2302⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4520,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u1 Z1663 1),Z5752,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7136 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3710,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u23 Z1132 23),(R (R Z4998 u15 15) u79 79),(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z1937,Z6294,Z1937,Z1937⟩,⟨(R u117 Z2751 117),(R Z7530 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3879,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1332,(R Z5164 u86 86),Z1332,Z1332⟩,⟨(R u121 Z2123 121),Z6549,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z7717 u64 64),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u68 Z587 68),Z4290,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1498,Z5523,Z1498,Z1498⟩,⟨(R u112 Z2376 112),Z6910,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3209⟩,⟨⟨Z885,Z4619,Z885,Z885⟩,⟨Z1761,Z5855,Z1761,Z1761⟩,⟨Z2611,Z7242,Z2611,Z2611⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3559,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z969 u87 87),(R (R (R Z4906 u15 15) u79 79) u86 86),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1817,Z6042,Z1817,Z1817⟩,⟨(R u60 Z2671 60),(R Z7352 u64 64),(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨(R u1 Z182 1),Z3778,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u32 Z1197 32),(R (R Z5035 u15 15) u79 79),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1976,Z6378,Z1976,Z1976⟩,⟨(R u53 Z2807 53),(R Z7626 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4080 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1376,Z5332,Z1376,Z1376⟩,⟨(R Z2210 u47 47),Z6634,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7787,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u78 Z679 78),Z4354,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z5583,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u112 (R u111 Z2481 111) 112),(R Z6991 u64 64),(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R (R Z4946 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),Z6110,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2714 u124 124),(R Z7443 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z244,Z3809,Z244,Z244⟩,⟨(R u121 Z1265 121),(R Z5082 u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u111 Z2020 111),Z6457,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z2878,Z7655,Z2878,Z2878⟩⟩,⟨⟨(R Z515 u15 15),(R Z4126 u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z5389,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R u111 Z2233 111),(R Z6700 u64 64),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u60 Z3061 60),Z7833,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u78 Z695 78),Z4472,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1611 32),Z5701,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 Z2497 112),Z7087,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3675,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1081,(R (R Z4970 u15 15) u79 79),Z1081,Z1081⟩,⟨(R u117 Z1911 117),Z6226,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2735 53),Z7501,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z334,Z3860,Z334,Z334⟩,⟨Z1305,(R Z5134 u86 86),Z1305,Z1305⟩,⟨(R u112 Z2070 112),Z6517,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2906,Z7693,Z2906,Z2906⟩⟩,⟨⟨(R u4 Z557 4),(R Z4182 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1459,Z5448,Z1459,Z1459⟩,⟨(R Z2319 u47 47),(R Z6838 u64 64),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u1 Z817 1),Z4532,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5802,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2582 u58 58),Z7159,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3425⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3718,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u23 Z1141 23),(R (R Z5004 u15 15) u79 79),(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨Z1945,Z6306,Z1945,Z1945⟩,⟨(R u53 Z2755 53),(R Z7556 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3883,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1336,(R Z5170 u86 86),Z1336,Z1336⟩,⟨(R Z2131 u106 106),Z6561,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2933 121),(R Z7729 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z595,Z4299,Z595,Z595⟩,⟨(R u32 Z1502 32),Z5531,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u78 Z2383 78),Z6934,(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z899,Z4644,Z899,Z899⟩,⟨Z1765,Z5864,Z1765,Z1765⟩,⟨Z2635,(R Z7247 u64 64),Z2635,Z2635⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z978 4),(R (R (R Z4912 u15 15) u79 79) u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),Z6058,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2679,(R Z7387 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z192 1),Z3784,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R Z5046 u15 15) u79 79),(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨Z1990,Z6402,Z1990,Z1990⟩,⟨(R u53 Z2817 53),Z7639,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4092 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1387,Z5357,Z1387,Z1387⟩,⟨(R u111 Z2216 111),Z6654,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3011 57),Z7797,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4368,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 (R u23 Z1562 23) 32),Z5672,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R u112 (R u111 Z2485 111) 112),(R Z7008 u64 64),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3335⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4951 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),Z6138,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2718 u124 124),Z7456,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R Z253 u14 14),Z3828,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u121 Z1274 121),(R Z5088 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2033,Z6477,Z2033,Z2033⟩,⟨(R Z2885 u64 64),Z7663,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z529,(R Z4136 u86 86),Z529,Z529⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5396,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨Z2242,Z6725,Z2242,Z2242⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R Z7842 u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u78 Z699 78),Z4483,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1618 32),Z5724,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u112 Z2506 112),(R Z7117 u64 64),(R u112 Z2506 112),(R u112 Z2506 112)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3684,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,(R (R Z4975 u15 15) u79 79),Z1090,Z1090⟩,⟨Z1924,Z6250,Z1924,Z1924⟩,⟨(R u117 Z2740 117),Z7510,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3866,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1317,(R Z5142 u86 86),Z1317,Z1317⟩,⟨Z2079,(R Z6531 u64 64),Z2079,Z2079⟩,⟨Z2910,Z7699,Z2910,Z2910⟩⟩,⟨⟨(R u4 Z564 4),(R Z4187 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1471,Z5463,Z1471,Z1471⟩,⟨(R u111 Z2334 111),(R Z6873 u64 64),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3196⟩,⟨⟨(R u65 Z843 65),Z4551,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5824,Z1712,Z1712⟩,⟨Z2600,(R Z7172 u64 64),Z2600,Z2600⟩,Z3445⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3733,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u23 Z1152 23),(R (R Z5010 u15 15) u79 79),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1957,Z6322,Z1957,Z1957⟩,⟨(R u53 Z2759 53),Z7568,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3903 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1340,(R Z5183 u86 86),Z1340,Z1340⟩,⟨(R u42 Z2141 42),(R Z6567 u64 64),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u121 Z2938 121),Z7744,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4309,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1509,Z5540,Z1509,Z1509⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z6945 u64 64),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,(R u111 Z3247 111)⟩,⟨⟨(R Z915 u86 86),Z4680,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1779,Z5954,Z1779,Z1779⟩,⟨Z2648,(R Z7271 u64 64),Z2648,Z2648⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R (R (R Z4917 u15 15) u79 79) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),Z6078,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u60 Z2684 60),Z7424,(R u60 Z2684 60),(R u60 Z2684 60)⟩⟩,⟨⟨(R u65 Z208 65),Z3791,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5052 u15 15) u79 79),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R Z2003 u47 47),Z6430,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 (R u23 Z2822 23) 53),Z7644,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u42 Z456 42),(R (R Z4108 u15 15) u79 79),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1391,Z5362,Z1391,Z1391⟩,⟨(R u111 Z2222 111),(R Z6670 u64 64),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3015 57),(R Z7807 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4386,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1592,Z5681,Z1592,Z1592⟩,⟨(R u112 (R u111 Z2489 111) 112),(R Z7030 u64 64),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3351⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3641,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4957 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1879 53),Z6162,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2724 53),Z7469,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3833,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1280 121),(R Z5106 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2055 u48 48),(R Z6490 u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2897,Z7673,Z2897,Z2897⟩⟩,⟨⟨Z543,(R Z4158 u86 86),Z543,Z543⟩,⟨(R Z1441 u96 96),Z5408,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u112 Z2273 112),Z6787,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7851 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z703 78),Z4509,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5741,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7124,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3692,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1097,(R (R Z4993 u15 15) u79 79),Z1097,Z1097⟩,⟨Z1931,Z6266,Z1931,Z1931⟩,⟨(R u117 Z2745 117),Z7516,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3875,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1327,(R Z5157 u86 86),Z1327,Z1327⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6541,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u57 Z2922 57),Z7707,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4258,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1487,Z5498,Z1487,Z1487⟩,⟨(R u42 Z2354 42),Z6886,(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3205⟩,⟨⟨Z859,Z4600,Z859,Z859⟩,⟨Z1735,Z5831,Z1735,Z1735⟩,⟨Z2607,(R Z7226 u64 64),Z2607,Z2607⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3739,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u23 Z1186 23),(R (R Z5024 u15 15) u79 79),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z1965,Z6342,Z1965,Z1965⟩,⟨(R u53 Z2763 53),Z7586,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4052 u15 15) u79 79) u86 86),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1363,(R Z5189 u86 86),Z1363,Z1363⟩,⟨(R u42 Z2151 42),(R Z6597 u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2944 121),(R Z7758 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4314,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1518,Z5557,Z1518,Z1518⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z6970 u64 64),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3292⟩,⟨⟨(R u23 Z935 23),Z4696,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1789,Z5989,Z1789,Z1789⟩,⟨Z2660,(R Z7282 u64 64),Z2660,Z2660⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z966 u87 87),Z4714,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1814,Z6014,Z1814,Z1814⟩,⟨Z2666,Z7334,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z176 1),Z3763,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u23 Z1192 23),(R (R Z5031 u15 15) u79 79),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨Z1973,Z6362,Z1973,Z1973⟩,⟨(R u117 Z2785 117),(R Z7604 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4076 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,Z5326,Z1373,Z1373⟩,⟨(R (R u42 Z2161 42) u58 58),Z6622,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7775 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z644,Z4346,Z644,Z644⟩,⟨(R (R Z1548 u86 86) u96 96),Z5573,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u111 Z2439 111),(R Z6981 u64 64),(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R (R Z4940 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),(R Z6100 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2704,Z7437,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z219 65),Z3805,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1253 57),(R Z5076 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2009,Z6454,Z2009,Z2009⟩,⟨(R u117 Z2844 117),Z7650,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4118 u15 15) u79 79),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1396,Z5372,Z1396,Z1396⟩,⟨(R u111 Z2228 111),Z6694,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z3040 121),(R Z7826 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4414,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5697,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R u112 Z2494 112),Z7076,(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3649,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4965 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),Z6210,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2731 53),(R Z7485 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3854,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1299,(R Z5129 u86 86),Z1299,Z1299⟩,⟨Z2066,Z6502,Z2066,Z2066⟩,⟨Z2903,(R Z7684 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z551 4),(R Z4175 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5430,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2304,Z6821,Z2304,Z2304⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4521,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u65 Z1689 65),Z5790,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z7144 u64 64),Z2560,Z2560⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3712,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u23 Z1134 23),(R (R Z5000 u15 15) u79 79),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z1939,Z6298,Z1939,Z1939⟩,⟨(R u117 Z2752 117),(R Z7538 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3880,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1333,(R Z5166 u86 86),Z1333,Z1333⟩,⟨(R u121 Z2125 121),Z6550,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),(R Z7722 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4296,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1499,Z5524,Z1499,Z1499⟩,⟨(R u112 Z2377 112),Z6912,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3211⟩,⟨⟨Z887,Z4620,Z887,Z887⟩,⟨(R Z1762 u106 106),Z5856,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2613,Z7243,Z2613,Z2613⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3563,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,(R (R (R Z4907 u15 15) u79 79) u86 86),Z970,Z970⟩,⟨Z1818,Z6046,Z1818,Z1818⟩,⟨(R u60 Z2674 60),Z7358,(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨(R u1 Z186 1),Z3780,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1198,(R (R Z5042 u15 15) u79 79),Z1198,Z1198⟩,⟨Z1977,Z6386,Z1977,Z1977⟩,⟨(R u53 Z2808 53),Z7633,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4088 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1377,Z5334,Z1377,Z1377⟩,⟨(R Z2212 u47 47),Z6638,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z7790 u64 64),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u78 Z680 78),Z4356,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1557 32),Z5586,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R u111 Z2482 111) 112),Z6997,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3619,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R (R Z4947 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),Z6114,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2715,(R Z7452 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R Z249 u14 14),Z3823,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1268 121),(R Z5083 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 Z2021 111),Z6462,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2880 u64 64),Z7656,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z517,(R Z4128 u86 86),Z517,Z517⟩,⟨(R u60 Z1403 60),Z5391,(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨(R u111 Z2234 111),(R Z6710 u64 64),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u60 Z3072 60),(R Z7836 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u78 Z696 78),Z4480,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1612 32),Z5703,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u112 Z2498 112),Z7089,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3376⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3677,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,(R (R Z4971 u15 15) u79 79),Z1082,Z1082⟩,⟨(R u117 Z1914 117),Z6234,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2736 53),Z7502,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3861,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1310 u58 58),(R Z5136 u86 86),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2072,Z6518,Z2072,Z2072⟩,⟨Z2907,Z7695,Z2907,Z2907⟩⟩,⟨⟨(R u4 Z560 4),(R Z4184 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1464,Z5450,Z1464,Z1464⟩,⟨Z2320,(R Z6847 u64 64),Z2320,Z2320⟩,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u1 Z819 1),Z4536,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1700 65),Z5806,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2584 u58 58),(R Z7162 u64 64),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3719,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u23 Z1146 23),(R (R Z5006 u15 15) u79 79),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z1949,Z6309,Z1949,Z1949⟩,⟨(R u53 Z2756 53),(R Z7560 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3884,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1337,(R Z5171 u86 86),Z1337,Z1337⟩,⟨(R u42 Z2137 42),Z6562,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u121 Z2934 121),(R Z7732 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z599,Z4300,Z599,Z599⟩,⟨(R u32 Z1504 32),Z5534,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u78 Z2384 78),Z6935,(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R Z911 u86 86),Z4648,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1770,Z5865,Z1770,Z1770⟩,⟨Z2639,(R Z7256 u64 64),Z2639,Z2639⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R (R (R Z4913 u15 15) u79 79) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z6061,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u60 Z2680 60),(R Z7397 u64 64),(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u65 Z202 65),Z3786,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1231 u86 86) u87 87),(R (R Z5047 u15 15) u79 79),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨(R Z1998 u47 47),Z6409,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2818 53),Z7641,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4098 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,Z5358,Z1388,Z1388⟩,⟨Z2219,Z6657,Z2219,Z2219⟩,⟨(R u57 Z3012 57),Z7801,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4374,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1566,Z5675,Z1566,Z1566⟩,⟨(R u112 (R u111 Z2486 111) 112),(R Z7015 u64 64),(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,Z3337⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3635,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4952 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),Z6146,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2721 53),Z7457,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3829,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1276 121),(R Z5094 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2040,Z6478,Z2040,Z2040⟩,⟨Z2892,(R Z7666 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z535,(R Z4142 u86 86),Z535,Z535⟩,⟨(R u60 (R u32 Z1413 32) 60),Z5403,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z6730 u64 64),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),Z7844,(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u78 Z700 78),Z4491,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1620 32),Z5727,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7120,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3384⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3689,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1093,(R (R Z4977 u15 15) u79 79),Z1093,Z1093⟩,⟨Z1925,Z6253,Z1925,Z1925⟩,⟨(R u117 Z2741 117),(R Z7511 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3868,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1322,(R Z5143 u86 86),Z1322,Z1322⟩,⟨Z2083,Z6533,Z2083,Z2083⟩,⟨Z2911,Z7700,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z566 4),(R Z4188 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1473,Z5479,Z1473,Z1473⟩,⟨Z2346,(R Z6877 u64 64),Z2346,Z2346⟩,Z3197⟩,⟨⟨(R u65 Z845 65),Z4552,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u42 Z1720 42),Z5826,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2601,Z7195,Z2601,Z2601⟩,Z3446⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3735,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u23 Z1153 23),(R (R Z5011 u15 15) u79 79),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1961,Z6326,Z1961,Z1961⟩,⟨(R u53 Z2760 53),Z7574,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z387,Z3958,Z387,Z387⟩,⟨Z1341,(R Z5185 u86 86),Z1341,Z1341⟩,⟨(R u42 Z2143 42),(R Z6568 u64 64),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u121 Z2939 121),(R Z7747 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4310,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1511 32),Z5541,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u78 Z2394 78),(R Z6958 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R u111 Z3256 111)⟩,⟨⟨(R Z916 u86 86),Z4686,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1782,Z5958,Z1782,Z1782⟩,⟨Z2649,Z7273,Z2649,Z2649⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R (R (R Z4919 u15 15) u79 79) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),Z6082,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2689,Z7428,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z212 65),Z3797,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1235,(R (R Z5053 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2004,Z6434,Z2004,Z2004⟩,⟨(R u117 Z2833 117),Z7645,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4113 u15 15) u79 79),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1392,Z5367,Z1392,Z1392⟩,⟨Z2223,Z6674,Z2223,Z2223⟩,⟨(R u121 Z3036 121),(R Z7811 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4398,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5685,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u112 (R u111 Z2490 111) 112),(R Z7033 u64 64),(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3642,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R (R Z4958 u15 15) u79 79),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u53 Z1885 53),(R Z6166 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),(R Z7473 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z281,Z3835,Z281,Z281⟩,⟨Z1288,(R Z5107 u86 86),Z1288,Z1288⟩,⟨(R Z2056 u48 48),(R Z6491 u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2898,(R Z7677 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R Z544 u79 79),(R Z4166 u86 86),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5411,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u112 Z2275 112),(R Z6792 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z704 78),Z4510,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5745,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7126,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3696,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1098,(R (R Z4994 u15 15) u79 79),Z1098,Z1098⟩,⟨Z1933,Z6274,Z1933,Z1933⟩,⟨(R u117 Z2747 117),Z7520,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3876,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1328,(R Z5159 u86 86),Z1328,Z1328⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6542,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u57 Z2926 57),Z7708,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4266,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1495,Z5499,Z1495,Z1495⟩,⟨Z2356,Z6897,Z2356,Z2356⟩,Z3206⟩,⟨⟨Z864,Z4604,Z864,Z864⟩,⟨Z1744,Z5834,Z1744,Z1744⟩,⟨Z2608,Z7227,Z2608,Z2608⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3741,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R (R Z5025 u15 15) u79 79),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z1968,(R Z6346 u64 64),Z1968,Z1968⟩,⟨(R u117 Z2780 117),(R Z7587 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4058 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1364,(R Z5192 u86 86),Z1364,Z1364⟩,⟨(R u42 Z2154 42),Z6602,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z2945 121),(R Z7762 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4322,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1532 78),Z5558,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u112 (R u111 Z2432 111) 112),Z6972,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,(R u112 Z3293 112)⟩,⟨⟨Z941,Z4704,Z941,Z941⟩,⟨Z1790,Z5990,Z1790,Z1790⟩,⟨Z2661,(R Z7286 u64 64),Z2661,Z2661⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3553,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z967,Z4732,Z967,Z967⟩,⟨Z1815,(R Z6026 u64 64),Z1815,Z1815⟩,⟨Z2667,(R Z7342 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z180 1),Z3775,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1195,(R (R Z5032 u15 15) u79 79),Z1195,Z1195⟩,⟨Z1974,Z6370,Z1974,Z1974⟩,⟨(R u117 Z2787 117),(R Z7617 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4077 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1374,Z5328,Z1374,Z1374⟩,⟨Z2189,(R Z6626 u64 64),Z2189,Z2189⟩,⟨Z2999,(R Z7781 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z645,Z4348,Z645,Z645⟩,⟨Z1553,Z5575,Z1553,Z1553⟩,⟨(R u111 Z2444 111),Z6983,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R (R Z4941 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),Z6102,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2705,Z7438,Z2705,Z2705⟩⟩,⟨⟨Z225,Z3806,Z225,Z225⟩,⟨(R u57 Z1254 57),(R Z5077 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u111 Z2012 111),Z6455,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2859,(R Z7651 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z493,(R (R Z4119 u15 15) u79 79),Z493,Z493⟩,⟨(R u60 Z1398 60),Z5382,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2230,(R Z6697 u64 64),Z2230,Z2230⟩,⟨(R u121 Z3041 121),(R Z7829 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4416,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1607 32),Z5698,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u112 Z2495 112),(R Z7081 u64 64),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3372⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3651,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z4967 u15 15) u79 79),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u117 Z1905 117),Z6214,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2732 53),(R Z7488 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z3858,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1300,(R Z5130 u86 86),Z1300,Z1300⟩,⟨(R u112 Z2067 112),Z6510,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2904,(R Z7687 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z554 4),(R Z4176 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,Z5445,Z1447,Z1447⟩,⟨(R Z2316 u47 47),Z6825,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3158⟩,⟨⟨Z811,Z4523,Z811,Z811⟩,⟨(R u65 Z1692 65),Z5794,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R Z7151 u64 64),Z2576,Z2576⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3713,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u23 Z1135 23),(R (R Z5001 u15 15) u79 79),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z1942,Z6301,Z1942,Z1942⟩,⟨Z2753,(R Z7545 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z367 68),Z3881,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1334,(R Z5167 u86 86),Z1334,Z1334⟩,⟨(R u121 Z2126 121),Z6553,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2931 121),Z7723,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4297,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,Z5526,Z1500,Z1500⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z6916 u64 64),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z888,Z4632,Z888,Z888⟩,⟨(R Z1763 u106 106),Z5858,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2623,Z7244,Z2623,Z2623⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3564,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R (R (R Z4909 u15 15) u79 79) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z6050,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u60 Z2675 60),(R Z7361 u64 64),(R u60 Z2675 60),(R u60 Z2675 60)⟩⟩,⟨⟨(R u1 Z187 1),Z3782,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u32 Z1202 32),(R (R Z5043 u15 15) u79 79),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1981,Z6394,Z1981,Z1981⟩,⟨(R u53 Z2809 53),Z7637,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4089 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,Z5336,Z1381,Z1381⟩,⟨Z2213,Z6646,Z2213,Z2213⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z7793 u64 64),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u78 Z681 78),Z4362,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 (R u23 Z1558 23) 32),Z5661,(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R u112 (R u111 Z2483 111) 112),(R Z7000 u64 64),(R u112 (R u111 Z2483 111) 112),(R u112 (R u111 Z2483 111) 112)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R (R Z4948 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),Z6121,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2716 u124 124),Z7454,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3826,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1270 121),(R Z5084 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2026,Z6469,Z2026,Z2026⟩,⟨(R Z2881 u64 64),Z7658,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4130 u86 86),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 Z1405 32),Z5393,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2235,Z6716,Z2235,Z2235⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),Z7838,(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u78 Z697 78),Z4481,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1614 32),Z5704,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u112 Z2499 112),Z7093,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3378⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3682,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,(R (R Z4973 u15 15) u79 79),Z1087,Z1087⟩,⟨(R u117 Z1917 117),Z6238,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2737 117),Z7504,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3862,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1311 u58 58),(R Z5137 u86 86),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u112 Z2073 112),(R Z6529 u64 64),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2908,(R Z7696 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z561 4),(R Z4185 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1469,Z5453,Z1469,Z1469⟩,⟨(R Z2321 u47 47),(R Z6855 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u1 Z825 1),Z4540,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),Z5813,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2585 u58 58),(R Z7166 u64 64),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3721,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u23 Z1148 23),(R (R Z5007 u15 15) u79 79),(R u23 Z1148 23),(R u23 Z1148 23)⟩,⟨Z1951,Z6310,Z1951,Z1951⟩,⟨(R u53 Z2757 53),(R Z7566 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3885,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1338,(R Z5179 u86 86),Z1338,Z1338⟩,⟨(R u42 Z2138 42),(R Z6565 u64 64),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2936 121),Z7737,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z618,Z4306,Z618,Z618⟩,⟨Z1505,Z5536,Z1505,Z1505⟩,⟨(R u112 Z2388 112),Z6937,(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z913 u86 86),Z4676,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1771,Z5868,Z1771,Z1771⟩,⟨Z2645,(R Z7264 u64 64),Z2645,Z2645⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4915 u15 15) u79 79) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),Z6070,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u60 Z2681 60),Z7404,(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R u65 Z206 65),Z3787,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R Z5049 u15 15) u79 79),(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨(R Z2001 u47 47),Z6418,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2820 53),(R Z7642 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z436,(R (R Z4100 u15 15) u79 79),Z436,Z436⟩,⟨Z1389,Z5359,Z1389,Z1389⟩,⟨(R u111 Z2220 111),Z6658,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3013 57),(R Z7802 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4378,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u23 Z1568 23),Z5678,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u112 (R u111 Z2487 111) 112),(R Z7021 u64 64),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3339⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3637,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R (R Z4954 u15 15) u79 79),Z1023,Z1023⟩,⟨Z1871,Z6150,Z1871,Z1871⟩,⟨(R u53 Z2722 53),(R Z7460 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3830,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1277 121),(R Z5101 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2052 u48 48),Z6486,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2894,Z7668,Z2894,Z2894⟩⟩,⟨⟨(R Z540 u79 79),(R Z4148 u86 86),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1422,Z5404,Z1422,Z1422⟩,⟨(R u60 (R u42 Z2256 42) 60),Z6734,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7845 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z701 78),Z4496,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1623 32),Z5730,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7122,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3690,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1095,(R (R Z4978 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1926,Z6254,Z1926,Z1926⟩,⟨(R u117 Z2742 117),Z7512,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3873,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1325,(R Z5146 u86 86),Z1325,Z1325⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6537,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2920 57),Z7703,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4254,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1475,Z5486,Z1475,Z1475⟩,⟨Z2348,(R Z6880 u64 64),Z2348,Z2348⟩,Z3199⟩,⟨⟨(R u65 Z849 65),Z4592,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u42 Z1726 42),Z5828,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2602,Z7196,Z2602,Z2602⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3737,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,(R (R Z5021 u15 15) u79 79),Z1182,Z1182⟩,⟨Z1962,Z6330,Z1962,Z1962⟩,⟨(R u53 Z2761 53),Z7576,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3966,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1344,(R Z5186 u86 86),Z1344,Z1344⟩,⟨(R u42 Z2147 42),Z6570,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u121 Z2942 121),(R Z7753 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4311,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1513 32),Z5553,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 (R u111 Z2428 111) 112),Z6965,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,(R u111 Z3257 111)⟩,⟨⟨Z917,Z4688,Z917,Z917⟩,⟨Z1787,Z5970,Z1787,Z1787⟩,⟨Z2658,(R Z7277 u64 64),Z2658,Z2658⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4920 u15 15) u79 79) u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),Z6086,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2693,Z7429,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z213 65),Z3800,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1239 57),(R (R Z5056 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2005 111),Z6442,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2834 117),Z7646,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4114 u15 15) u79 79),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1393,Z5368,Z1393,Z1393⟩,⟨Z2224,Z6682,Z2224,Z2224⟩,⟨(R u121 Z3037 121),(R Z7814 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4405,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5686,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u112 Z2491 112),(R Z7036 u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3644,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z4960 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1887 53),Z6174,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2726 53),(R Z7478 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u23 Z291 23),Z3837,(R u23 Z291 23),(R u23 Z291 23)⟩,⟨Z1290,(R Z5109 u86 86),Z1290,Z1290⟩,⟨(R u112 Z2058 112),(R Z6492 u64 64),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2899,Z7678,Z2899,Z2899⟩⟩,⟨⟨(R Z545 u79 79),(R Z4170 u86 86),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5414,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6798,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z758,Z4511,Z758,Z758⟩,⟨(R (R u32 Z1631 32) u64 64),Z5746,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7127 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3707,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1100,(R (R Z4996 u15 15) u79 79),Z1100,Z1100⟩,⟨Z1935,Z6278,Z1935,Z1935⟩,⟨(R u117 Z2748 117),(R Z7521 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3877,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1329,(R Z5161 u86 86),Z1329,Z1329⟩,⟨(R u57 Z2095 57),Z6545,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),Z7710,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4272,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1496,Z5505,Z1496,Z1496⟩,⟨(R u42 Z2365 42),(R Z6900 u64 64),(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3207⟩,⟨⟨Z879,Z4608,Z879,Z879⟩,⟨Z1750,Z5837,Z1750,Z1750⟩,⟨Z2609,Z7228,Z2609,Z2609⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3743,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u23 Z1189 23),(R (R Z5027 u15 15) u79 79),(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨Z1969,Z6350,Z1969,Z1969⟩,⟨(R u117 Z2781 117),Z7595,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4064 u15 15) u79 79),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1367,Z5313,Z1367,Z1367⟩,⟨(R (R u42 Z2157 42) u58 58),Z6606,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u121 Z2977 121),Z7764,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4328,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1533,Z5560,Z1533,Z1533⟩,⟨(R u112 (R u111 Z2433 111) 112),Z6976,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,(R u112 Z3298 112)⟩,⟨⟨Z952,Z4705,Z952,Z952⟩,⟨Z1805,Z5998,Z1805,Z1805⟩,⟨Z2662,(R Z7289 u64 64),Z2662,Z2662⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3557,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z968 u87 87),(R (R (R Z4905 u15 15) u79 79) u86 86),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1816,Z6030,Z1816,Z1816⟩,⟨(R u60 Z2668 60),Z7349,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u1 Z181 1),Z3776,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u32 Z1196 32),(R (R Z5034 u15 15) u79 79),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1975,Z6374,Z1975,Z1975⟩,⟨Z2806,(R Z7622 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4079 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,Z5329,Z1375,Z1375⟩,⟨Z2198,Z6630,Z2198,Z2198⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7786 u64 64),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R Z651 u79 79),Z4350,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1554 32),Z5576,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 (R Z2453 u79 79) 111),Z6986,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R (R Z4944 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),Z6106,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2713 u124 124),Z7439,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z228,Z3808,Z228,Z228⟩,⟨Z1256,(R Z5080 u86 86),Z1256,Z1256⟩,⟨(R u111 Z2014 111),Z6456,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2865,Z7654,Z2865,Z2865⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4120 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1399 32),Z5388,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u111 Z2232 111),(R Z6698 u64 64),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u60 Z3060 60),(R Z7832 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u78 Z694 78),Z4420,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1609 32),Z5700,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u112 Z2496 112),Z7084,(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3671,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1077,(R (R Z4968 u15 15) u79 79),Z1077,Z1077⟩,⟨(R u117 Z1907 117),Z6218,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2734 53),(R Z7500 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z3859,(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1302,(R Z5132 u86 86),Z1302,Z1302⟩,⟨Z2068,Z6514,Z2068,Z2068⟩,⟨Z2905,Z7691,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z555 4),(R Z4181 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1453,Z5446,Z1453,Z1453⟩,⟨(R Z2318 u47 47),(R Z6828 u64 64),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z814 1),Z4524,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5795,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2581 u58 58),(R Z7157 u64 64),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3716,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u23 Z1137 23),(R (R Z5003 u15 15) u79 79),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z1944,Z6302,Z1944,Z1944⟩,⟨(R u53 Z2754 53),(R Z7551 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3882,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1335,(R Z5168 u86 86),Z1335,Z1335⟩,⟨(R u121 Z2128 121),Z6554,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2932 121),(R Z7726 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4298,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1501 32),Z5528,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2382,(R Z6931 u64 64),Z2382,Z2382⟩,(R Z3233 u64 64)⟩,⟨⟨Z892,Z4634,Z892,Z892⟩,⟨(R Z1764 u106 106),Z5859,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2634,Z7246,Z2634,Z2634⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4910 u15 15) u79 79) u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),Z6054,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u60 Z2677 60),(R Z7369 u64 64),(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨(R u1 Z188 1),Z3783,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R Z5045 u15 15) u79 79),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z1984,(R Z6398 u64 64),Z1984,Z1984⟩,⟨(R u53 (R u23 Z2810 23) 53),Z7638,(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4091 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z5339,Z1384,Z1384⟩,⟨(R Z2215 u47 47),(R Z6649 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3010 57),(R Z7796 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4364,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1560 32),Z5662,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 (R u111 Z2484 111) 112),Z7005,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,Z3331⟩⟩,⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨(R u68 Z1013 68),(R (R Z4950 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),Z6129,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2717 u124 124),Z7455,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z251,Z3827,Z251,Z251⟩,⟨(R u121 Z1271 121),(R Z5087 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2030,Z6470,Z2030,Z2030⟩,⟨(R Z2883 u64 64),(R Z7659 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4134 u86 86),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z5395,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2239,Z6719,Z2239,Z2239⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),(R Z7839 u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u78 Z698 78),Z4482,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1617 32),Z5719,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u112 Z2500 112),Z7108,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3380⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3683,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R (R Z4974 u15 15) u79 79),Z1088,Z1088⟩,⟨Z1919,Z6245,Z1919,Z1919⟩,⟨(R u117 Z2738 117),Z7508,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3864,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1316,(R Z5140 u86 86),Z1316,Z1316⟩,⟨(R u112 Z2076 112),(R Z6530 u64 64),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2909,Z7698,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z563 4),(R Z4186 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1470,Z5462,Z1470,Z1470⟩,⟨(R u111 Z2322 111),(R Z6862 u64 64),(R u111 Z2322 111),(R u111 Z2322 111)⟩,(R Z3183 u58 58)⟩,⟨⟨(R u65 Z840 65),Z4548,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z5816,Z1706,Z1706⟩,⟨Z2598,(R Z7169 u64 64),Z2598,Z2598⟩,Z3441⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3722,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u23 Z1151 23),(R (R Z5008 u15 15) u79 79),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1954,Z6318,Z1954,Z1954⟩,⟨(R u53 Z2758 53),Z7567,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3886,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1339,(R Z5182 u86 86),Z1339,Z1339⟩,⟨(R u42 Z2140 42),(R Z6566 u64 64),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2937 121),(R Z7740 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z619,Z4308,Z619,Z619⟩,⟨Z1507,Z5538,Z1507,Z1507⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6940,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3246⟩,⟨⟨Z914,Z4678,Z914,Z914⟩,⟨Z1777,Z5914,Z1777,Z1777⟩,⟨Z2647,Z7270,Z2647,Z2647⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R (R (R Z4916 u15 15) u79 79) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),Z6074,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u60 Z2683 60),Z7418,(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨(R u65 Z207 65),Z3789,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5050 u15 15) u79 79),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R Z2002 u47 47),Z6426,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 (R u23 Z2821 23) 53),Z7643,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨Z440,(R (R Z4104 u15 15) u79 79),Z440,Z440⟩,⟨Z1390,Z5361,Z1390,Z1390⟩,⟨(R u111 Z2221 111),Z6666,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z3014 57),Z7806,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4380,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u23 Z1571 23),Z5679,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u112 (R u111 Z2488 111) 112),(R Z7026 u64 64),(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3639,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R (R Z4955 u15 15) u79 79),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u53 Z1874 53),Z6154,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2723 53),(R Z7467 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3832,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1279 121),(R Z5103 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2053,(R Z6489 u64 64),Z2053,Z2053⟩,⟨Z2895,(R Z7672 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R Z541 u79 79),(R Z4156 u86 86),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1423,Z5407,Z1423,Z1423⟩,⟨(R u60 (R u42 Z2258 42) 60),Z6781,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7848 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z702 78),Z4508,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5731,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7123,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3386⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3691,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1096,(R (R Z4991 u15 15) u79 79),Z1096,Z1096⟩,⟨Z1928,Z6262,Z1928,Z1928⟩,⟨(R u117 Z2744 117),Z7514,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3874,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1326,(R Z5147 u86 86),Z1326,Z1326⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6538,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2921 57),(R Z7704 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4256,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1476,Z5487,Z1476,Z1476⟩,⟨(R u42 Z2353 42),(R Z6883 u64 64),(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3200⟩,⟨⟨(R u65 Z851 65),Z4599,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u42 Z1729 42),Z5830,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2606,(R Z7201 u64 64),Z2606,Z2606⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3738,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R (R Z5023 u15 15) u79 79),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z1963,Z6334,Z1963,Z1963⟩,⟨(R u53 Z2762 53),(R Z7577 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4050 u15 15) u79 79) u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1349,(R Z5188 u86 86),Z1349,Z1349⟩,⟨(R u42 Z2149 42),Z6585,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z2943 121),Z7755,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4312,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1515 32),Z5555,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 (R u111 Z2429 111) 112),Z6967,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3259⟩,⟨⟨(R u23 Z922 23),Z4692,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨Z1788,Z5982,Z1788,Z1788⟩,⟨Z2659,Z7278,Z2659,Z2659⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3594,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R (R Z4937 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),Z6094,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2698,Z7432,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z214 65),Z3801,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1242 57),(R Z5073 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2007,Z6450,Z2007,Z2007⟩,⟨(R u117 Z2835 117),Z7647,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4115 u15 15) u79 79),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1394,Z5369,Z1394,Z1394⟩,⟨Z2225,(R Z6685 u64 64),Z2225,Z2225⟩,⟨(R u121 Z3038 121),Z7821,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4406,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5693,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u112 Z2492 112),Z7042,(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3645,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4962 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1888 53),Z6193,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2728 53),Z7481,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3839,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1291,(R Z5111 u86 86),Z1291,Z1291⟩,⟨Z2059,Z6493,Z2059,Z2059⟩,⟨Z2900,(R Z7681 u64 64),Z2900,Z2900⟩⟩,⟨⟨Z546,(R Z4172 u86 86),Z546,Z546⟩,⟨(R Z1444 u124 124),Z5417,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2295,(R Z6805 u64 64),Z2295,Z2295⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4512,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1659,Z5749,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7131,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3708,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1102,(R (R Z4997 u15 15) u79 79),Z1102,Z1102⟩,⟨Z1936,Z6286,Z1936,Z1936⟩,⟨(R u117 Z2750 117),Z7525,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3878,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1330,(R Z5163 u86 86),Z1330,Z1330⟩,⟨(R u121 Z2121 121),Z6546,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),(R Z7711 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4282,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1497,Z5521,Z1497,Z1497⟩,⟨(R (R Z2372 u14 14) u48 48),Z6902,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,Z3208⟩,⟨⟨Z882,Z4616,Z882,Z882⟩,⟨(R Z1760 u106 106),Z5853,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2610,(R Z7237 u64 64),Z2610,Z2610⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3749,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R (R Z5028 u15 15) u79 79),(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z1971,Z6354,Z1971,Z1971⟩,⟨(R u117 Z2782 117),(R Z7596 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4066 u15 15) u79 79),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1370,Z5319,Z1370,Z1370⟩,⟨(R (R u42 Z2159 42) u58 58),Z6610,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u121 Z2979 121),(R Z7765 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4336,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1536 78),Z5562,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 (R u111 Z2435 111) 112),Z6977,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,(R u112 Z3304 112)⟩,⟨⟨Z958,Z4707,Z958,Z958⟩,⟨Z1808,Z6006,Z1808,Z1808⟩,⟨Z2663,(R Z7292 u64 64),Z2663,Z2663⟩,Z3536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31385 ok31385)
