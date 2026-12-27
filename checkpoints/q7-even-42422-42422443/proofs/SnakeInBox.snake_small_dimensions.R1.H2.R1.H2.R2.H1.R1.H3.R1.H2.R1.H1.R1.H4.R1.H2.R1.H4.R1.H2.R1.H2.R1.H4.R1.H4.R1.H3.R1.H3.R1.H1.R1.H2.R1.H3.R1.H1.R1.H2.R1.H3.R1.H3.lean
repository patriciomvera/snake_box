import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s33026 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3350935) (lf 90119) (lf 90119)) (node (lf 12416524455) (lf 117659824472116) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575462789254) (lf 972865487086747680) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16443580581) (lf 999902481704517658) (lf 16443580581) (lf 16443580581))) (node (node (lf 9597722763) (lf 3375473) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 15033368672) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920481182758551566) (lf 6124985643284297842702) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7315497005) (lf 7010555471708161441828) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161240211) (lf 983045) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796951) (lf 954858784151945262) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106587207) (lf 999913476015652878) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523817079) (lf 7674737348549831868472) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228128791) (lf 1135009369605242938) (lf 4228128791) (lf 4228128791)) (node (lf 4228341807) (lf 9371927876426256826426) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439131) (lf 990879889018322966) (lf 121510733439131) (lf 121510733439131)) (lf 3383707))) (node (node (node (lf 1597587) (lf 3391821) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 16912449590) (lf 11745452195) (lf 11745452195)) (node (lf 14027399365) (lf 882808887701962812) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777063) (lf 7010501426313609642016) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552868493) (lf 3424633) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719405) (lf 8264952087519248678956) (lf 3288719405) (lf 3288719405)) (node (lf 123159329734800) (lf 999881590177972238) (lf 123159329734800) (lf 123159329734800)) (node (lf 8523735087) (lf 8560081975002093977638) (lf 8523735087) (lf 8523735087))) (node (node (lf 84023517546404981246148614) (lf 918828887084204039) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 66524279119913) (lf 918833285265195060) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804653068487) (lf 7305631310497920057364) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543863466164312) (lf 7969930293024530235454) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2617548835) (lf 116556286296069) (lf 2617548835) (lf 2617548835)) (node (lf 1564849) (lf 8265105227498765598796) (lf 1564849) (lf 1564849)) (node (lf 139103053717709) (lf 999895884366217238) (lf 139103053717709) (lf 139103053717709)) (lf 3326229))) (node (node (node (lf 1171591) (lf 3490135) (lf 1171591) (lf 1171591)) (node (lf 90673421184014633310388236) (lf 123158993305676) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698504331) (lf 6493893502061884063756) (lf 14698504331) (lf 14698504331)) (node (lf 15638257865) (lf 7674674284960909033504) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288473615) (lf 3473791) (lf 3288473615) (lf 3288473615)) (node (lf 12148170899) (lf 94566053691436) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 7674566188674247294990) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 7010591507102250238000) (lf 958515) (lf 958515))) (node (node (lf 5972959257) (lf 963865986695086126) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559963) (lf 8486511179185817124916) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426882121) (lf 7674638249566820237332) (lf 66526426882121) (lf 66526426882121)) (node (lf 1711436586065690684) (lf 1044957173300133968) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 99517413499043) (lf 95669054717996) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624729795) (lf 139646433427534) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 999906879482658838) (lf 53332287299617) (lf 53332287299617)) (lf 3309861))) (node (node (node (lf 1187973) (lf 3473761) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488486540) (lf 126458065109076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 999889286625263628) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056429) (lf 999906880153747488) (lf 2056429) (lf 2056429))) (node (node (lf 14027071633) (lf 13691297868) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740181) (lf 8264952088618760306734) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530389) (lf 990888684574605326) (lf 119311307530389) (lf 119311307530389)) (node (lf 1728691) (lf 999903582692556848) (lf 1728691) (lf 1728691))) (node (node (lf 6107389979) (lf 1135006071070359604) (lf 6107389979) (lf 6107389979)) (node (lf 1423171021246464044) (lf 981902372551442486) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 123709622509721) (lf 6789095455934860443670) (lf 123709622509721) (lf 123709622509721)) (lf 17114783967)) (node (node (lf 8486285992611741450374) (lf 102266258800686) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295834821) (lf 1135026961187274842) (lf 14295834821) (lf 14295834821)) (node (lf 123709890961569) (lf 7674566195271317061658) (lf 123709890961569) (lf 123709890961569)) (lf 3359031)))) (node (node (node (node (lf 548875) (lf 3195205) (lf 548875) (lf 548875)) (node (lf 15637749925) (lf 12080578612) (lf 15637749925) (lf 15637749925)) (node (lf 5973286983) (lf 846767996055027750) (lf 5973286983) (lf 5973286983)) (node (lf 134156258181316) (lf 990896381961420826) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 10403045515) (lf 3482023) (lf 10403045515) (lf 10403045515)) (node (lf 96218744414351) (lf 138553901154406) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412365) (lf 990873291411587086) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484301) (lf 990893084097576996) (lf 16980484301) (lf 16980484301))) (node (node (lf 10182981044251920580612) (lf 16912449541) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 65424767508503) (lf 8043735274921919152174) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104419007622332438) (lf 122060555796494) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800679) (lf 990910677626060856) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228079631) (lf 963882479369502796) (lf 4228079631) (lf 4228079631)) (node (lf 69823216672815) (lf 1135009369001230394) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956933029675210) (lf 7674584207470803320854) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260681))) (node (node (node (lf 172037) (lf 3359055) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 116560715481146) (lf 12550758539) (lf 12550758539)) (node (lf 15638077641) (lf 120958896332860) (lf 15638077641) (lf 15638077641)) (node (lf 131407143297191) (lf 6494001599448057430048) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891447050372) (lf 3219847) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702697) (lf 963864884029079596) (lf 11879702697) (lf 11879702697)) (node (lf 5839167571) (lf 6789095451536813932558) (lf 5839167571) (lf 5839167571)) (node (lf 17114718383) (lf 7010609516003201613862) (lf 17114718383) (lf 17114718383))) (node (node (lf 963853893275631750) (lf 1008900880973791237) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511308765289750265880) (lf 8486421107193269551156) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9076798002144061571270) (lf 8560009907512451268628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 999917877283455038) (lf 1024123) (lf 1024123))) (node (node (lf 12013838499) (lf 117655797940229) (lf 12013838499) (lf 12013838499)) (node (lf 1548465) (lf 981896877006602316) (lf 1548465) (lf 1548465)) (node (lf 1135028616763703500) (lf 990893083158052886) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3162395))) (node (node (node (lf 139271) (lf 3293529) (lf 139271) (lf 139271)) (node (lf 95119232770189) (lf 139651667968076) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 7010438364923710062604) (lf 44535388872717) (lf 44535388872717)) (node (lf 893027) (lf 8560118000500578123808) (lf 893027) (lf 893027))) (node (node (lf 5435957261) (lf 11543814188) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 8486457131592242069548) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 8560009904213916385294) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811091) (lf 8560118009296671146032) (lf 811091) (lf 811091))) (node (node (lf 12416393367) (lf 1035923580733145134) (lf 12416393367) (lf 12416393367)) (node (lf 105015911276699) (lf 963882476215304246) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287332377) (lf 990893083023835156) (lf 53332287332377) (lf 53332287332377)) (lf 16980484317)) (node (node (lf 11611218085) (lf 112161729380396) (lf 11611218085) (lf 11611218085)) (node (lf 46734412161093) (lf 8486511196778003169364) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401054597152) (lf 990906277297782806) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326247))) (node (node (node (lf 1253521) (lf 3408231) (lf 1253521) (lf 1253521)) (node (lf 26941189349415) (lf 119861129461846) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629957) (lf 999895883695128588) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958091) (lf 8560181050895361425440) (lf 1958091) (lf 1958091))) (node (node (lf 1543675923) (lf 638983) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 963865983540707374) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 999900281875922958) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121131093) (lf 999913478297354288) (lf 8121131093) (lf 8121131093))) (node (node (lf 120409073868947) (lf 8926117942) (lf 120409073868947) (lf 120409073868947)) (node (lf 16980091067) (lf 119854821228598) (lf 16980091067) (lf 16980091067)) (node (lf 1008925627905540248) (lf 7674539171474529533974) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 17114587327)) (node (node (lf 1384489) (lf 117659421818926) (lf 1384489) (lf 1384489)) (node (lf 47834058006599) (lf 846753702403866636) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101272273) (lf 8560009910810986151962) (lf 15101272273) (lf 15101272273)) (lf 3227961)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 13690830902) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 1130506872374657072) (lf 7047028805) (lf 7047028805)) (node (lf 134156257886372) (lf 7674737332057157451802) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 13624369291) (lf 3391859) (lf 13624369291) (lf 13624369291)) (node (lf 131404458745999) (lf 139654889193596) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465169) (lf 6124994650483552600078) (lf 5436465169) (lf 5436465169)) (node (lf 909415) (lf 999902482375606308) (lf 909415) (lf 909415))) (node (node (lf 117110136316053) (lf 17046683653) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 963865985822670894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881991) (lf 6789077440436839301140) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 990896384243122236) (lf 7986798647) (lf 7986798647))) (node (node (lf 1288063580436086798) (lf 1144026464464650316) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 17114325179) (lf 1008918473160114252) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956382669815962) (lf 990883187553255446) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244301))) (node (node (node (lf 1220741) (lf 3490127) (lf 1220741) (lf 1220741)) (node (lf 24741897609229) (lf 126456320278586) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996995) (lf 120959030550590) (lf 5167996995) (lf 5167996995)) (node (lf 1108013067185733798) (lf 7010555469509138186272) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 5301985295) (lf 3441021) (lf 5301985295) (lf 5301985295)) (node (lf 797232803100295312) (lf 7896125292435443646508) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5839151171) (lf 7969687072256372719630) (lf 5839151171) (lf 5839151171)) (node (lf 7047094321) (lf 7674701309857208188966) (lf 7047094321) (lf 7047094321))) (node (node (lf 1677910037) (lf 94566053412871) (lf 1677910037) (lf 1677910037)) (node (lf 101716906541208) (lf 1135006070466002996) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076798002144061472918) (lf 7674584206371291693076) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072827) (lf 8560262135479863541828) (lf 2072827) (lf 2072827))) (node (node (lf 1351717) (lf 119855693889626) (lf 1351717) (lf 1351717)) (node (lf 1515681) (lf 1035940072535146572) (lf 1515681) (lf 1515681)) (node (lf 140202833862871) (lf 990895282181341206) (lf 140202833862871) (lf 140202833862871)) (lf 3178785))) (node (node (node (lf 335897) (lf 3440987) (lf 335897) (lf 335897)) (node (lf 130304007577741) (lf 15033172046) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124497688531386380) (lf 6493974566855176880140) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1007727) (lf 7674701306558673305632) (lf 1007727) (lf 1007727))) (node (node (lf 9731956877) (lf 12080685108) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286613) (lf 963864886311043116) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610133) (lf 7010510423617259749390) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023669) (lf 7674692308155511570480) (lf 2023669) (lf 2023669))) (node (node (lf 14563877013) (lf 918833288956182580) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150619963546) (lf 116553870327862) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526963769369) (lf 7674701299961603538964) (lf 66526963769369) (lf 66526963769369)) (lf 9335178535360133824700)) (node (node (lf 1368103) (lf 119858310889516) (lf 1368103) (lf 1368103)) (node (lf 11953868503918762827780) (lf 981902374564741206) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 123710025179345) (lf 122060555862038) (lf 123710025179345) (lf 123710025179345)) (lf 3359023))) (node (node (node (lf 1646745) (lf 3211625) (lf 1646745) (lf 1646745)) (node (lf 34637904994319) (lf 138552827412566) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117504253868195217548) (lf 999902480764993548) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1663147) (lf 8560226086891635212320) (lf 1663147) (lf 1663147))) (node (node (lf 10134659219) (lf 14228185172) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 8264979110216524578862) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 7674701296663068655630) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852433461) (lf 122060556075056) (lf 7852433461) (lf 7852433461))) (node (node (lf 119859250946194) (lf 9060679734) (lf 119859250946194) (lf 119859250946194)) (node (lf 16980091061) (lf 918836583800078394) (lf 16980091061) (lf 16980091061)) (node (lf 1558312547387064394) (lf 8559982887014198624278) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 2072801)) (node (node (lf 7046766631) (lf 11677925422) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 792716004433461270) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8302034753247350751392) (lf 7674638252865355120666) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3391803)))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 14630469686) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 936849884207251512) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798886) (lf 999917874867535898) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887797105876965343236) (lf 3539315) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959783715651726) (lf 7527082324569524437036) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553310987325458780586000) (lf 7305586271203111387150) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735143) (lf 6789194543922755797030) (lf 8523735143) (lf 8523735143))) (node (node (lf 954862087049461892) (lf 783720902088310828) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772813353) (lf 8486511175887282241582) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 999883789603913748) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 999917877149237308) (lf 16577781975) (lf 16577781975))) (node (node (lf 1297089471455625232) (lf 963886877550231636) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819341473) (lf 8043735291414593568844) (lf 12819341473) (lf 12819341473)) (node (lf 121510733455565) (lf 7010555464011580047382) (lf 121510733455565) (lf 121510733455565)) (lf 3195157))) (node (node (node (lf 122887) (lf 3359063) (lf 122887) (lf 122887)) (node (lf 33538393350157) (lf 13690847308) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 122059750137936) (lf 13758980291) (lf 13758980291)) (node (lf 7047274569) (lf 990888685782564896) (lf 7047274569) (lf 7047274569))) (node (node (lf 95667109314694) (lf 3359103) (lf 95667109314694) (lf 95667109314694)) (node (lf 3959873587) (lf 918828890037256236) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 6493974567954688507918) (lf 14698586323) (lf 14698586323)) (node (lf 1657384043480219696) (lf 999913477626265638) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 2214797333) (lf 837765197128482862) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 9298113875234985246772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882133) (lf 990883187419037716) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072701) (lf 990910679236673616) (lf 2072701) (lf 2072701))) (node (node (lf 10773096719422698307588) (lf 138547391594616) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 97322144410151951708749891) (lf 1144030862041055310) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 139653010940122) (lf 990896381692985366) (lf 139653010940122) (lf 139653010940122)) (lf 3178789))) (node (node (node (lf 1187975) (lf 3318163) (lf 1187975) (lf 1187975)) (node (lf 130304812884109) (lf 17046683726) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082829) (lf 7674566187574735667212) (lf 114912724082829) (lf 114912724082829)) (node (lf 811051) (lf 8560145022098342395936) (lf 811051) (lf 811051))) (node (node (lf 10805715085) (lf 442375) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 9371927868729675431980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308434414017740820) (lf 6789194530728616263694) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023635) (lf 8560136023695180660784) (lf 2023635) (lf 2023635))) (node (node (lf 7969822190145161576596) (lf 981883683739484212) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064504365) (lf 963886874261880886) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709622509781) (lf 999917874464882708) (lf 123709622509781) (lf 123709622509781)) (lf 1720444884832141374)) (node (node (lf 88859811084653856798556166) (lf 138550008840236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758931139) (lf 1135024762164019286) (lf 13758931139) (lf 13758931139)) (node (lf 123710025113761) (lf 6936696432321592819738) (lf 123710025113761) (lf 123710025113761)) (lf 3211569))) (node (node (node (lf 1006739467) (lf 3359083) (lf 1006739467) (lf 1006739467)) (node (lf 91277957880799342247591950) (lf 14630715482) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898083468) (lf 8560172032700990390284) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893005) (lf 1044956070567280672) (lf 893005) (lf 893005))) (node (node (lf 10403111059) (lf 15033171973) (lf 10403111059) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 8043699246124900122670) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 8560145012202737745934) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007253) (lf 7674701319752812838968) (lf 2007253) (lf 2007253))) (node (node (lf 2214813719) (lf 954865384510095418) (lf 2214813719) (lf 2214813719)) (node (lf 1564735) (lf 1144016568389845050) (lf 1564735) (lf 1564735)) (node (lf 12765696388194831515674) (lf 7010483406417541988374) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260675)) (node (node (lf 7046832169) (lf 102266661453876) (lf 7046832169) (lf 7046832169)) (node (lf 127008023044291) (lf 138003608682518) (lf 127008023044291) (lf 127008023044291)) (node (lf 16443613417) (lf 7010609509406131847194) (lf 16443613417) (lf 16443613417)) (lf 3522875))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 15637749927) (lf 119858847760436) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 120957017284640) (lf 1646665) (lf 1646665)) (node (lf 15637979301) (lf 7231979445490303877146) (lf 15637979301) (lf 15637979301))) (node (node (lf 10403029131) (lf 3408241) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 138553498501216) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920481182758518798) (lf 6493920524759159963662) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2072813) (lf 999895885305741348) (lf 2072813) (lf 2072813))) (node (node (lf 7748434236364146507923) (lf 1089656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 1008901980485697582) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 8560226076996030562318) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 990906279579484216) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128783) (lf 1144016568860000314) (lf 4228128783) (lf 4228128783)) (node (lf 69823216705583) (lf 8486511182484352008250) (lf 69823216705583) (lf 69823216705583)) (node (lf 121510733373595) (lf 999887088273063958) (lf 121510733373595) (lf 121510733373595)) (lf 3178761))) (node (node (node (lf 1597603) (lf 3440973) (lf 1597603) (lf 1597603)) (node (lf 12550791339) (lf 17046683702) (lf 12550791339) (lf 12550791339)) (node (lf 14564270277) (lf 891816086956720188) (lf 14564270277) (lf 14564270277)) (node (lf 135805324288199) (lf 7674584212968361459744) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 774698310208405636) (lf 3449251) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719401) (lf 918828887084285996) (lf 3288719401) (lf 3288719401)) (node (lf 123159329702032) (lf 8559964868217642598414) (lf 123159329702032) (lf 123159329702032)) (node (lf 7449731119) (lf 7674674288259443916838) (lf 7449731119) (lf 7449731119))) (node (node (lf 118207768879251) (lf 94566926106668) (lf 118207768879251) (lf 118207768879251)) (node (lf 66524279119897) (lf 7822338320538517733428) (lf 66524279119897) (lf 66524279119897)) (node (lf 122609976533143) (lf 7674566191972782178324) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164280) (lf 990906279982137406) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2886000675) (lf 116557159006292) (lf 2886000675) (lf 2886000675)) (node (lf 1564833) (lf 963882478497087564) (lf 1564833) (lf 1564833)) (node (lf 1008927827197329612) (lf 7010591492808599076886) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3162391))) (node (node (node (lf 1237127) (lf 3211609) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 126457528238156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 7674485122781442850828) (lf 1679437) (lf 1679437)) (node (lf 15638257833) (lf 7969822190140798730272) (lf 15638257833) (lf 15638257833))) (node (node (lf 5435957263) (lf 3506559) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 1135001672419491884) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 7969714093854136991758) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 7674674293757002055728) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 981880385204600878) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648939) (lf 1008908577555300406) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426882073) (lf 990888684977258516) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020088513050675347516) (lf 122060556402776) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11611185315) (lf 98967589650476) (lf 11611185315) (lf 11611185315)) (node (lf 14161600707) (lf 8265105231896812109908) (lf 14161600707) (lf 14161600707)) (node (lf 193520556769360) (lf 7674737329858134196246) (lf 193520556769360) (lf 193520556769360)) (lf 3162407))) (node (node (node (lf 1253509) (lf 3490145) (lf 1253509) (lf 1253509)) (node (lf 8707709974640019669132) (lf 14228062292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960662733) (lf 7010510422517748121612) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941707) (lf 8560172043696106668064) (lf 1941707) (lf 1941707))) (node (node (lf 14027202705) (lf 13690830855) (lf 14027202705) (lf 14027202705)) (node (lf 103915996995749) (lf 837765192095285294) (lf 103915996995749) (lf 103915996995749)) (node (lf 121510330785941) (lf 999895883829346318) (lf 121510330785941) (lf 121510330785941)) (node (lf 1126035163149123762) (lf 7674728336952530599984) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 50031738707987) (lf 1144013270325116980) (lf 50031738707987) (lf 50031738707987)) (node (lf 1423205656064065580) (lf 1035945568885194806) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1008925627905638600) (lf 6936669408524805292054) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 17114783935)) (node (node (lf 1035920284480454790) (lf 112161863598126) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14295867589) (lf 9298194964217533874272) (lf 14295867589) (lf 14295867589)) (node (lf 15101305041) (lf 7969714100451206758426) (lf 15101305041) (lf 15101305041)) (lf 3408183)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 138550545711156) (lf 12416589993) (lf 12416589993)) (node (lf 7047028807) (lf 936839988602601510) (lf 7047028807) (lf 7047028807)) (node (lf 134156258181284) (lf 999903581216161818) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 11476787339) (lf 3506545) (lf 11476787339) (lf 11476787339)) (node (lf 105015105904783) (lf 139653412798566) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465229) (lf 999880490666328078) (lf 5436465229) (lf 5436465229)) (node (lf 16980484269) (lf 7010609514903689986084) (lf 16980484269) (lf 16980484269))) (node (node (lf 83418980840614172431630340) (lf 16912523388) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 30239992635415) (lf 8265096203806836424750) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110882003) (lf 1044956069359321102) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800663) (lf 999917876880801848) (lf 8523800663) (lf 8523800663))) (node (node (lf 4228046863) (lf 1008918475643289676) (lf 4228046863) (lf 4228046863)) (node (lf 8523341879) (lf 9372080998813587701818) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029675162) (lf 999889287296352278) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293449))) (node (node (node (lf 303109) (lf 3408207) (lf 303109) (lf 303109)) (node (lf 6862972516324592599178) (lf 117660227125306) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638143177) (lf 122058407960636) (lf 15638143177) (lf 15638143177)) (node (lf 1108016365787996358) (lf 6789149504627947126816) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 918828891648401540) (lf 3375485) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702673) (lf 981879282806997036) (lf 11879702673) (lf 11879702673)) (node (lf 6107603027) (lf 7010456380421731205134) (lf 6107603027) (lf 6107603027)) (node (lf 139654017630382) (lf 990895283255083046) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 117657945956486) (lf 1008900883457245228) (lf 117657945956486) (lf 117657945956486)) (node (lf 11511308765289616048152) (lf 954862082686828596) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8191327264458147414166) (lf 6493992585651732906004) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 122060556189758) (lf 1040507) (lf 1040507))) (node (node (lf 11476983971) (lf 117656670634070) (lf 11476983971) (lf 11476983971)) (node (lf 1548449) (lf 9298140910026889052236) (lf 1548449) (lf 1548449)) (node (lf 1135030266232471756) (lf 999900282412793878) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3408159))) (node (node (node (lf 335879) (lf 3342681) (lf 335879) (lf 335879)) (node (lf 97318390243469) (lf 14227767374) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531386436) (lf 7674521151578461880332) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893003) (lf 7010609512704666730528) (lf 893003) (lf 893003))) (node (node (lf 3288604689) (lf 11543830572) (lf 3288604689) (lf 3288604689)) (node (lf 31339638579221) (lf 954857687056285740) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 7010501416418004992014) (lf 1744981) (lf 1744981)) (node (lf 811059) (lf 7010609521500759752752) (lf 811059) (lf 811059))) (node (node (lf 14563877015) (lf 95666438078510) (lf 14563877015) (lf 14563877015)) (node (lf 105015911211163) (lf 981896874993221686) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865737) (lf 7010609506107596963860) (lf 66526426865737) (lf 66526426865737)) (lf 16980484285)) (node (node (lf 12148088997) (lf 11543363628) (lf 12148088997) (lf 12148088997)) (node (lf 97926090784102505085681668) (lf 9371954912317672259668) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212121) (lf 999913476552523798) (lf 123710025212121) (lf 123710025212121)) (lf 3391789))) (node (node (node (lf 1384593) (lf 3424615) (lf 1384593) (lf 1384593)) (node (lf 26941189349391) (lf 123159664394326) (lf 26941189349391) (lf 26941189349391)) (node (lf 121509793800333) (lf 8560081960708442816524) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958059) (lf 7969930276531855818784) (lf 1958059) (lf 1958059))) (node (node (lf 1812111379) (lf 1105998) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025317) (lf 981880382318624814) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 7010609502809062080526) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121131061) (lf 8560226095687728234544) (lf 8121131061) (lf 8121131061))) (node (node (lf 120409073868939) (lf 116557158711350) (lf 120409073868939) (lf 120409073868939)) (node (lf 103916399665325) (lf 1135026961187029046) (lf 103916399665325) (lf 103916399665325)) (node (lf 1008925627771322520) (lf 7969687076654419230742) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 9408965512754617893054)) (node (node (lf 2751782949) (lf 119858445107246) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 846754801915494414) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709622460577) (lf 999889287564787738) (lf 123709622460577) (lf 123709622460577)) (lf 3277113)))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 639030) (lf 3154485291) (lf 3154485291)) (node (lf 5973352521) (lf 855780692867924016) (lf 5973352521) (lf 5973352521)) (node (lf 1892455) (lf 7969930273233320935450) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 3424627) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 6641611587432091074604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510223437) (lf 6493929531958414721038) (lf 6510223437) (lf 6510223437)) (node (lf 1040495) (lf 999903581887250468) (lf 1040495) (lf 1040495))) (node (node (lf 810731505810817156) (lf 17046741118) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104703966975552176150) (lf 9298122879135705120814) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804653084887) (lf 7674521155976508391444) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986667575) (lf 999903583497863228) (lf 7986667575) (lf 7986667575))) (node (node (lf 1288063580033433614) (lf 123154228576334) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 17114325167) (lf 1035940071326990412) (lf 17114325167) (lf 17114325167)) (node (lf 123709890978005) (lf 999890386807996438) (lf 123709890978005) (lf 123709890978005)) (lf 3260685))) (node (node (node (lf 1351813) (lf 3244369) (lf 1351813) (lf 1351813)) (node (lf 33538124898317) (lf 12483231802) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107537483) (lf 138003609010238) (lf 6107537483) (lf 6107537483)) (node (lf 1108016365720617126) (lf 7231916398394055458848) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 783705509597364358) (lf 3473789) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466419) (lf 8043699245025388494892) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 990876589946519566) (lf 6107586627) (lf 6107586627)) (node (lf 1657385143260479568) (lf 7969849215037097885734) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 2214797335) (lf 1144008871808172039) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 8043735278220454035508) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 990882087907393556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 122060556238916) (lf 2089211) (lf 2089211))) (node (node (lf 29140078338083) (lf 123154228772960) (lf 29140078338083) (lf 29140078338083)) (node (lf 1450145) (lf 1008922871206674510) (lf 1450145) (lf 1450145)) (node (lf 140202699612375) (lf 999902481436082198) (lf 140202699612375) (lf 140202699612375)) (lf 3211553))) (node (node (node (lf 598041) (lf 3473755) (lf 598041) (lf 598041)) (node (lf 103915460010125) (lf 15435874382) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124496039062568972) (lf 6789122472035066576908) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909387) (lf 7969849211738563002400) (lf 909387) (lf 909387))) (node (node (lf 10805715087) (lf 12080701492) (lf 10805715087) (lf 10805715087)) (node (lf 31339638464533) (lf 9298122878036193493036) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623812) (lf 7674593210272011567118) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007251) (lf 7969840213335401267248) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 98964972617780) (lf 12416458905) (lf 12416458905)) (node (lf 9224218816401005428890) (lf 119852807864374) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103971162662587912732344344) (lf 999903580813508628) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2089087)) (node (node (lf 30239724216359) (lf 123156845821996) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713432342723) (lf 8486511197877514797142) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101321433) (lf 1044957169407819798) (lf 15101321433) (lf 15101321433)) (lf 3440943))) (node (node (node (lf 1646761) (lf 3260777) (lf 1646761) (lf 1646761)) (node (lf 34637770743847) (lf 139652339056726) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707800064226900869260) (lf 999903580276637708) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1126030764565676202) (lf 990910676015448096) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 10403094675) (lf 14362386518) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 9371783754641110941742) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 7969849201842958352398) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2072821) (lf 7010609525898806263864) (lf 2072821) (lf 2072821))) (node (node (lf 119859250946186) (lf 138547391594550) (lf 119859250946186) (lf 119859250946186)) (node (lf 16980091053) (lf 8265060181606887161914) (lf 16980091053) (lf 16980091053)) (node (lf 1558312547387064346) (lf 6493974572352735019030) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 17047716064)) (node (node (lf 3288670245) (lf 138550143057966) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821735768226848774) (lf 846759199962005526) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 843875) (lf 990888685379911706) (lf 843875) (lf 843875)) (lf 3440955)))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 15033172022) (lf 11611234467) (lf 11611234467)) (node (lf 14027399367) (lf 972878681226281016) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563297027211302) (lf 122060555894810) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715618958) (lf 810742496161595436) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123159329734856) (lf 7674521152677973508110) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449927759) (lf 6936768496512700645414) (lf 7449927759) (lf 7449927759))) (node (node (lf 954862087250813060) (lf 94566925910060) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 66524279136309) (lf 9298167915131978907694) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804250415255) (lf 6493974571253223391252) (lf 135804250415255) (lf 135804250415255)) (node (lf 139654554501334) (lf 122060556173372) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 15100813465) (lf 981901276059746388) (lf 15100813465) (lf 15100813465)) (node (lf 1564861) (lf 8265096220299510841420) (lf 1564861) (lf 1564861)) (node (lf 139103053766869) (lf 7674638250666331865110) (lf 139103053766869) (lf 139103053766869)) (lf 3227925))) (node (node (node (lf 188423) (lf 3408215) (lf 188423) (lf 188423)) (node (lf 33538124849165) (lf 116561923440716) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698520779) (lf 120960775381080) (lf 14698520779) (lf 14698520779)) (node (lf 8121032777) (lf 999895885037305888) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 3959840787) (lf 9298077842039919706156) (lf 3959840787) (lf 3959840787)) (node (lf 14295916739) (lf 6789122473134578204686) (lf 14295916739) (lf 14295916739)) (node (lf 974965) (lf 999917875672842278) (lf 974965) (lf 974965))) (node (node (lf 3825410069) (lf 918829990421299246) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 8265105214304626065460) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348809) (lf 6789194534027151147028) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711436586065756268) (lf 999917878491414608) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10773132748219717271556) (lf 138546787581959) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13356277955) (lf 1008926169741606990) (lf 13356277955) (lf 13356277955)) (node (lf 139653010940118) (lf 999903580947726358) (lf 139653010940118) (lf 139653010940118)) (lf 3195173))) (node (node (node (lf 1253511) (lf 3375457) (lf 1253511) (lf 1253511)) (node (lf 6936768500368374268044) (lf 117661971955796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849541) (lf 990879888347234316) (lf 121509793849541) (lf 121509793849541)) (node (lf 614443) (lf 7674728328156437577760) (lf 614443) (lf 614443))) (node (node (lf 11879456909) (lf 1105974) (lf 11879456909) (lf 11879456909)) (node (lf 93091568007182266614972436) (lf 8486511174787770613804) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308436063486509076) (lf 6936768483318561112078) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023603) (lf 7674701315354766327856) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 1008905281503756340) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 981901273039798326) (lf 68723570860085) (lf 68723570860085)) (node (lf 119311441764553) (lf 122060555845652) (lf 119311441764553) (lf 119311441764553)) (lf 1720444884832075838)) (node (node (lf 88859811120682653817520134) (lf 139649520484396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295802051) (lf 8486511200076538052698) (lf 14295802051) (lf 14295802051)) (node (lf 15101321377) (lf 7010483408616565243930) (lf 15101321377) (lf 15101321377)) (lf 3260721))) (node (node (node (lf 1812045835) (lf 3391851) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 138553095848026) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 999913475881435148) (lf 44535523106831) (lf 44535523106831)) (node (lf 892973) (lf 1044957170078908448) (lf 892973) (lf 892973))) (node (node (lf 12013723795) (lf 15033475168) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 8265060175009817395246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 7674728318260832927758) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007221) (lf 990896383974686776) (lf 2007221) (lf 2007221))) (node (node (lf 2214813711) (lf 1008908577555300357) (lf 2214813711) (lf 2214813711)) (node (lf 34638576148527) (lf 8265105217603160948794) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610379350227) (lf 7305631311597431685142) (lf 122610379350227) (lf 122610379350227)) (lf 3293443)) (node (node (lf 7046897705) (lf 112162266251316) (lf 7046897705) (lf 7046897705)) (node (lf 963880284776317062) (lf 846761398985261082) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906709701) (lf 7674692296060883664922) (lf 15906709701) (lf 15906709701)) (lf 3244349))))) (node (node (node (node (node (lf 286727) (lf 3424579) (lf 286727) (lf 286727)) (node (lf 11879653541) (lf 123157382692916) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 138003608764448) (lf 4899528773) (lf 4899528773)) (node (lf 15906414757) (lf 7674701303260138422298) (lf 15906414757) (lf 15906414757))) (node (node (lf 11476770955) (lf 3441009) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155279) (lf 139653010145376) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920480632667160590) (lf 7010429358823966933006) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1941709) (lf 7010591500505180471332) (lf 1941709) (lf 1941709))) (node (node (lf 1220629) (lf 983047) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 1135002771931119662) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713788998) (lf 990910674807488526) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147479) (lf 999913478834225208) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127759) (lf 112159112151116) (lf 1812127759) (lf 1812127759)) (node (lf 8523341883) (lf 9298167921729048674362) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066907) (lf 8560009908611962896406) (lf 122610245066907) (lf 122610245066907)) (lf 3211529))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 112162668904506) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 936852083230507068) (lf 15638012101) (lf 15638012101)) (node (lf 135805324288167) (lf 990882088712699936) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 918813498284261508) (lf 3473785) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215841098488869093392) (lf 94563234922540) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008921229187940496) (lf 5903651735997144842254) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114718439) (lf 990893084231794726) (lf 17114718439) (lf 17114718439))) (node (node (lf 83573018345606) (lf 954857687928700972) (lf 83573018345606) (lf 83573018345606)) (node (lf 11511025036863824265240) (lf 7896125296833490157620) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804653068439) (lf 990879888884105236) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543863466033208) (lf 999913479236878398) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11208532131) (lf 116557293224020) (lf 11208532131) (lf 11208532131)) (node (lf 12685090977) (lf 9298122895628379537484) (lf 12685090977) (lf 12685090977)) (node (lf 1135030266232520916) (lf 7674674279463350894614) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3211543))) (node (node (node (lf 1368199) (lf 3227993) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 13691191372) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 6493920523659648335884) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108541313192) (lf 990893083829141536) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 2214731789) (lf 3539327) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 7896161321232462676012) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 990879888481452046) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 990893084902883376) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 1008901982968873006) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648923) (lf 1144016568389681206) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287332425) (lf 7010591491709087449108) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980549853) (lf 1044957173837004888) (lf 16980549853) (lf 16980549853))) (node (node (lf 12148056227) (lf 11543167020) (lf 12148056227) (lf 12148056227)) (node (lf 945866985711370435) (lf 8486466160781729382484) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 193520556769312) (lf 990900779739562006) (lf 193520556769312) (lf 193520556769312)) (lf 3211559))) (node (node (node (lf 1384581) (lf 3514795) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488437388) (lf 138552693194836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301325) (lf 6936768482219049484300) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941675) (lf 7674737335355692335136) (lf 1941675) (lf 1941675))) (node (node (lf 7674638256168252850316) (lf 13691314252) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915996995733) (lf 918829986595913774) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510599237829) (lf 7010591488410552565774) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007157) (lf 7969930285327948841008) (lf 2007157) (lf 2007157))) (node (node (lf 50031738707979) (lf 102263507337270) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107381) (lf 117655797940278) (lf 12685107381) (lf 12685107381)) (node (lf 1008925627905638552) (lf 7010456384819777716246) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 17114718431)) (node (node (lf 1035923583082487942) (lf 11677581358) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7822338331541218279556) (lf 1144052852273938552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709890896033) (lf 990879889286758426) (lf 123709890896033) (lf 123709890896033)) (lf 3424567)))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 1138821) (lf 1138821)) (node (lf 15637815465) (lf 139650057355316) (lf 15637815465) (lf 15637815465)) (node (lf 5436416069) (lf 846773493613166640) (lf 5436416069) (lf 5436416069)) (node (lf 129757942939812) (lf 8560145018799807512602) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 13624270987) (lf 3539313) (lf 13624270987) (lf 13624270987)) (node (lf 105015105872015) (lf 16912449656) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465225) (lf 5682272792713718054926) (lf 5436465225) (lf 5436465225)) (node (lf 15906480301) (lf 7674692301558441803812) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182981059645284720644) (lf 16912449543) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638307581975) (lf 954858786567913518) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 1044957168870948878) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800631) (lf 1044957171689521208) (lf 8523800631) (lf 8523800631))) (node (node (lf 1288063580436119574) (lf 112158239719429) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 8523341871) (lf 954875276826361932) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029609626) (lf 6494001593950499291158) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326217))) (node (node (node (lf 565253) (lf 3440975) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 119859250413626) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1044938474623098940) (lf 1663051) (lf 1663051)) (node (lf 1108016365787996326) (lf 6789194540624220913696) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 918828887218683948) (lf 11879686313) (lf 11879686313)) (node (lf 5704933443) (lf 7305604285601620901902) (lf 5704933443) (lf 5704933443)) (node (lf 7315726417) (lf 999902482509824038) (lf 7315726417) (lf 7315726417))) (node (node (lf 117657878806662) (lf 1008900880973791239) (lf 117657878806662) (lf 117657878806662)) (node (lf 12416622761) (lf 963869282075787316) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 7010501419716539875348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007707) (lf 7969930296323065118788) (lf 1007707) (lf 1007707))) (node (node (lf 12013854883) (lf 117656804851798) (lf 12013854883) (lf 12013854883)) (node (lf 12416589985) (lf 8486511192379956658252) (lf 12416589985) (lf 12416589985)) (node (lf 123710025195735) (lf 7010609507207108591638) (lf 123710025195735) (lf 123710025195735)) (lf 3490079))) (node (node (node (lf 335889) (lf 3359067) (lf 335889) (lf 335889)) (node (lf 130304007577765) (lf 14362001486) (lf 130304007577765) (lf 130304007577765)) (node (lf 12248998395249496195084) (lf 999881590043754508) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 892971) (lf 990895282852429856) (lf 892971) (lf 892971))) (node (node (lf 5436088337) (lf 11678031918) (lf 5436088337) (lf 5436088337)) (node (lf 29140480991253) (lf 8265105209906579554348) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369429) (lf 999889286759481358) (lf 48933972369429) (lf 48933972369429)) (node (lf 679987) (lf 7231970450385677025328) (lf 679987) (lf 679987))) (node (node (lf 10805780629) (lf 1135002772535476270) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029098) (lf 1035940071326974006) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426865689) (lf 7674692292762348781588) (lf 66526426865689) (lf 66526426865689)) (lf 16980353213)) (node (node (lf 12148121765) (lf 116559775957036) (lf 12148121765) (lf 12148121765)) (node (lf 11953832472922519257092) (lf 1035944470581657684) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101321437) (lf 990910675344359446) (lf 15101321437) (lf 15101321437)) (lf 3457325))) (node (node (node (lf 1646737) (lf 3457383) (lf 1646737) (lf 1646737)) (node (lf 34637904994343) (lf 126458199326806) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629901) (lf 7010591487311040937996) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056395) (lf 990906277968871456) (lf 2056395) (lf 2056395))) (node (node (lf 5570207763) (lf 14228168788) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025301) (lf 95665565122606) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 990895281644470286) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566549) (lf 990910677089189936) (lf 8389566549) (lf 8389566549))) (node (node (lf 102264984453258) (lf 116557292929078) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100906021045) (lf 138546787582006) (lf 139100906021045) (lf 139100906021045)) (node (lf 1794139) (lf 990876590483390486) (lf 1794139) (lf 1794139)) (lf 2089213)) (node (node (lf 3288670247) (lf 123156980039726) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 936826794463068174) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101272225) (lf 6936768489915630878746) (lf 15101272225) (lf 15101272225)) (lf 3309881)))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 3959791659) (lf 14227767350) (lf 3959791659) (lf 3959791659)) (node (lf 7047094345) (lf 936845486160740400) (lf 7047094345) (lf 7047094345)) (node (lf 57731273252903) (lf 990906277566218266) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155085) (lf 3473779) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 7822203208151649861676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436448785) (lf 6789077437138304417806) (lf 5436448785) (lf 5436448785)) (node (lf 909391) (lf 990906278237306916) (lf 909391) (lf 909391))) (node (node (lf 954846693886673028) (lf 17046683655) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730988573316399126) (lf 8265123225404600696878) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881943) (lf 999881590580625428) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783975) (lf 990906279847919676) (lf 17114783975) (lf 17114783975))) (node (node (lf 1318945) (lf 8926462030) (lf 1318945) (lf 1318945)) (node (lf 140200551866543) (lf 112158239735884) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709890977997) (lf 6789194535126662774806) (lf 123709890977997) (lf 123709890977997)) (lf 3326221))) (node (node (node (lf 1613957) (lf 3375445) (lf 1613957) (lf 1613957)) (node (lf 33538393350181) (lf 138550948364346) (lf 33538393350181) (lf 33538393350181)) (node (lf 5167996939) (lf 972891875365814352) (lf 5167996939) (lf 5167996939)) (node (lf 1908841) (lf 7674638256163890004000) (lf 1908841) (lf 1908841))) (node (node (lf 79174434898054) (lf 3506557) (lf 79174434898054) (lf 79174434898054)) (node (lf 3691421747) (lf 8265060173910305767468) (lf 3691421747) (lf 3691421747)) (node (lf 6107586579) (lf 999883789201260558) (lf 6107586579) (lf 6107586579)) (node (lf 1657385143260479536) (lf 990896382766727206) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 3825410071) (lf 810743599364210734) (lf 3825410071) (lf 3825410071)) (node (lf 33539064422427) (lf 8265096207105371308084) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777753) (lf 6494001592850987663380) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 999913479773749318) (lf 2056411) (lf 2056411))) (node (node (lf 29140078370853) (lf 1135030260326170720) (lf 29140078370853) (lf 29140078370853)) (node (lf 855787295642878112) (lf 1035944469373550670) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123160269373654) (lf 7674701301061115166742) (lf 123160269373654) (lf 123160269373654)) (lf 3244321))) (node (node (node (lf 598057) (lf 3490139) (lf 598057) (lf 598057)) (node (lf 130304812884133) (lf 983118) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124497688531337228) (lf 7231844329804901122060) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909355) (lf 990896382364074016) (lf 909355) (lf 909355))) (node (node (lf 11879456911) (lf 442373) (lf 11879456911) (lf 11879456911)) (node (lf 33538661720085) (lf 8265123224305089069100) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308436063486623764) (lf 990883187016384526) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007219) (lf 990895283926171696) (lf 2007219) (lf 2007219))) (node (node (lf 14563942553) (lf 954862085975212084) (lf 14563942553) (lf 14563942553)) (node (lf 9224227823600260169882) (lf 8053702710) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103972048106303450790821912) (lf 990906277163565076) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1720444884832141422)) (node (node (lf 56628540137507) (lf 126455380754476) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490495683) (lf 9298167937122211463254) (lf 13490495683) (lf 13490495683)) (node (lf 123710025179297) (lf 6493974574551758274586) (lf 123710025179297) (lf 123710025179297)) (lf 3457327))) (node (node (node (lf 7379454317793767374980) (lf 3309929) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 123159932829786) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 7674728317161321299980) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 999917875270189088) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 14362402902) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 918829986730311726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117540287063797563540) (lf 990896381156114446) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549845) (lf 7674692312553558081592) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983751221386) (lf 139646903238710) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100905971885) (lf 1008908577555464250) (lf 139100905971885) (lf 139100905971885)) (node (lf 1558312547386998810) (lf 6789122477532624715798) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3162371)) (node (node (lf 3825541157) (lf 139649654702126) (lf 3825541157) (lf 3825541157)) (node (lf 118210990497987) (lf 936831192509579286) (lf 118210990497987) (lf 118210990497987)) (node (lf 811075) (lf 999895884634652698) (lf 811075) (lf 811075)) (lf 3473723)))) (node (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 12550774955) (lf 15435874358) (lf 12550774955) (lf 12550774955)) (node (lf 14564270279) (lf 120958627897400) (lf 14564270279) (lf 14564270279)) (node (lf 135805726957799) (lf 1044956070164627482) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 9887797121270329483268) (lf 3375481) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781505959233624260750) (lf 7822230229749414133804) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1008921229187940496) (lf 7969669057857863204878) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7449927727) (lf 990888686185218086) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237015) (lf 837764097616855084) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 1144009971320422446) (lf 66524279136297) (lf 66524279136297)) (node (lf 122609976631495) (lf 6789122476433113088020) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528306077785) (lf 7674728344649111994430) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15100813457) (lf 1008922873689800788) (lf 15100813457) (lf 15100813457)) (node (lf 12819308705) (lf 8486457149184428113996) (lf 12819308705) (lf 12819308705)) (node (lf 139103053766861) (lf 7969786155846221561878) (lf 139103053766861) (lf 139103053766861)) (lf 3277077))) (node (node (node (lf 319495) (lf 3424599) (lf 319495) (lf 319495)) (node (lf 59926403915789) (lf 117661435084876) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 122060287008856) (lf 13758980235) (lf 13758980235)) (node (lf 8121032745) (lf 8560081971703559094304) (lf 8121032745) (lf 8121032745))) (node (node (lf 1140973581) (lf 3408255) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 9371864818334892130348) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 7010483402019495477262) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 122060555993126) (lf 958563) (lf 958563))) (node (node (lf 5972893717) (lf 95666437734446) (lf 5972893717) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 9298122882434240004148) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769431) (lf 6936768486617095995412) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020088513050675347516) (lf 8560262142076933308496) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 95119098552483) (lf 139646903238776) (lf 95119098552483) (lf 95119098552483)) (node (lf 13624713411) (lf 1135026961187029070) (lf 13624713411) (lf 13624713411)) (node (lf 139652943790294) (lf 8560145016600784257046) (lf 139652943790294) (lf 139652943790294)) (lf 3227941))) (node (node (node (lf 1384583) (lf 3408225) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486564) (lf 119860995244116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793849485) (lf 999887087601975308) (lf 121509793849485) (lf 121509793849485)) (node (lf 109412288176133264657432618) (lf 7969876233336327274528) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14026940557) (lf 12482723845) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025196665124454420) (lf 810743594062610478) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510599237843) (lf 7010555459613533536270) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056403) (lf 7969849220534656024624) (lf 2056403) (lf 2056403))) (node (node (lf 6107127827) (lf 1008905281637974068) (lf 6107127827) (lf 6107127827)) (node (lf 68723570860077) (lf 1008922871206674486) (lf 68723570860077) (lf 68723570860077)) (node (lf 119311441764505) (lf 5903651740395191353366) (lf 119311441764505) (lf 119311441764505)) (lf 14093884496544902529086)) (node (node (lf 127005338427555) (lf 98967723868206) (lf 127005338427555) (lf 127005338427555)) (node (lf 117111747322053) (lf 9298167939321234718810) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709890961617) (lf 7231844337501482516506) (lf 123709890961617) (lf 123709890961617)) (lf 3309873))) (node (node (node (lf 5033271307) (lf 3457387) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122137102) (lf 139652607492186) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920481182758551622) (lf 8560226075896518934540) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389501005) (lf 6789194542823244169252) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161207443) (lf 15033491552) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930803) (lf 918829989548884014) (lf 34638441930803) (lf 34638441930803)) (node (lf 9003002018649834291348) (lf 7969930266636251168782) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443416757) (lf 999903583229427768) (lf 16443416757) (lf 16443416757))) (node (node (lf 4228128795) (lf 1008908577555300359) (lf 4228128795) (lf 4228128795)) (node (lf 4228341815) (lf 8265123232001670463546) (lf 4228341815) (lf 4228341815)) (node (lf 122610379350219) (lf 7674566193072293806102) (lf 122610379350219) (lf 122610379350219)) (lf 3416479)) (node (node (lf 11342766245) (lf 12080234548) (lf 11342766245) (lf 11342766245)) (node (lf 1035937878814244998) (lf 138003608715290) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906709669) (lf 7969840201240773361690) (lf 15906709669) (lf 15906709669)) (lf 3277117))))) (node (node (node (node (node (lf 548871) (lf 3178821) (lf 548871) (lf 548871)) (node (lf 12416524453) (lf 126455917625396) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 846766896543399972) (lf 5436416071) (lf 5436416071)) (node (lf 16443285669) (lf 7969849208440028119066) (lf 16443285669) (lf 16443285669))) (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (node (lf 131404458762415) (lf 15436021862) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712209) (lf 7674512145478718750734) (lf 1712209) (lf 1712209)) (node (lf 1941677) (lf 7674674287159932289060) (lf 1941677) (lf 1941677))) (node (node (lf 10182836929063844724740) (lf 1106040) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 7896161322331974303790) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713788950) (lf 999917874062229518) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147447) (lf 8560226100085774745656) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228079639) (lf 954875280114745420) (lf 4228079639) (lf 4228079639)) (node (lf 4228309039) (lf 9371954898024021098554) (lf 4228309039) (lf 4228309039)) (node (lf 122610245001371) (lf 7010501420816051503126) (lf 122610245001371) (lf 122610245001371)) (lf 3227913))) (node (node (node (lf 106501) (lf 3490125) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 12482887738) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 972880880249536572) (lf 14564335817) (lf 14564335817)) (node (lf 128108608413863) (lf 999889287967440928) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 954857684640120876) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 6493947546356924235790) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 8560118003799113007142) (lf 16040911023) (lf 16040911023))) (node (node (lf 963853893275631750) (lf 963864887183458348) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511308765289750364184) (lf 8265060178308352278580) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 135804116066455) (lf 999887088138846228) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496542763149099064) (lf 990910678028714046) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11476967587) (lf 1144030862511161428) (lf 11476967587) (lf 11476967587)) (node (lf 1548473) (lf 8486484170782192386124) (lf 1548473) (lf 1548473)) (node (lf 1135030266232520908) (lf 7969822184643240591382) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3277079))) (node (node (node (lf 1630343) (lf 3277145) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 138552156323916) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 6493929530858903093260) (lf 42336231399437) (lf 42336231399437)) (node (lf 909421) (lf 999900283083882528) (lf 909421) (lf 909421))) (node (node (lf 3288473613) (lf 1105925) (lf 3288473613) (lf 3288473613)) (node (lf 837768498751226002) (lf 8043735273822407524396) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14698569875) (lf 999887087736193038) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 999900284157624368) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 1008901983103090734) (lf 10805780631) (lf 10805780631)) (node (lf 103916399583387) (lf 954875276826345526) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769429) (lf 7674674278363839266836) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549821) (lf 127558248792168) (lf 16980549821) (lf 16980549821))) (node (node (lf 99517413531813) (lf 102266124582956) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 8486484175180238897236) (lf 1613893) (lf 1613893)) (node (lf 193520556703776) (lf 999907978994302998) (lf 193520556703776) (lf 193520556703776)) (lf 3309863))) (node (node (node (lf 1646725) (lf 3359079) (lf 1646725) (lf 1646725)) (node (lf 1433647) (lf 139652204838996) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 7674638245168773726220) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056431) (lf 990900780410650656) (lf 2056431) (lf 2056431))) (node (node (lf 1204243) (lf 638981) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 954858784151748654) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007239381) (lf 990893082621181966) (lf 134705007239381) (lf 134705007239381)) (node (lf 8389599349) (lf 990906279042613296) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404369013426299748362) (lf 112159112134710) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12685107373) (lf 1135024762163740726) (lf 12685107373) (lf 12685107373)) (node (lf 977398781112287384) (lf 7305604289999667413014) (lf 977398781112287384) (lf 977398781112287384)) (lf 17114718399)) (node (node (lf 1035923583015338118) (lf 116559910174766) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 138001326563388) (lf 1630279) (lf 1630279)) (node (lf 15101304993) (lf 999887088541499418) (lf 15101304993) (lf 15101304993)) (lf 3473719)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 15637881001) (lf 12482723894) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 846773495223779376) (lf 5973286981) (lf 5973286981)) (node (lf 134155989450916) (lf 7674728324857902694426) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 11476885643) (lf 3359091) (lf 11476885643) (lf 11476885643)) (node (lf 131403384938639) (lf 17046683768) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223439) (lf 5903633721598635327502) (lf 6510223439) (lf 6510223439)) (node (lf 1957999) (lf 990895283120865316) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 16912539772) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 8265105211006091182126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 5903633724897170210836) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 7969849227131725791292) (lf 7986798679) (lf 7986798679))) (node (node (lf 1288063580436119566) (lf 112159112495180) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 12819325103) (lf 981896874993238092) (lf 12819325103) (lf 12819325103)) (node (lf 9224362949183415074970) (lf 7674593214670058078230) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195149))) (node (node (node (lf 1155205) (lf 3457359) (lf 1155205) (lf 1155205)) (node (lf 26941055131661) (lf 123157785346106) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302231115) (lf 972881979761164350) (lf 5302231115) (lf 5302231115)) (node (lf 1071984270166769830) (lf 6936768493214165762080) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 5301739535) (lf 3416479) (lf 5301739535) (lf 5301739535)) (node (lf 11879686289) (lf 7822338316140471222316) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 7674539167076483022862) (lf 6107619411) (lf 6107619411)) (node (lf 7315529777) (lf 8560136018197622521894) (lf 7315529777) (lf 7315529777))) (node (node (lf 1253401) (lf 1035922479140667399) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 1008905279020580916) (lf 12416622745) (lf 12416622745)) (node (lf 9076770979996205891734) (lf 7231862348601457147924) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007675) (lf 8560226106682844512324) (lf 1007675) (lf 1007675))) (node (node (lf 12013887651) (lf 1008926172358901850) (lf 12013887651) (lf 12013887651)) (node (lf 1515697) (lf 9298167931624653324364) (lf 1515697) (lf 1515697)) (node (lf 140202833862875) (lf 7674692293861860409366) (lf 140202833862875) (lf 140202833862875)) (lf 3522847))) (node (node (node (lf 598033) (lf 3391835) (lf 598033) (lf 598033)) (node (lf 130304812916909) (lf 14630469710) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827885064449117683724) (lf 999883789067042828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909411) (lf 999902482107170848) (lf 909411) (lf 909411))) (node (node (lf 5436219409) (lf 11678048302) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286629) (lf 8486466138791496826924) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 6936723447322287325198) (lf 48933972254741) (lf 48933972254741)) (node (lf 111830139851395718072385586) (lf 7305757426680649449520) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393365) (lf 1144009971790233646) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029082) (lf 112158239719478) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526963769417) (lf 990895282047123476) (lf 66526963769417) (lf 66526963769417)) (lf 139104127525053)) (node (node (lf 6641602578041397330052) (lf 117659287601196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953868501719538221060) (lf 8265123247394833252438) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 123710025212065) (lf 999917874599100438) (lf 123710025212065) (lf 123710025212065)) (lf 3522861))) (node (node (node (lf 1384601) (lf 3178857) (lf 1384601) (lf 1384601)) (node (lf 26941189316623) (lf 14362280022) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 7231952416195958210572) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056363) (lf 999913477223612448) (lf 2056363) (lf 2056363))) (node (node (lf 1812127763) (lf 14227767303) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 1144009971319881774) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771093) (lf 999902480899211278) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566517) (lf 999917876343930928) (lf 8389566517) (lf 8389566517))) (node (node (lf 119857170497674) (lf 8926462006) (lf 119857170497674) (lf 119857170497674)) (node (lf 12685058221) (lf 139646433427510) (lf 12685058221) (lf 12685058221)) (node (lf 50033349713947) (lf 999883789738131478) (lf 50033349713947) (lf 50033349713947)) (lf 2089185)) (node (node (lf 3825541159) (lf 126455514972206) (lf 3825541159) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 846758100450377748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101206689) (lf 7010555466210603302938) (lf 15101206689) (lf 15101206689)) (lf 3359035)))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 3959808043) (lf 14362001462) (lf 3959808043) (lf 3959808043)) (node (lf 7047159881) (lf 846777891659677752) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798918) (lf 999913476820959258) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887652990688889487364) (lf 3506547) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781442908838841073806) (lf 7895990184446622285868) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510223377) (lf 7010438366023221690382) (lf 6510223377) (lf 6510223377)) (node (lf 909359) (lf 999913477492047908) (lf 909359) (lf 909359))) (node (node (lf 7822230218758660702340) (lf 17046757502) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515577) (lf 981880384332185646) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 7674539170375017906196) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783959) (lf 999913479102660668) (lf 17114783959) (lf 17114783959))) (node (node (lf 6509830161) (lf 138547391594574) (lf 6509830161) (lf 6509830161)) (node (lf 139650796044462) (lf 7896161338824648720460) (lf 139650796044462) (lf 139650796044462)) (node (lf 139103322218715) (lf 6936768487716607623190) (lf 139103322218715) (lf 139103322218715)) (lf 3178773))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 139650460008506) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107553867) (lf 120960238510160) (lf 6107553867) (lf 6107553867)) (node (lf 8121032807) (lf 7969786161343779700768) (lf 8121032807) (lf 8121032807))) (node (node (lf 95667176464518) (lf 3539325) (lf 95667176464518) (lf 95667176464518)) (node (lf 3959857203) (lf 8486421102795223040044) (lf 3959857203) (lf 3959857203)) (node (lf 14430150867) (lf 8559982882616152113166) (lf 14430150867) (lf 14430150867)) (node (lf 1657385143260282928) (lf 999903582021468198) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 5972893719) (lf 95666437537838) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 954862085102796852) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287348821) (lf 7010510426915794632724) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056379) (lf 122060556255302) (lf 2056379) (lf 2056379))) (node (node (lf 88253503491431971867082756) (lf 138546787581957) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 116556286296142) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479638) (lf 7969849206241004863510) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3277089))) (node (node (node (lf 79791760605869320014184452) (lf 3539291) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130303739076749) (lf 16912449614) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301387) (lf 7305631306099873546252) (lf 121510062301387) (lf 121510062301387)) (node (lf 811083) (lf 999903581618815008) (lf 811083) (lf 811083))) (node (node (lf 14026940559) (lf 1089590) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337380) (lf 981879284820557868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974708232082422267924) (lf 999890386271125518) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056439) (lf 999902483180912688) (lf 2056439) (lf 2056439))) (node (node (lf 14564139161) (lf 963869285229969460) (lf 14564139161) (lf 14564139161)) (node (lf 1548349) (lf 139646433083446) (lf 1548349) (lf 1548349)) (node (lf 103972048137830297584074776) (lf 999913476418306068) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 14093884496544902529086)) (node (node (lf 56628540203047) (lf 11543707692) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289283) (lf 9298194958719975735382) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321425) (lf 6789122479731647971354) (lf 15101321425) (lf 15101321425)) (lf 3506479))) (node (node (node (lf 1138699) (lf 3342697) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 126458467762266) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 7969876222341210996748) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1024109) (lf 122060555943968) (lf 1024109) (lf 1024109))) (node (node (lf 14161191059) (lf 14630838362) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 7822338317239982850094) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 999903580410855438) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980549813) (lf 990895284463042616) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983751221386) (lf 102263507501114) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1135011022429913260) (lf 1135009369000886330) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12765696388194831515674) (lf 6936696430122569564182) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195139)) (node (node (lf 3825606697) (lf 12080037940) (lf 3825606697) (lf 3825606697)) (node (lf 127008023060679) (lf 972859989528608790) (lf 127008023060679) (lf 127008023060679)) (node (lf 811043) (lf 999900282681229338) (lf 811043) (lf 811043)) (lf 3506491)))) (node (node (node (node (lf 1335443) (lf 3375437) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 983094) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 855787289937690684) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777095) (lf 6493992592248802672672) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552835723) (lf 3408249) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 7896017206044386557996) (lf 1450033) (lf 1450033)) (node (lf 114912656949392) (lf 990874390923231246) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523735119) (lf 999895885439959078) (lf 8523735119) (lf 8523735119))) (node (node (lf 5838921751) (lf 918828890909671468) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136281) (lf 8264979113515059462196) (lf 66524279136281) (lf 66524279136281)) (node (lf 118211661586583) (lf 7231844334202947633172) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 990900782423916606) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 123156108083344) (lf 1008922873824018516) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564857) (lf 954875279242330188) (lf 1564857) (lf 1564857)) (node (lf 123709890928845) (lf 990888685111476246) (lf 123709890928845) (lf 123709890928845)) (lf 3293461))) (node (node (node (lf 581639) (lf 3473751) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651620) (lf 119860458373196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 5903597691702104670220) (lf 14698504387) (lf 14698504387)) (node (lf 13282196222757367775272) (lf 7010591498306157215776) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 2214731791) (lf 3441023) (lf 2214731791) (lf 2214731791)) (node (lf 12148170915) (lf 1008900880974069804) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 7305631307199385174030) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 6936804530807277813808) (lf 958547) (lf 958547))) (node (node (lf 3825475609) (lf 954858787440328750) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124557991190806554) (lf 8265123228703135580212) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287348761) (lf 7010555462912068419604) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711436586065756220) (lf 122060556337232) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 11342749859) (lf 1144052852743716988) (lf 11342749859) (lf 11342749859)) (node (lf 14161584323) (lf 1035951066443415630) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 7674728322658879438870) (lf 1843297) (lf 1843297)) (lf 3260709))) (node (node (node (lf 1646727) (lf 3440993) (lf 1646727) (lf 1646727)) (node (lf 8707655931444491223180) (lf 123159530176596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301381) (lf 8560009903114404757516) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958125) (lf 990899680899006496) (lf 1958125) (lf 1958125))) (node (node (lf 11879587985) (lf 12483354682) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740197) (lf 7896017207143898185774) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530437) (lf 7674638246268285353998) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056371) (lf 990896383437815856) (lf 2056371) (lf 2056371))) (node (node (lf 6107127819) (lf 98964972961844) (lf 6107127819) (lf 6107127819)) (node (lf 68723570810925) (lf 116556286296118) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709622509769) (lf 6493947550754970746902) (lf 123709622509769) (lf 123709622509769)) (lf 17114783983)) (node (node (lf 783718705347707014) (lf 11677384750) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13758963909) (lf 1035947769116541018) (lf 13758963909) (lf 13758963909)) (node (lf 15101305049) (lf 7305631313796454940698) (lf 15101305049) (lf 15101305049)) (lf 3424565))) (node (node (node (lf 1812062219) (lf 3285391) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943849737030778894) (lf 126458870415456) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364581849158054887438) (lf 122060555780108) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389500973) (lf 6936768495413189017636) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013756563) (lf 15436144742) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 9298077843139431333934) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 990906276760911886) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 990899682509619256) (lf 2023543) (lf 2023543))) (node (node (lf 2214780943) (lf 102263507845178) (lf 2214780943) (lf 2214780943)) (node (lf 69823216705591) (lf 9298140900131284402234) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610379350171) (lf 7969714098252183502870) (lf 122610379350171) (lf 122610379350171)) (lf 3514795)) (node (node (lf 11879653543) (lf 116560312827956) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 846764697520144416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580613) (lf 990895282449776666) (lf 16443580613) (lf 16443580613)) (lf 3309885))))))
set_option maxRecDepth 524288 in
private def p33026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x228c44986cea13b226c422509b90da1fd23c7c8a90f1d0ca61838328a133055406f8074a12f038403a5095878e134a3dec7bb0f091e2602b8789108d1cee44d87bc82e7055c03a417182e600640b845799eb61bb4325873a89fb0cec83b857889eb13d436984fca1270b14161902ca0ef1fe440188569f271cbc1bf8758909b3e4c4264f4b8e2641da41ec8a3107921ee25c8f4a8cbb1a54245865d10f611f2848c865106140f6349870b2079423e0718074a11b200c3fc508b854e0a52844c2a7053121b6444886c9ffb1cbc1bf8ffca10f1cbc15c837d066d22e645c87ef0eaf1cac3ab86c7066d4216221842f093612040c18f22a1073e6445550818e5e05842ba507f915e217283ec8ab105322ec4144fff8be63ffa83dc7090d321d5283cc0d5016941de08f8314a0eb0fac30b5073884a01d2838c43b097216642c74f518e6e3d3c1a98f5105860b14819506f895e15c23d4c8a70f5141b63c480569e9f1cdc338822704523d3a835c7b50fd3226c3f450698412191243dc87b115e20aa3f6c8590fd9419e25785068f031a4c3c050658d261d5243ec87d0cb940be39b86e105860b148178590a0c713140124b378dda2cda3bec77d1159418624586b6a02f1cb4219867d202d417e39b8223071e0d4282ec2230ce5409639b8223072a1aa43b586db06a9218e1f1846e8f031cb443187812049410e821883ca0b71b5437084f69fd71cdc11183950d520d3436d876a8f0321343aa87810d763faa82cc8bb1099409639685750ae6194c8124f918e6e05ac2208f9120ad1d6e395875aa0af1cdc114816b06a541560368071033d414e34f875aa0a302c467b47598e1a1d62431c729117222f43c0877d1156213c828477f8efe218a7ebc0571fae0caa828c5750ae6192c35f873aa09f03e40b7504d81f204b2825c6931f4541263a98772a08f14dc2834565862e0a7c1da45638ac601c42b24531897612f4012452b8a621b6429550458d421cac38683890ead410e45188bea0831cac38486990ead186e2f9861aa07f080c0fe860aa07b3d843aa48798f0221e432e47438e86197445588bb10f121563bf8854a07719f481cc72b206e1cec7c2c8ab0f02213445c8f84a06f10dc34f872b0d761afc3aa84a10ae140d6457884ea06711048175031812205a4817c43f004940b621e8439004940ae3aa84a18942213a814c02102dd409e80288bea04b1b143aa501188764042811c70b0ea9408645988259112209280fc6b5203b22b44578882a0373d5c44050198cf6400c35a87d1117622027dfc68d1f7d405e45e877d109e22e43c088ab0e761afc2b850158d26404e3958756a0231a14339500f8de61a0c305500d84460a62805c6871f7d402615086b6a00f3f8445c5005914621aa801c213054209da800c66b0cce0da41a64f5f9ebe19727ffc3eb0c353ff615c83369ff7193432d86b704d612027fcc0b1023e064a7fbc21705720cfa7fac14b02493fce33b8ff18e521cea7f7c65f1fd11d5639587549fdb182c7b586109fd722ac39d4fe98de6182a7f2cfe510993f9e45c8fe59176207a7f1c84d1fc322ec45547d591121f527efc7d511122302093c0b9016e006403481269fbb077c35381e29fb701140ef86a71f513f6601780f502250ca619480571faf1fac3c4c87f0f110bee1dd83fc85e30bc436a82fa81ef12fc2c540f581ee03d43714fd5857a0d327e9c41b093d3f4636d86e10a513f3e28585130dc539267248e2d03f638f2724c1f703f239227e6c031029e01d2290c627083e14827e5c6290ce53f260d281cf1f8f1bec17a4fc3808e3f0a7e2cfbf0ce61cd40bb4fc19f82398c2068e709f870f041fd4fc1882a104472d4fbf8e6e08743394521808a14827dec045040201d27ddc0f302253ee610c868d087619ca290c1e300460ffa28ec5210a3a1b8a7dbc41b09453ed6023841f00e93ece39987150dc53ec612980a29f5f03cc17481129f5b028c052868d04b93eae1cf83af1c61028e01780a28f7722a43dd4fa7808a3e9a7d4c1fd1f510eb61ce83ad074a3b2a7d4c045034a078a7d3c1e3002201d2409c8a710251fc619f81930f571fc445787aa9f4b1e0445587428fef1ca43f787f70f021dfc45588550ae615d435f864b0e85063e1c080b1031d3e8e395870d07161d727d0c42900e93e7e44988a30fe53e7625485370a093e6e25f87350b2210fc1fe4f9991761fba7cbc72b05721c3419f8f730ead3e567bf85c29f2722ec42d44a18efa22f224dc49b00da12827c8c6e10b213d367a685909f1f1cdc10e836706a13e36345837304c13e2e15e82f89f1314dc2e14f878e6a10ec2c74f858e561a7c21b87550d8a15c27c1c7310d1210ec3a886d30b1d3e060b0833e9eff3d5c42d418d823e06327bec3d900493dee0e68f7987c618427bbc6ef0cfe0d7c39e4f758e561d643ad86bb0c8e1cf27b9c8bd1ee322bc3f84f6f856e0cda7b6c4890b853dae21286449ed31cac426884f0f021df445588bd0e76191c3aa4f6782c2085c2b986cd067d3d963958759117a1df442784330d023d8c36485709ec71cac35082130eae3d8632e88bd1ebf22bc43d4f5d8dce19f439e4f5b8e5a12ac2b84f598e5a058419d4f57917622e27aac6f50ea13d4e3bf88c29ea3163c37083529e9f163c7a6c4c5098e00927a5c59b0b113d2621783eb08f9) (ReplayFast.packedGroup 6 0x18c432f86a7207e44bc0ef51378a6a1c8289ad0070e7944ce353862aa26306a40e7512f834a182a896c3bb07f543762cc84b921e243741f1842b0ad2054427d50cba1c2122486588b4a2571cf48418338900b210440251298d4a1c5420e842b0c55449e25b84f2a24b080c0ef5123a07a14aa890d0350ae1447e37690e0a23b0f2c4008056a23714e42825119914e1c8488bc865113944563be883aa2271a141ef8608a1db1a0c8765111811202ca887c77d113d443607c910b82920492884c535024a14b2883c20f0c8944163358350a2070a6414d822103c51f763ee8784a203088c1a650f5a1ea15d287fc2b7067143f6163801b02d943ee04480b8a1bb1a1486e50f981ea044a87bc1cd05e543d67f1873ca1e719fc39e50f1897216641f184f28af340d43be8578a1df1be430450ed8de61822875c59f07c612dc2ac86f909e5218e3428862a1d3022405a50e785560aa403a50e58b3212e42c450e3856e0cfa870c67d1fe1437e34286f921bb0f8c30448998912226286dc3570671436633e90c721af3f8c7f850d581ae02da869c82f10a543462a385c2a19f03840cf50cd82f6171a865c77f0b85431e25790ab886615c2854c5950b1141d621b8570a0df0abc1568074a07b03e409250198dd2151c39050038b5a12fc2c44ffb8a7a1c827fbc217067d3f6610686449f9320b441e85049f5f035405b4fad842621f27d5c7750ef13e9629c87209eb710cc7ad4f9b804e42aa27ec72f09f93e5e395903c8cbb10bc32e4f818d463fea3f8c72f0fe13d9e1c08f669eb308547ac4f6f8082431a2bcc7290af13d3615090189e9305347ec48bb8e6a3d32457c0331f9122a60178fac914f1c3c83a48a3808e3e6a450c72f1f01226e1bf8f9691331a6c7a448978e5e3dba44ac5f32151223e3958fa491131cb483748878d2e400a093c043024d21fe1bd8ff68eb31cac3ac487387623eaa433c14f1f5d041e01481068c2f17cc30b41b9805606e20ddc02b037506de01581b6879b00b41e643cb805a0f2a1e7c02d079d026e013809a812f009c04b4099804e026204ec0270139048601d8120821700a408541d9807a07620edc03d03b50436014810c87a300b41e84109805204221f7c03f07dd0fc601f83f087db00fc1f643f3807e0fca30cc5f30c311f2e45787ca904322bc410478b91761e2a432c8bb10cd20e645d88388fc322ec3f0400b90fe002a406c87f10191efe43f87be8f2721fc3c9481990fe21ca3edc87f0fb5205e43f88189017226c405479b91361e6a401c89b102d1f3e40187ce8f5f200c3d7484190ca2102413c865104d1eb643287ac90fb222443e48779112221a1dcc8a3077120de45188a08fbf228c3ef4811914620da400c801102121d6400887690972004425481d9002207242cc85910e91ffe42c87fe8fbb21643ee47c790b21f1a3e0c8590f811dde4548776901322a44044775914e1dd23e1c8a70f851b3e44c86ce900b225c367478d912a1b3a3c5c88f0d9d0ee640283b880af1e3402b47858f16015a3c1c78500ad1de63c1805680171de4005477b8ef6002a3bbc77700151fe63fc8803109f2314809433b870a058419c86cd0e560cec32d86c70caa404c45e88af109e15da829c72b20a50cde3978336867f1cbc19f43398e5e0ce219ec72f06791d0639487409ebb1ca47ae45758e5a15d22b8c72d0ae115ce39685728aef1cb42bb50bf808e42fa85ec04121793fd60218ff4a0f3010483c4fdb83fa3f6a7eec0451fb93d563988f5485f7011c17d504d80864132864c69f204503de39a80f69fab1cdc7ea4521840614827ddc0311f75077e02281de83c301140f041e3808a078a0f3c04503cd0ffe02383fe87fb011c1fe43fb808e0fea200c04708011dae399876a83cb01140f2458d8e6a16322c5c7350b150d5639b83548b231cd42c845898e6a16222c7c7350b1d21ee39a887a9f0716747c140a9805e02a2052c02f014904660188118822b00c408a41138062044a05cc041017104a60218128825b010c096412b808604aa05bc041016d02ce02080b2816b010405a40a7805e029a055c02f0155045e0188116824b010c092411b8062046a0e7c033039d0f9601a83e4869b1cdc1a6434f8e6e0d3a1a8c73706a10d4e39b83529eef1ca47bb47518e621d42860c041218142ee39490baa0e31cd48384f5986ba05843fb8f588eeb1dd400550c78166022c862c08d0ce5430e2bf81709ea708a411386e309831304261802490633a6c75f83071b2d1d76395869f09021d747a98830a183035c85e50bf87820ff285ec08d016942ee396872f16fd42e6023852aa16f10bc2448480a16b12dc27c50b3883a108c1e24e279c4e349c1698e46a16337946c08185198942be009801502dd1fbe39487ee9f4f3e9c14a507f8be61a7438890ae915b41fc45650af83ae186245cc72911711cf6394873c8f9b22243e64fe1886e3d6a39fc7290e7d3dbe10b8f6e9f4b12bc2b948b98e7a3f8445c482f911220ba3f7cfa50fdd42b6397821706f60cda7cfcf9f0d9d1f4645d87d0a147428c02b50ab80ae428c04e486b90d6228c41650a98d32185a3c3c89b0f0e015a3dec0570f7a06da853c14900e91e8e45387a2912322bc44886cea14b210c3ccc8a90f31428e3c78784908b211444d90a18f6a066284fc311117e1f9645187e49127)) (q (ReplayFast.packedGroup 6 0x166c3a88357066e423446290130d3e2792983c6e713e61a0c37489e70d821aec35f86e5202a22f481a8f71066e0d5c3a885710b4210cc4f153058d264c0e3808754a6030dfc4ef52ff8e0e277a97ec1cd25f7097413182af01494be63b789f4a2a71b84963915306a53dee3468f7a831b0e2c0c652f78db60bca97ac6770e814bce2d68528a5e30f8c342861105de13ea977c2ef09e94bb615e92eca0af10ec82b847708de037405152ed9f160bcc0a78114a5d70734343825ca4ab495445f52e98cee3fc4973c6e713e14b967ab9012911b1f3c44641c184ca09840e0821f00494b8e38689dea5c33d5c3aa52df8dde0d6c39e52dd9efe1d5296dd01b0ea94b6633b86ef1fe14b5e24985c2a5ab0f8c27d51c18d0e47027a9c7371ea54b4e3768ff0a48b007c00c812324894b4607e80fb0dc5200e06180990f22200c23d83ec83bb08840ee92cf8d4e0a52966c16d235e02ca085c4cf01d2042a965c65f0cd211ca23cc4790cc611c2964c46d08ba19ca963c2c3044e0d4a962c10725870c943f6879ea58310141db810925360f2a95fc14d02294af630a81d8a5771a1c30552b98292080419852b7804e03243bc52b58c3e0ff2959c6230a2e0ffa958c0c5004e00ec07492af8f061e6408452ad82a6034c83952ab88561912954c6fb0c21371e01f803b1b8d4a1e352876a8f734a1c3dc4795879620043ca52a78c8a4a960378568a547038c25252a181ba128a872c43b21c94a7e32f866908e92b1694f85470a7a2b1294fcacb0a6e2b4294ec68d23dd4a6e40087a0a53305542b4529780e601ac251529581f23fd280fc677203d4a4e2058786a523198c338825ca51f1a2c233c6f70ea1116622c84670ce54a360fa802b007604d4836528b827a03a4281812089d7137c27586e2a513117c24e52878f860762942c5e90ad14a0e07f86e2a50303a4084527f85ce044a93ec60101e949ee0fe81dea4f3146409452778bd215aa93ac0f3022949ce3138644a4e303ac084526f8a460fea936c083014949ae047816ea4d31f043cf5267860e06840ed52658bd21272931c4a324c301a42b4525f8102034405a475790fa1fd44608756a4bb1b0c365925ba02649667b98336a03f407c7f85257834206ea839c03520e5495641b8722a4a71c1429e8504a4a3191c809524f8f162272363c6c7066d493606080bf1c69492e06680c3197134be014802d005634ba924ce391dda17047735247a21e1cfa922c4c10a59490e3849041204e2252920c6db0dc214b291fc21b0ce548f641b88bea4771d6c7bf85c6a473054408d523780da067a91ac47b0a1148ce1628352a4630f9c241522f828e04aa916c0d3016d48ae041816ea45302240b752278d42404a65ec185197948963ef82d8a4470d54162812ca44320a440f521f8dce1cfa90ec4a92395486e37690f2a433025c90bc7930f394856111835488a710cc2295211a0da4842909c701202948464238554a41f03e4094520d8d8a194c2b8520b856a0c42904c2132349481e0d883c70c21481637e86e2a3fb215c42a908d118647f2901c0690229480615a8892a3ff0e3480a51fd870a1d6c80a86550d8e0cfa8fcc38d23f115e62558578a3f70d6c44b51f98d421d6a3ffc36722c11dee3ff877aa3ef1c0c44951f58702085c45051f38702085c42b908d114147c610c8298a3df086433951ed82c20cf28f5c4ab0ae547a635483950ed5479e0e682f89ea70af47a98fd4a3cb0d1437151e39c020e6c70551e18dde438287bc6fb21ed477e3738ff1200e40528eec26308d618428edcf5306a5476638c86e2a3af1a148eac6fb0c11474e32b8570a2db1aa48b651d18cfe3fc28d7c38f235d473e3738ff0a39b1a7c7d151cb823e472629c8506a38f14e426951c5870e46928e1c145024947060e6860aa37f409c83f47118be61c4444951bd857a0d3a7d6c6a31f5946ee1148350a37318d431651b7815a0a628dac37d057246ce0b0833f0cb642027bdc6f91ef546c614f91a4a35f088c8a551ad8dde1cfa8d5c11f1b6d46a610a835d210d469e41b8724a34b02c4351827a8ff705e40be8db68f371fec3cd8106a347047c29e8db6a34304b482680fb069d467e039806f0ad546761dd84f8a33702c435190b6a333047c38990478952411a8cbc6e721c146560b09188a32717dc3ba51918ce209828c7c11f0e26419a8c6c43701621a8c240518b86fa0ae419c51898fee0ce28c3c14b02554616035806f033d460e31a860aa3030d2c339517f8df213da8bec4b709ed45ee1eb84f2a2f301a42525177857a0bd28bac7170ed54416882876aa2e717a48b98dcf02fe341a8b9c5ef0bd239d28b8c2550ce545be0a38124a2db0e4c3b5511b8952446a8afc69f20a612248af90b6a2d71e643c15169839a459e3438610a2cb01a42b551638c963fc22bcc7010af1458610e834ca2bf060c2e3515d857a1b8a165c811106e224c26a82cb0e49456e42a88c32029456604580b8a2af08748a55155844e454e1148530a2a30214051514f838209728a6c4ab0af142a621d90a8a2970d947ea5145877e0f927b4c38f220115e637685791ed215c445e9144a087410c28351499fe2191c3aa51479eae15c48a2c6530ea9450e1f38504a28318d41f3862aa27f21542b9513d917a44ee3be8ff0a27310ec34283e321e21744237512f8c56) (ReplayFast.packedGroup 6 0x109c9324815901220521bac375251d4e9607582d3020d49ce037807124e542fe20f8627217d1fb60a5851502510c963c287ed06494e8e08490a50aa5495e0f59256a743083c103860a8503022c14080b2a25b10648964fa181c63e829cfc28303c2006c059539d805a103c836539b8f3a04229ccc0d127114e5e019802f04c54e56836871f0fd60caa9c9c0c500f6025a9c8c15109d215aa9c7c14501e204523dec1a10f794e363c1879902194e2e232849aa7130204059538782ae10742b5538581e604629b4c14526d14e0e00c80a4a70320343d3537f8032044a9bec4af0ae5234646888d300e9233646688cf00e9498e2139262a6f7078c14a47dd8fba0a929bcc0dd09394dde2749238a6eb215c8468338a6e710dc2ba537188524dbe07184a2a3831bec8e047898f12154a9b6c65f0cca0a6240bc409076e133c1f88555102e211a9b5c6870c1149e60a59278a6d303c408953678a3e149c37153658402078a9b1c0f1028a04a29b0c1a5039d4d7e13a8e9aa4a712bc929535d8586089c1a6535b8c66449431553598c2208243044af58926123c57a53578d0a0f6430853558d1a098a9a9c16b23753a460a88fba98e331c474882371dad4b762a3870125ba17129a8c0d322214d3e3be90e0a0c719c411390630b1140be370902ea69b19c4113822911754d2e2578576a34f469c45f53498e1a404a9a3d2e111394c2621d8588a5ff1c647a952e98e324422902c4f908d613da884c4b72409427e44e87249e9f44d43aa48a7895e43422e4c2b5213d15ee2f988a688e31b842bd443588e217244f584bf13d21b64370843513ea23344678391221215ee2bd85851e9e0d52884d2e7250e27bc3b789f113ca1c3c9a489eca1a33fc47f190748b9310d44fa85c925d1213642690d08b9311c425392e70cee3fc4455905920ea2792238d2e708e227ac88489e9095e17244f9867726124bfa9a1c7050a7a4d067f8910f0e414c2623889eb086e279297fcff11fc615c2884c47113d610d44fa92e7221216c44f689e525d2433624784370d2a19dc7f888b3115622d441790590efe12048668574a5f3185c39083e70a6a14a2884c9f1221227bc31b869113ca10d44fa92e70eda1dbc4f989ed0cee123c98a5109886a27d438b934088e311c497f89f09c2716cc3b54471a2124be49a1934708e1172621a930888e327b44f2848f0d2a27a497389f10a7a44644f78471093610ec7df89c10cf617247c489e7260e1c8467ed3210d65172621a8e1313e911c64f689e913e214f421a89f513ca123c3b484711e4233f42e48e139c264ba63b689f29c2721743be92e899fb05f40c18e1321f633f2238c43513ea1c544f689e913e214f4973873722524a642b1856900de01a40ab876d13e6432c4f1843b20e23efc2cc816b0562028c1da8471068a13aa9a4c53d22314d1e21a89f50eca4d0e9a189f0a68b047c6c1534393ca4be44f6910913d214f421a89f525ce44644f7871526830e4494351198d2a17cc31b9118a66f0524095531190ca22aa884d109086a27d42d993110b2219c41a9839b06a94c4621a89f50ede4c42997c8b310ee1aca988c9ed2622123c4f253158d6640747f8531193da442421a89f50b661c5c87d9311093634041c8876b1e4a19ac0c1834d075639ba988d2e7087616242ce859913e6279c33b8ff1116a1dfc2e1854713e1442621a89f50b661c5c97388cd119e0b0c16289df13ca40bc0b58349206243ec01292870b12079c97c89ed091e4c4424d859d08be27cc1e286771fe20fd445a84a30efe01a488485c2a6233c9475c8d0103060c0c73783b11e094be621a92f8a05f1644220902ea5c712fc29450a18f0e428240fc68704c110d697189f10d261d5445e877d25d227cc3b889ed06d21db44fa87010d261a0c3aa88c1117e230c41288370efe4c4431a86f30c121d4421a932f078e278c2499315103e170a988c6930e021dc44f692e7266e1c842a389e7267e278c21a9310a67f16847aa532f8d124cbc3a844358cea19ec21a533d8b363d5299dc8bf106e1c827bcc6f91ef14ce62d680f6a66716b4854481f8a8e279a21ac77113da1db44fa86932666278c249867926621d1499b86b30d6e18d431e8609078e10d499a881e886b112c22a84350fb3031c15280970f1e1f6299bc881266b3d5c98253338eda27d499793318de61d42997c7010ee227b497387450b4216744f389eb0a8e12ac83288bf102220dc269932d8e424cae1e386350c114ca616080f505f14c9e8098655066d4c963ef883711260b642668724a6471c8c990c83711094c7e38c862a8f1b21f43c6531da47a404a98dd14507ca0eec2945301856a1e2a973d2e713e64c043b889eca63320bc23e530d8a5a1f9408e8310a6034c049865317878e112a903c8250f9a112c903823ea6034c04984c76d13e94c0697389f313e21a0c98486bb0dca1a4c33c849320ca230443b86b30c6a4c0430553158b36112c21989eaa6271a4c33c931189261aca987c215066d4c3697389f2a613278c986930913cd4c3637489f0a61718d414f86b4a6131b9497389f30d1227c49808f78a60f18d486f53018d7e1b9437386eb0dd227cc4ee89e70d0607344e0930113c20db43a8859b0b4227ac4f184330ae221544619304a603085498086e713e61a0c37489e70d821aec372930713d6))) (q (q (ReplayFast.packedGroup 6 0x3b342678ed31daa10ac2f0856a815f34f40538d9726f21e9c0fa8e2f028e02bc02880e7003200540078603255e3b3405d80751f6a10a47678ed12582032422193e6a6f3304409e813b1da63afc9f2927d8a364ff23d3c01f26f107d60fa8d3d014e365c09c80af00a2039c00a800f003e49f43d38ed1085201d40a58ed3099e4de495793b1818a02fc9c0d3c718c94de601f803d1d9e501c74d47a7a4fa02bc0538d971a7a03349bc8ed3029610ac3d35379819a04e402880e700324ad626792af00724fb293ecd3d014e365c09c80af00a2039c010806d00d202ec3d38ed3099e4abc01f88179d9e49bc76b47a79a7a029c6cb8139015e014407387a709964f2c9578569007e146476747a7814e365c190c5670a2a3b5a057c0a71b2e008420183211d9e180c766840f1da614641fd40a7804202bc76786031d9a029c207840d1da6116676893b31dad0c660aa80e12775029e0578ecf014e0b8620f810b80424ec476b40a7815e3b3c3018ecd1a7a3b4c26780a706323afc22c84cf083e04c4073802105c20f44403880910021e8c42187a102160fec27f812106361552170c0190886029463284491daa0b847684459899e04c401d805101ce02ec9574319803e073c098803b0052014418c805710020f4422184590c0301a4198446580d24a3c0708c6508923b4222cc13100a200640078fb5014a054c63292b11c5d0c6620f800f0042304405d8fb502a638bc06280cd18ca3b4412492b508b2127a053c6011a7a02bc76786031d9a133c098803b0052014400c800f05920b040e6810b05ea1e74406906d07a202ec2218fb5014e054c63280c51c5d02be69e832106323b4c05781f487df032476840af8a0604c401d802900a200641db84cf079e201c4048813015e1e0a1f6c5030076014400c87970f3a204c83680af87da02ec05793ec86330c8418c8d3d0856180c76683ef023a0054007801f017601d40ab81551d7e20c4717830503be02fc9e843ef876e10ac098803b0052014400f87790f0e015c40987b510020f341e7844309960fbc9dd856b0b7e06740cc8e2e87df10ac08e806902ae3afc418830503c6077c7658613051a0fbc66d847b093e3b42190c40503e90c6669e8131007600a402883191da610ac3018ecd076e0c8476b846500ae20041e784cb1daa172c2b14465802a003c05d807502aa38bc06280cd18ca3b442e8937908ca3b52190c3b7085600ec02880e7002a003c27f81210f4a1e9c404906d017601d40aa85611c5e03140668c651da20f34221937886330c840fac6031d99014602a93cf1b2e503475f81fb1db2014420f842b084a3b3c7698ecd03ea34f4a0c8319064107d6a068ebf03f63b640fa8e7f03de3a6c0f4801f1822205a028d40d1d7e07ec76c81f51cfe07bc74d81e9003e30440288817a82e49f2028d40d1d7e07bc74d81e9003e01440f14321899e0edc9459381079d0146a068ebf03ea39fc0fd8ed90c063b3469e81ef1d364f3c6cb80510c26189c767941f1da650642818321102d507ea068ebf03ea39fc0fd8ed9284207bc74d94250c4a18049e78d971822507c2b381551c5e50ac3718101285150ae9e78d9701fe50a60bc8deca83f503475f81fb1db207d473f801f03d217f430081cf03de3a6c9e78d97003200540078c110982507c371826101fe37b40bc8e2f284f05549475425a81a508e1608fc6a8430054007801f003214c469e940d1d7e07ec76c81f51cfe07bc74d81e90c02180c27c81e32796503475f81f51cfe07ec76c86031d9a0054007801f003214c426581ef1d36015460886130c4e189476786e3076e03fc1e78ded100e200440987a107e21ecc27f92991c5d507e00f821903bd50763108644a8371be427c5419876e0154028810b099e1e7440683cea82f18940f15415873a504e92f91f0a823178476a540da79e365c1d8940d1c5d503e2358ed4a81b06041cf8ecaa817055c198540987e220541e754078c4e078aa02c57f0b49500e00c80b528034f8466d53ff8a223b5a9fec15708564fee9e58568a7f34dac0e753f588d602929f7d3f518c94f3e0f493ef1d7e05249e753f7802a003c2109096a7eb110c9f9c0d901494fc627f812aa7df07d473f81fb1db230440f4801f03de3a6c0f1862527c94f3e9e78330a7a34f4466d53cf98224f3c37d92d0a7db02d466d53cf81e203e46f680fb0da20bd49e793eb876238ba9e7c149279e149476b53e9888611249f3c0a518c94f9630092d0a7c7078c74d53e182fe05ec6cb80f91bd94f7e26584cf07ca3b329eec3bb08320f929edc0c9089202629ecc07b01314f5e20383eca7ab083c03a53d38972163a9e8c28d1d954f3e0bc812b1b2d4f3620e83faa797174c76b53c982fe4f1e92f8cdaa78b020406880a4a78708247da53c18972162a9dfc4270bd615a29dec08311514a4e01f9292a777003c00a8074a77306a416342eb81ea045216fc2eb05be1b8a3f6d2d10fd94ede21393b581c21272434c89110d2186a9d9c427276314441fd53af88d613941f242ed807e0edc88e42e18852178c2524117822e0b8417686e28f6704e49384085810a021c3394003805206643d987b50f321e1c0018108a6c307f49b052af80524aba9d6c029027a104c957409b80f2112404d53ab8296483a9d4c0d101454e9e25b8532a51f00bc06c8074a4cb) (ReplayFast.packedGroup 6 0x59c1324309882e0c24166803b07a20ee2184c03b005201442108ed1019a0c221e8ced5082e00a4028802127be096c221845f18ca3b4406285c1256e4a4c83688130f22211c04c8557001218dc1f843b99daa132c20b803b005201440108ecf08324f7412d845f18ca3b4406283098b824282166c02109fe140c767841907f5048600c812118ca0364166412187a23b3c20c8d97007601f476c810b1da6105c0538d3d00520144073802102423afc0a993bb0176034c3c192af19b61e3c1dc41219d9e106420b802900a2039c0108c0f181a1c7c1f784d1099a4f7c0908ed108be3b52090c03b01924adc3c287a310b2048431f8301060e0c24348886887df0424852855487a3365c01d807d1db2042c7698417014e34f402880e7003200841e883ef25161e943d1879902123b549fa8c65256e3b44210845f27bd0fbe69e807d1db2029c0858ed31b2e00ec1e884170052014400f843107de319422c8cdb05c23b4423d80c307e6118640e805685c3006417044599b2e116469e807d1db2029c0858ed31b2e00ec1e88019003e3f740ef828d1d960c1475f941501450fbe00f807d1db2365c0858ed3014e34f423081df07de032405e8ed119b64fdc14681531d960c1475f43ef80760f4420b802900a2039c00c9293255e1e442658ed507de4fb2230cd9708b33a6c418830d075910c6309861527c50fbe03c818501323b5c6f684430b9e15fc2d143d1882e00a402880e7004201b405d80d901a64a4c9578c6519b61e441dcd3df00f20c66221809885c3118405242cda7ea3b520b3c0cd02cd08f606480c32701059e2e087888217059c767841d0215059e0b38e2f047a0996768801927c20c8466d423d807e014403e8ed90816029c69e802902ce38bc066906d0f3a4a4c3c880e700420994038806902ae3afc1668ecd255e0b84265823c85c3059c71780cd014e34f4073801f0042041c16482d31cfe073c116809d18ca4ebc76a42cd9a7a00a401f807d1db2102c02880a7019a1e0c40480190599099669e8029007e01f476c840b00a2029c0b38e2f019a1e0c404801904ca4eec2118ecd059b0edc9f483cc84cb014403e8ed9014e34f401481671c5e033494987b500da09942df819884cb00fc028807d1db2102c0538d3d02ce38bc06680e7255e07d6265856a82cf0054007815502ce365c76b85d503ea01d40698cdb03160e8c76541f582aa48da0b3c15502ce3b3c20e8519282215a20b3c0f91bda01f476c81671da210540aa80a71a7a00a402880e7002a003c010803f03ea3b34211928f00ea319405d807b25264abc3c884cb013208f622183e483eb00fc07c8ded082a00a402881f518ca08c603d80c921464f6a0fac15501b23b542f0819e82cf109c18c40a79a7a04ec75f813927d501f669e801500fa029c09c813d1c5e099476940a780fa005400780a71da610ac1328e2f02ce01d4068940082cf0054132814b1b2e4f2471740a780fa34f40738021014e04243ce880d02ce110ca078ecd081e0f420b3cd3d0f4e01f401080a72706014407380bb01ba4eb476840a78996133c7668ed5084a11ac1f2407d9a7a1e9c632807d014e07d4769813d059a039c0288021046208f40b392af08120fec76742cd80a2039c201842907de4aba11ec4ff18ca01f40738d3d014e07d4769813d02121e5c3d186d50da61b4411893bb0246365c08181210a5e007c874940719b620c49f081531c5d08c6073813d02121e743d3805101764e742ff8ecc83eb1e9c02880e7002a003c21585ff1d9a07d46cb8131046201d49fd80bb255e10149ff8ece846304c4028815505c238bc7678405256107d621587a700a2039c00a800f029601d405d81f5255e1014767851927f507d607c8ded00f6003c2158015029601d40298139027638bc75f831908ca034c9fe8ed119b613fc28c8ecf076e200a053cd3d1822029c098813d0276365c7698ebf24fa4b42053cc65014e02ec0b3c0bd19b6006405a40a798ca01f40738d3d02121e743c987970f521e8c3d380a71cfe00a40288019002a003c00f8021181a3044957840303ea110c22c93ad081e10247668ecf07ca14c42fd82cd25a21b8c6cb80ff1bda501c03d8e9b012e068411e8231001610c4225920710461fd41dc84b109660484843816688b334f4632807d03ea110c3d380e700a24abc20180211da6116476683e509ca3b5222cc021080a103422c8ece83eb1e9c0738051255e100c084879d0f2600640108c110132002403d80791bda336c07c810101fe365c37181f51da64acc76784071da20c8606b80b483eb039c02892af08060424014802103ea3b3c166c62307f901f63d380a71cfe34f4014805101ce00540108c0f181a304426583211da604f426784d1099a3b3476a842507ca17fc221845f1da20324209906d0f061e1c7cd879d0f1e20cc11e8231020e026416982cd00f601e403e8ebf1bda336c08080ff255a1b8c71786ff0b821e3434a84988643132c0538e7f1a7a3b542158fb51b2e052c1904fb5826210ac01480e707da38bc0629379020e0b4c75f81571f694de601d842b00a200843ce906d05c23b3c20284071d9a3b4422f83e49f6b15ac2e58ed687db17840aa856a84cb10aca13425b899e4f7c2358ecc83eb10241f640af84b6199413240a79a7a029c6cb81f51c5e02bc0a384cb0c06)) (q (ReplayFast.packedGroup 6 0x4eb29d7d03f03c14eb60e7860aa7531c0c34886370c32445c39153a58e5a12ac44842658dd209929d1d34d205e0d527bec1c51ef94e7e3089359039d4e76436861aa243408c257912111794e0604180a8a6f321e444053498faa1f9a97bc6d125ed453e10d914ea67f18d435a5337a1f602e40458352a6674cdc095814505e94cc6380870d16bd40ce37082c120661642991c44100494bc6262843f0b114b1621d8fbea57b008c1e18e9aa10f1cf48419086a5730d744e652b5843a0972959d2a7258d4ac692a921289fb05843ad90150caa194c36284fca55b107c1fd52ab897e4cca953c01b003e05ba87ac43321e94a4e3668576a51f4c8c35a528b8036086c97d5287966610cc5915283871249f491e92128f9f1f3c45b5135a26a404a8fdd2df210647ea940c2b706b24c3a93ec31b0e0e1c8a8edc73723b5460639b918098cb19dc6324c118cee30428eec68523b949ee36a87fea4df12dc8bf42ed880a0bb208bc14f022d418e1149062a4c304ec96251198e1e44628e5c713239545ce2eb91728cbb19e432e4f678e5e3d9a3fcc70d0ff1303e37d8c0e8797105c1e5525d8e020922922c0632489493609992b0a38703c48e1524b8df64bc291bc20f2555487621592a6a40f193c92e51398e26487286ec59f22713d3637c90dc915f1a5c7a641fd83fa22ba766c2b91d993a6e3528e9a8f4f04ec3d34555808615528eac13b274945a6101941c8137030c04d4319887e0c628aec0d5273d11661b68458a27b05549df50f18406501a852c5eb276d15ee34d857aa147106c9375097818649327efc0cf24953f6e37c90f0912b1c2444a487f8e5e21fa433c03110cd278621a89e09f6b02049d44fa1829a49d27cdc715250d3de637d91689db31a2499f4ecf834a3f6a17dc41905f51fe61bf87f91ff93b3610a837f066d3a6e38a935a9bdb05fc6744c65a27a4d222ffc2c10bfd304689a9348981f07348b4846b26a923be7ef91a4827b04f49d148c58aea1284809486990da1862323c6470c9a496a419c42b0ad505ce1058172906308140e7481d8826033c3bc48178df2183a318c7190c61200e00f81288fb747540e7428181aa02cc14090c48f6f089414790c48f0f035c87443cb83f6050c3c34007805a202c3c3800707951ebe06d82e08f53035488847a785a604323d2c65f0cd609723d1c7db0f6d1e661068fa08f1b024404786728c2b40fc0f145ff857e00922ecc1a524f5127606b849c8b1b22ec0b480248aab051c84b44d18e6e4572266c42f089512c620d83fc853701b49304293853619ac14944998d2e09ea232c683266111667ea86f70cca1d42218c58d0b1e12fc2dd43f38d520e4c11183b3053106360c687af118a3e8a085c10b08dd0fbe1ae8a2e87a3034c87443b9897e16cc2c443ada09606343d688c28633007401084c502da163a184c0d905c3020c05142cd8162341a132c70f0a72446212dc67725bd09263738f4e82cf087c0494121842e226a085c68d014611e2083c13125010406423855681fb0404941407d8d0a3de2028c2490ce5000e03e8e2f000601bc035805080fb000c03594028007000c07980f11bda365c03e81791c5d029e20e807480fb000c0a6807d277603cc6f680f11b2e034c0c28cda80fb01b4001814d00a33b5c0cf85cf1da9000e02880e7002a003c69e807d1db2029c0858ed3082e04840b38003028e03f476880e127ee01d4766841b099e3b3c01f92ae81fb0484001814702163b4c69e80fd099e3b34083803f00723b3c66d8419047b034c9dd41079a7a048407c8ded0006042c76980fd02ce01f476c8417014e00a402880210f061e3c083806d01b24f7c632844327b1041e69e80e70032048407c8ded0006042c76980fd099e3b3476a80a700fa3b6420b805102ce00a4836879d020e0b243c1878f0ef21f0c0a38015001e007c03a93f508323194767807b012e08b40e78e7f05a606cc75f83ad0312336c0598267257a4ae474d40fd8242000c0a3816700fa3b640858ed3082e029c69e805101ce006400a800f255e042401f80390002001c3ce8ecf19b61e4c40680d300ea106476693db27de0f2a001c167024201f476c810b1da6105c0538d3d00a238bc07e8ed10b8208f476684cf000508f620b805101ce08f4957803f1d9e3b5c291912c847b170420b802900a208f420c8ecf007e428211eced501f237b4014805100424f7c12d844318ca01ec04c87912526205a07ecd3d024203e46f6816700fa3b640858ed3082e029c014805101ce008411e8c6500f603f421082650f064abc3c7831927bd099600a800f004200fc01c8ecf19b6035c1fd812300e903f60b3812101fa01f476c810b1da6105c0538d3d00a2039c00a800f00423b3426792af007e00e44778ecf19b613e420d80d70da201d4937924507f508f669e816700fa3b640858ed3082e029c02880e70032037411e92b51d9908f606e82e082cf02ec0908015001e059c03a8147276238ba0b3c23d00e200640b38c6501763b5c92f8cdb017e38bc2ec819e82cf02ec05e93ec824301f476c810b1da6105c0538d3d00a2039c0108d970076048476684cf255e059c27f85031d9e0fec20d823d847a3b420b3c1090f42212c20b83ef0aa61c7c0cb93eb1d7d04866cb803b00fa3b640858ed3082e029c69e802900a20b340908e2f0612) (q (ReplayFast.packedGroup 6 0x53d62548539185e224aa79cf73067d53c694a8532a9df075c30c54eda1f633daa75c37d05721cbc25594e982c253942bb8f9f8cb6195c7cf88a0a4a31ca44488893117a22c49285301a60222aaa73c2b90a7212a438386e906fa472c6178804a9cb0df415c816110ad538e31b8616911f223c2509022a94b1a4c811549d8e5a1d5445f949d117951be37b946f05e9493e37484a9249d225e1c08896a8cb12a4a3253f381064fca16ec2b705b94cb6a3993dd279e18249f1861f2949136e41b88110dd24cb426d549f8d12527a995c3852501135e29c84a90dd2204441b932b09ad496e1c186a1042e496a995d32b1f49538615086b4a9bf12842b954dd918222fc43b88110d6a4cac26c54db8cf619e455a54d99126535e4288570a9ab384c33483b8a9a722f47b89280a9a31a8c2178878a8a710dca2954cf8cd60982928d2511fe115361ec83c486471ba42a683230e494c8e97893230b1153367ab8f99264d532e7f8867f13a5504e34f8754a7bf0a9ca0982608c371a6430d5163a06a1df48b193de8a0b294453589d3140a09947bb8a7f11621a9428251b98a0a22c213cc6a50d2e19dc7f888b30faa22ac82c8fe115aa084c15080b1203e46e413c53878a5a4e1c29954c988760ee2282c7050a7212a441e88370a0a45047d245658c6e50f42b286b4a98f0e040588cf2a4370d7490d4fe39fc647aaa62c6e927ce50f45e954c38cee1ba47f888b1115620dc82c943d17b63f845df53b3839e4eb49d9515d83fe4572a60d3ad28e601d2a5fc38123f552e60ff82b0a34b0a848d24b27a9722c9aa5ec0a5015d52ee45f8758a8d31ba454289ed14d647e4254853928d222faa5cc48b165d52de38b86e2a96b1cd438b85b3077203dc2209436a967085484354b1902222c487054af85c61b8aa56c4bf0b661642a55c03300620be2a54c6a91c271c5c70954a79c6236640bf8cdca0571c648ed4f5ba0563d6aa52c21f0ce547f60b091fd0ae5528e42a8f5aa94320dca1e549f8b3a1d42a4ec893206a474a367c72b0d9d0886110858ea93722aca4ccf572425525e349867722694b9697288aaa92b128483a54938fe6524a367d2070d9e224c8469493917e4c9a903c659240d5246211856aa91f1ccc354905ca91b18dc5a0548b8f1a50daa44c7330d523ee2a43c5890db21daaa42cb1f24022d0aa41d0d71fc152065be8fe116e951fe1a38672a8db2cec5978b41095214e4382946c898f2c547f08b028443131426382210ce546ae29c91aaa7eb33d46dc817f1ca92ebe25590350efa4fd42bb9163175d50c63c69430a8fb4f8c9ad484d891e21347f0547b872a4402980c707260118ae352862aa49f1c149278fa4a3df1a2c8f7547990ee2182a3bc6f30d061842a3acfa5167551ce01a80330c2151c638b8528a62f2b343188adaa12b18d498b47278dd2204441b87270e4a18d436290950c1151be18b93e6a85312a4a14546d87d614128e4c4a9239151ae21d8474a8d320442695467904a112a8fbc5f323ed519629c8fa528c74cac2695367808e13049b38102a8c30214054545f8dc640ce15f9032a8bb17fc371545b8cb21b2c19b545982c229f29e4c68508e54f1e111835506a20b0c16293c90cd2110421f93c7008a0092a2bcfe116f148d608f8713246a064aa2ad3e31fa109f601e803904f9514e351887ca8a301140238632a7fb1a449fe544f80e60782a26d32511621cfa992c7072649512e2198450a64b0ad499254498df61342a23cad717be51160eb88868c331a4431b87030c31510e343860ca883125406286b70ca6114260ec2b5183950fe014802d09b150f631b87030e4550ee342860c844308941108024a873122c266543781fa05b260ecc1d264950d625f86e2a867008c1ec939e9f4b1ba47d253e78dd24f9a8e3c4a9238d4f8634a93e082eb020c0ba4fa58e0a3e92a18c0fd02e94f8624586b2a5f70734a0c801d25f54f4610c93e127a23b3c12e542f8faa21dc13b86b5237307448dc542d8c6a4702a15c6a50e2a18b2a14c53909a9215e397885110ae224c8468659067d4c96374932487cb108c1f254278cc619c41315425806600bc057542182c229eaa0fc1d10c59507622286b6a82f0074010816c877f0efca0b51c98e0a4722a0ccf792382505e21283e4a82b00840bb51e78df6479a900c7072401504671c8ce102fe367aa07c68110f950366d9940782fe33ba6f6ce471bda36aa0a7c14f24e9500e10e82bd06d60d4aa00ca8d0c6e2a22830c69520c14ffe0eb93a8a7fb18dc35a534d84460d42817d34d205e0d4a7bec6fb1ef948561ca9214a7f721dc35b53f783620b6a9fac4ab086615da9f7c08501491f8618887e111394fb697d808304c536c66768e4d02fe36c27bec6850c123df43055317a62e18229f5d39f275a0f92814c01d20514fa65478a7327cf1c1429c8724a7cb18d40d8860aa7c7011c1fc802490cb21944404f09a1d20a4a77fcf091a92133c77f53e184c24f1414953df895615da9e8c261278a47c29e7d3dd0c124f2e20f93b0a7931b841a2858e8c4b19cc21d8441087e4f1c1f293610c2118563128614a78f0a5483c829c8c4b4d84312860aa77f3f447fa85329fdf1bcc34193ad1fb220c47f753bb85864a9c1aa53b781120a4a9d9c6450c154ec69ac86450c1145a69b091691fdd4eb69cf8073084a) (ReplayFast.packedGroup 6 0x185436d86e10c4a168c2bf9469110f4f74a78931a8c5f40d425585770cae4e9230ac1fd0ee60da418584cb088a119434186f326ba4e7c9d68737069a400410886250b4645149ee857f0dc60e2c30a9213118222fc3ea862f110e2a82317c8370fca1c1c374831b056a49f418887270c6a047429a862f0a561c6a443cae1234a2cba312c1fd06d21bcca4f888714ea12ac31248878716484a312c15b29bd1116379836926ba1a0c9d684650e6e088c82f8f69058a11142d1862508b31a9c7f79169276601ac78444458d061bcc9cf93ad08b619cc3538fef22d24edc5ea430b87161dcc0fe8369235e11648ab82bd0dee0d3c8008fd504520c2c44384ab02b61c1c3748f6b057a0d3c0ad94ab0e561c1c4a386932426223c46088bf117a2c3c4368837206a3d4c2bb87190cae2c64449861905fe50f2185c4cb03fa455c15e834f1faa08448d7872b0e0e1cdc2d18eb30b024bb437181b106161b242548445086a1a845bd88c10f9a21dc33c887d085e2afc4d7c6790542507412044458e0e2bec5d08b7b0e3223045d6886d29dd0c2e0fe91af22ae3f54108866509960af41a793811d660e2c97685d906161cac38387370dd210d43508b7b117e20f444991f7088a0a8456d871122722b32222c64929ba304c08283af1f8d0c2e395870703fa1ba426586cd0d96290418584350d422dec46088bf10ee204433c887d088e111426986b30d6e14e431a8637054218249ee93168617318c18582ff1892442c63648878dee52ac383859d135e2c5456a83890d422dec33d82a1118222fc3ea8877106e221c35a81d103ae18d45ed8f7d0c5a03cc38c946f179d46ae1af8f7718524c0285dcbd528a200927b5d4df16f53ace1628169069d2f563429473276650cc02e8024970f132c2b1904d23562f525c1d22511612df62b5852e967744e459d4b7b8712489a17ec2a7217507f617e876d03f92ad618d93fe83fb07f4542432f8c124f7489741fd943607f41bf9213117a0cbc81a8a751fc22942496c4ab05721cbca814929a9a6484a197c32f14351c4625f91d88d3310ec2ce949f0da61622197c1fd06fe1c0417e86e909960cbc18d84ad06ae0d643798683293e274c90992b1168622fc31a8637106e18243058a7f27ce4f742ec863114d512b618d837f05721c043979493240e4c92197ca0505fa1bcc2658371293e0cbc256854b9ef250648e081cd1ed60074035820d297912b60fe837f242622fc41b88c110ee21b415c87010e5e1ba45bd8adb125a24a455a85f30d3250f4388863729b6493c18f831d095a185c35a87210d66152c067848b08c24f5a197c2fd06e21bcca4f868309962df47bc9419039a2d0c97d93dd0042008c335935b0db64bdc8f3832f02292df617e83710de6527c4e98b7b83fa08541bf86932426536c3fc88c1104a21dc5208a5120c210bc2458b75847211425a1c2a727a12c7e1bf82b90b1e056ca79901495e31a4c3fc497d895612a45e7497b803e05b20fec2fd0eda07f240ec48b16e90c0631b8707200a20dc30c83030e4507f65a18b8707162e1c3958b430e0e25f44bd82fd0dd2484c34988c1117e22f44368877106e07f427f8301170617cc31b943d0c32225493e8721063e0c7417f8b1f274a224c1b88b7d095a11942ce8b730cf21ad4359848b103a204c9eb4301a42622f481a8301290107f641b8b430e0e0bf437484cb0ac62dec254853927ce53d47d28c2f062e0bfc1598635290a3acc37b83710d06470430584d7020a07f2180d213117e20f45a1870705fa44e45bd84bf06022dd457880b129fa2dcc217848b0eb953f63418b75016210ec2ce858f2a0e33d2180c6a7118221dc4178693097e1c645ba830116e6122c33c9141885e1acc8a0847c86031a0c379873108761674339858f044a50da17ec30105fa0df450d54e7a9ce44ee2f98a7ea1371c04618c6771fe22fde4558f5720c90bf61808b8518620bf45be8b430e0e1ca4a7e950085fb1ccc5a187070e521ba4265909b0ac62dec254853922761c5408f91cb107620e444e93e706360bf458f889117ee4e7637d92d1025946e69ce883ea13752a47098af10d4a2e0c33b86371fe24c4483f4c31970e2d0c1c5830097a750f4181861890d312fc2c891b901ed0c061808c310dd221a43b9909b17a6286c39782b929cf29ac53f8637249d426e25f94a91c2616cc334859102b6286ca738be3163618dc43f909b20fd539e7f988ab1f3221fc4f651b9887616aa434c7731f3616cc50d84cb0ac61cbca738a6a86032e14434913b10d22dec5c286e906021a9438a91b91fe50c0626588690ac62e145bd8b430e522e1c1808b7490d32d0c3838b8518621ba4a858b830ee652a47098ff315e21a3c459863703ae21a2a85c7730b663e6a89dc67716f61ba45c186371f4a141e89d889e860314e42548707219222fc41e883729ea0c04283550986be44d2a83d25f0f0e11d2a82c69318c953d637494f4a17708649754bd38996158c2f98c2f0a722f4a618d0bb0dd2132c2d28c312a0a29d42558a1b0e0e224c4588ff315055416a7e8a1aaa073e4ca4e88bf0c9e224aa80c4ab0dd22e1433b94ff9fe2474e45888ab112641648e9521b842a0d7490d9083066d53f637482b9170a53ee33b8ff111564164a4054f9a70a0464162834e86030c049f354f78e5e0854a07c42f281d))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba459785df1676282c18d82b524fa0c44a008b41823a2cfe38c852c96771cd415e91af0df610d438894ef15112cbe2d6890f121640bc0b492ab148e12fc801932314ae10b4161848b1ed21d74058843496371ba4a824b15962a0e2c51b4b19a66a22aa58aca370dd2541451a48958c6e2252587c3d908dd2b8600b8a1a95b71ba4a324acd8636482a443c6472269141625585048acb22ac32a8f991ff9005e443801715b6221c542876d0dd2005c1bc8707159a29d42558867159a15945c24adb87222a12566cadb0eda2b3256dc01715b60e443b94adb802e2b341c9837907360e843b487630e6a2a0c51788fd11f627b415c8677243652fc4e98a05039a4bac948821f04361bec994816d11752b364438a848c4b085c312494791623fca443d0490d06251c824888706d2005c1c787070dd21bcc1cf8acd14ea28142558693056a5272566c01706f2484c37482bd21ee45dc0828a7513da274c2558693054219eca6e4947a0921a0c4a3497d84260a841204947a092221c1b48017071e0de4379949f073e484c46088bf104a20dc566801706f2484c4608877104a0af487b89ed1482274c34994db128e5382443d0490d0625f44434ad5839a3de423580ae92fb412400b839b12f92b363748a05148249f4379894692fb1bcc4be4ab58d4e4c7a4bed49f12f92a8638c832e92fb005c1bc8a410d26484c33c88c1104a21dc4a386b312bb122c52849478cf218d4528860909160f1c26648878e0e1ba451794eb14e9219e15c872d29d11fbe07d812c8c4b1fbc19b458586ba52ca2b2c6e929f5141692886490c9e4b947f844d182b621fa264d139107a52ea185c693182109e63528715283d09961b48464802f005c50d41fd8dd250a200bc30b0eda2a0c265830b0eda005c2d28278802f0c2c1328f9b03fa1ca400b836706ca0d5c37494cb116622c4436883709922d042688637295251d2264c31b22764c9213cc6e9002e07f41b28367299622cc43688b1061609947cd872909920d5c1d3827909a32d04a778ae089930c2c35481fd0446005c1b2835707520e9c14a827903a218645a0426583fa005c185876d04ca132c2d2872906ce0d941ab86e9074e532c4588a0504f31c1c18d8c1c84cb0c2c0fe801706ce0d9413285b30dd2532c458883d106e51b418d94c484cb0c2c0fe85b3002e0d9c1b28584802f0c2c3b68a8304ca0c2c0fe80170ffe1b6c16291571f1e08742648f9b0ed6197c347816f04f2020c13044c984ca07f418580170ffe0b147c7816f01221d940fe900b002d131e354908884f31ba414f94c3203e0c6ca464265861607f400b87ff0db6455c1328f9b23d21ba421a8a05156a29fa132c1fd0616005c7c785870eca402a00bc1fd06161db438386e90996005c13285a515061ca4a6588ab04f225f4268850502b60d3c15991d284f31ba400b81fd06161db41328a83299622ac82c88b1106e22cc43b935d0cee1894264815b06a20d3c332866b04521b5416284c70d2e09e49d994c3230a0c6c2b28b4084f31c5ca3e82791325132618586250dd21db41328a83299622ac82c88b30faa1322312c1fd06161db400b84cb04ca1694541905f02b61892282d05923d513463948b3f23562b52264d1eb098e2b545dd821305424712132c30b0eda132c13285ab29aa2a0c43381fd06161db400b8265099616ac54194d528f61b6c282830a84cb07f400b84c906161db413284d1110e219e00b830b0dd2532c45988b10faa20dc2c294c506362b845508b41070e51122c2c7150a0913460fe8eb326a6005c9ae830b1c2619ac352834d0daa2f52132c43b03fa0c2c342948e802f07f4185876d0e0e1ba426591af057a3f541a7866502b6005c13286fb088a251c0e5886722ee0c5c2c2889f175e13445ee45858dd2132c39194c50c6a1c54197426583fa0af41a78fd50cd60c2c3b684cb002e16ac33894870b0a1d84a24401783fa0af41a7815b1faa08a43388665235e0c2c3b686e9099609942d286fb295611140e5886722ee0c5c4a380170e2a531444f84d117c64ffc58d44d18efa458c8e88ad4802f1cdc26880fd002d251e39b871701fa49aa132c1fd1faa19ac15e834f235e0c2c3b68e1304ca221e4438b1a84cb0c2c0fe8fd50cd6384c15e834f235e1ba426582651f361dac36884450396219c8bb83170cee141ca62426583fa0af41a7830b1faa19ac7098665235e4d742bf9057225a3a6c5358a7f04ca2942312c6e90e5219dc7f888b1115641648f58b3f15aa0c6c8d5835f0d924c92264c68526ba0d441a7866b04521b5436d82c50c49005e264801707b24af47be846f08524ec2447c20b1f99221e185876d070e2e1a185c30b1509219e0798fa110ce04541da862f80d20ac2222c2bd05f203cc976430b861607f43b9836926ba1c1c39b86e909961114345821d0ffe3e3c9cb927b05661b6c37082c50ea218bc2d193530afe160c1c58693202622fc41e8837110e0c6c93e943d0c6a0cbc53f48878996257459d8025265a0f141ea88868c5f056ca4f93050e0e1ba445e862f14e918568c283b4888b07f43b9830b09960da4395935d0de61a0c9d6939f088a18541a8834f0cd608a415986db0dc20b1431293dd26b64ecc03781250ad614bca734625a8e650cc85d461583fa1dcc1b4830b0996111434186f326ba4e7c1e38465275a) (ReplayFast.packedGroup 6 0x291c0d8867908660b6c16b813d020e0cd47cb87970bea464a090c2f505b204844f984ad05fa282a256c2b906fe484c45e8f71067e196409089f3117e20dc3f287070e5e0c6c375927d24020c3c55a8635095e074458d8a7087bb1bf427984f707ba12b23f0c37f179e163c1bf9213117a3dc417a82b913b21b3e10a88a08b1f0dfc5e787e106161b3c1bf82f505b21ff490988c102b6163c43b86931ef647045d586350cf21acc2458bbc8b1f12e42c990710b1e198c338844125f91ff63f0830b0d9e0ae41bf9213117a3dc419f864d04220484460887705ea0b6417e8b051ef64bac57f829f20c11f86185837f242622f47b888c110ee209417a870714f6276425c8593042a295c58f843b16811b3e17a86cf0fc21bac1bf9213117e0ae4383831b106e1f7c93e87250c6a14d453d84b90b261be434384f70c1604149fb47e185ea282a367c37f242622f47b88b7713b10c2e1bf830b0fc22f3c17a86cf0dd22992367c2f517920b241168a6506fe484c45e869305ea1c1c15c84ab274a1b3c486890906c619642fa85f70ffa226c0b2816300152f2650586eb0e0e53ac53247e186fe0bd416c83330fc22f245e7c6e72a092f2617a8a6486170bd416c870706660c2c37494eb0fc10c2e1bf8a650dce4ae41854bbb8162047c64b4bafa1ba43925c3c6e3166303f41634b2f8c6a2a845ce4ad595422f22496c66908ed1bde39786a1042e21f217ac2f506fe484c45e8f71206a46d22b7c493212a1aca2b2c6eb24f90bd61bf9213118221dc412869305b215943b886f51db20bd453a8a3f0cf2124c35986350d0618241e384cd149d159617a82d906fe1c1c15c8771125a1a4c90988c1117a3dc456a88ed11e2297c59789ff0dee11942d18565158627342b7874f149515be364856f0e5e085433d887c965f0dfc90988bd1ee222fc41b87e5118220bc349870705721cbc18d86eb24fa50f418787250c6a29840e8853d14b618c42b2950314960f9c2b7848f08f92b5649682f514b924b63b882f506fe1c1c3748ae10a8e24b490988c30efe2e145274ac3981e073456a821f26ae0ebc59742f585b20bd451dc59b08c90bd63b882d905ea24a41bf921311861dfc46088770d261bcc3418a5f147619e424986b30b8618d431b853d14c22a8452d49298de6527a17ac77115c2151c37482d906fe1c1c4948ac30dee527c3419213117e20dc26d87270e42041418b86350c6e0bd48e086db065e2752561c77115c2151c37482d906fe1c1c3798683293e484c46088bf104a20dc3938721063618d430483c713f627f433c8ac29643124c5904ac38926133254ec8c30efe4b5a494c77115c2151c37482d906fe1c1c49486f7293e1a0c54e9213117e20dc26d87270e42041418b86350c6e0bd436d832f14a524a63b88ae10a8e0dfc49489fd153b0dfc82988c30efe2e12462c69f25b91e7e21184fa8e9f52545c04565867e195432d88c4895b044403a42d996620d5c1bf82b90e0e524c41b87e50fbe15943a784ad15860c6c375927d05b20b5c188830f03e22a743cf8106953b068454e44fd8a7a170a19dc33b1ee613f2561c37f15861a7c80988bd1ee22e1c5054b3186ae2bc2561cb3106de2b0a5c3c3571d9a2e1a5d0c71905f52e1e1b789d896570bec27c45658e0e1b9c2b247b983421ee40dd4a9d8f8206e23a7c35706e60dc43a786eb16551d3e1b8837306ae0dfc15c8707292620dc3ef86cf094e2a7437a8b2b063649f416c82d70e4a18d408281b10a6a13dc3a78fe896572bc44e14a9d86ae0dc41b984ad153a0d5c1bf82b90e0e524c41b87df063649f416b86350362403a54ecb2b170e2a725c5c6c90aed221e2cb859b1669215e42b8576895b1d4c25688870ee52e1e10a869f0ff112b6443801706ae0dcc1b884ad0a8e0dfc90988bd11863dc43bf8ecd15362e1624785c295e308545784b818d3e404a443c3570ee2221c1b787070dd2159434987f9042a2762443c70706ae1ba42b284ad1415159615c837f0c8e1cf42b2888696371c64353862c956b5004958460180d61802122c245049a19ca3f0c7530fc22ad458d8a7a956b2b843a987e1156a132458d8a70956b0dfc58d8ab514ad2dde1bf928114152ad69559213148e19e44608877105e1a4c3a9848b085e1acc23e86350c6e0f9c5bb8397156a2a225bbc5ad1e4a178c5bac5ad1e552d0652389d90cf2122c217906116ea3b3258dc37f16352cbe2ff90f682431a8409044c9871613223f0c7e1165e0e2c5a04b2f8fc22cbc5a0cb8117161ba433b8ff111564164a2b4b2f8dd2484c45e90352a0a2dfc7f08b76962b0a849044b0f8d0a40b458780248fc32c543f08b2f07162a443748677170a3fc445888370dd2283418d93e8965f1f841c58a9115c216b425f83791d664d4c9ae86e90cee244c48b8ff126460e1c45885df086a0c04880945515151f865708b2f16822a443f08b858cee1ba47f888b1106e204415e86e914e64fa40fe8b7b862e04147e347e18e0e1ba45398a0d023e0c6c15a87e127d12d065708b2f15222b842d686e90cee2d047f8481f843a207a5a0c8b1106e1f94459886d097e1c1c3748b7b141a0c6c15a943d0e4a0c44545853516812dee39a82bd235e1bec21a871129de2a2a59dc6fb22ed2cbe5978b1b099229c2597cb1b0b5a12fc90988bf106e1f94460886d0e0e)) (q (ReplayFast.packedGroup 6 0x495498250ad945a005c50c4a9d953a4c1284ac393295142269838cfca0c319f436286bb21ae42aa82bc85d10b640d47ab90ab0d8a4052811c6ef2199404621493d4a013126c79f5001891e19dc2e188ad1fe13ff625c85930b1122461b9933c8de30ad437888909fdf401c88f4fe9887652b27dcd23d2045121641784848f7b07ac3de4f978b264f042f88f55829a3eea7a6c2c506a9318e7d4860a987b43944448fcf1fb530ee3c6816e985f14f48654c1b91664382609c0db08f1300e3488616975f12bc83a4bab80fa0f8c9774ba590ee1fd25a0c0e9255d2cb6219887c86770e1419d47b983d61ee2561c68528652a6e11393ba91e7016c92248899e9a219e37c8bae85fb0dbc17e47118e6a1c4230dc7090c35192639891ee85971bac165432d865a192241dc23705ad1ae633c8493104a21dca2582390d71208e3458f548c571c54315464984120bc22a5c67f0b09134e3b48dce89a318d467e41ab80e23e5a00bc8230c92134c25484d103561ba42a5876f002e151c33b8ff1116a1dfc2e1848f1659208e32484d30d921ba4397831b06b651322a5c4d10ede005c324873909961ba40d584d30952158c2a3854b0b5623cc47a86770b0a273c37d874986de2b0a2a5c54b1e8519260d584d3095213443b68a708a971da41be8f2689a713440d586e90e0e0ae42a584d31536005c2a38b41104617cc3248ff1116220f441b90190c6a28043a48a0689a71ba438382b90a961ce40d584cb1536005c2b185471046192461d8ff10b5622c4408883709a640641e3863523ad208e374872f1755152e26881ab0996152c54d80170ac6151c41188668a9713440d586e909961c1c15c872f112220ec54d80170ac6151c2a591cb0eda22222a5c70709a21cbc15c86e9112220ec0d58a9b002e472c3b6872f0a8e152a54dc76f09a1251e065944091131c1c15c872f167a0c6c392889f1122306c1cf886786fa30ba411c76918791d2638a91430c55152e37486fb11261e2c42f868525ae2e92268c54b095213423a2c59d0adf1a24233454b8dd21c1c15c872f0a96224c4a388668a97152c00b85470356132c2b181210e0e192432b864f18761dcc3a4874511122f3c41188850ade2922444c1ab0996152c2b180170a8e1dcc61d865709a20484383859d179e21444448a7c952740d4444486782422a442a580170e0e1cbc15c86f30d061e2e2a386e911221e2a2a5c1ab0242152c2548a728a971ba4090870705721cbc6318ff31162204441b8893287e134429c93e71f4a134c18f831d0822219c2df85e30bbe179c61a854b1801219ea1f85bf187617a42f68c371806152e0668915214113460d5812114e50fde1be833e8357152c43385b30e2e45b460984bf0e6a1ba4265870705723ee400b8547168213443528f9b07360e7c1bc921b0cee4b4c45988b1105e1f9441b90190c6a18b431581d10bb20fdc18a811d0a5a15ac037815103be0bc40d5901127ba18343438a991536466c54944d198263ee400b854b10ce16cc38b916d0e72132c383867725a622c445588371f32406431b886909a227ba7dcc76f0a953df6341947298931dbc5704c1390ce152c2d9871722da1dbc3b680170a8e152c38b89f306f6085c6088a8914ae1a946094c1d80da4592233c37108cd152e37481210e0e0ae42a580170a8e0df46248a910cee2d0490d92d3141a30744ed4c4986fa219c09087070572151c2658f7d097e16747c3815b14b2123c2e1885d08ca3dc486d454b90ce0484955837d0a9631227cbc069093d152e09087070572292437490e111563e6445888370e5e486c4ed854b141a0c6c1ad945b2649152e34386e909960dbc2a54f7d949219e424986f30d062ddc5458aa10c6a406445288771ed733f452c4b778d2218dc5bb4bbd90ba170a433c867177a1dbc00b837d0a8e1ba438382b90eda29ec90d8677168227447f88c1d1405219e25586e90e0e219a5decbbd024229f267ec695091e1aca5decbbd18c61dcc00b8707024212ac5e7885118db3f8452c4c63824231263b88a90983b47044588635106e40623ebc6a50c5a18ac0e883e704fe120c84887d698271a5c24780b11826170c0e888610c6620bc9184c138162170c13f87d110b53046383863729de445c80c4c0f8e661c5c371853317bb3f445edc14b17ab4b440924bcf8d061bcc2a386e9102220dc5824bc9878e18d48764bbd8dd21c1c255872f05722ef432494fe977b12ac5d5c893128d2dde67e901896831c1c18d835b248e1c92433c37d10cd2c7e15c90ac8f171e2c44f8835160b518c80c4aff8cf2418243dc87b156b198c7aa454b839a47047bc92fb0a964a2c31a93dd0cd60864391935b062e4bda44dc21b03bd1ff637c936a8fc3124c8044797891e1ada3bdc2a10dfb124c33c86b68def1a4c35946598d3e503a2c7c5c30a7a29c2256c7350d4e3ee217ac48f0b8d048609085bf05ea41221b1c6f921be0f8c31a913709e50c2e0ab83b485b30dfca82412185ea1d4c090877282cb124423e4163a3824c2c975412186fe2f3c3f0822d0b1e0c2c1bf921311820bd416c870705722434484812102ca058c2568a0b1ef60bf452389f30cf210cc92d86f706c617d42fb877a895b058c0b28909121a132c1bf9213117e20dc3f287df0e0e0ae418d86eb24fa0c4439286350c761be434390df0c16) (ReplayFast.packedGroup 6 0xa0c0468665036e3ea4126804b015e034404088a8849f0d9c0b6404b849a023412c8c4d045a00f46c9803919420a0c6d082670002012c3ec424d807a364c0db8fa91b1600e465082831b42093411b8fb5189909360db8039194200f46c9828d011a197c6e3892f049a24cc3b587171262148431b8dd2849b00f401f861a836f371c01e8d930c4e374c01c8ca10506368404686b11b96035c20d849f08c63742046c039194200f46c98dc717f2023406b8dcb036e0a241478673217e00120dbc0391942023406b8dcb00d600f46c98dc703ca189c002c0051ba5023601c8ca1007a364c6e38bf9036e0232002c0050d623682046c0b3003a006c045808d1f96513c1fe41b78072328401e8d931b8e2fe41448283051e368433990bf1ba6371c3588dcb0836128c2f18dd08093022c3394005807a364c01c8ca117f2371c314803d1b2600e4650828303fe03541588005075e36aa002c251189a00e4650822d0002012402580050e761e4404b4005807a364c6e3800517f218a4116824f049a36cc6c582cf036d18a6141915d0c520a029bfc06b00de4dfc05142eba4721bec175546d89c213bc3715469a38a2a328d2ca2714664694a3a8a370df627e43728701272e22fc41b946d0e49469651991a523b251a2a3ac6f928e952062d990e4a8eb28a451391a51466476451786e520021db451a51a5a34a51be3b78a36a34b28cc8d294698df228a28d2c6f3146a469451594690e021bec4fc86e50da61b448a68a2d2556289487088b111561f9441b8f57141e0ad418d8565208a1c9431a89e10a6a14b408e831303a22c6c31b8a30a34b51a437d89f90dca1b4c3798a35234a28b48548a2521c222c441b93e728db0c6c5075469a8d228ac2648a0ea8d31c042d68a2d229a51963b88a34a8c71594507513b8b5644ec2d25257829a067a0d0c1a1009e01343e387c110b2076c92b831b0c7d0a1614280b2a803101c83653d981aa50023c7c7830f1e4f62a2fc0eb255d1e8e1079072854b06643d182a4a8bb285c0908a2a9f9b083c7e6545b9412515e4fb812113f1515646f89070242236aa26c5ef289703842514b4182622d02a20c5eb283d50fe1ae873c89b312a426c54358ed216e2a19c5db033d50a6070941f82aa067aa0ec0d9033d50663a685aaa81f154c8ec8556a8030a1488853f78d6a407439f5255a4aa258a8b5c10d007e102c8b553e9941a4f5e548835b146d4f564ed8a3706ba2a429e8c2d324c13a3e16882d31d1d4f0e60e907b884e128a570cae115013d4e37d94ab1ea52f2e5458637151d2b865708bcaa04f19dc81c461ba0f6409c30d53c195c22a024cecae1133923461af88d0a13f1c0437491d9228e427a9dfd1d90e4946de44c886b0af542de441882b0d2a2bfc85b829f236d4eee33e86e70c6e4cbc870532d82e205b425c801b26454c2625f9308a1af1b9c86b4bbd8e2e12fc996448989122ef49dbd0350efa42ac35f90e0a74b05ec2e253978d3e4c0a9abc6a50e2a51429a4c17f1cce11ec736533580664f0a945c68703864a2a996c043008e14ca8bfc6db277d3e5e25c93290b2615647cb917ea653164c9e05327854e097a7cbc55925564da47dd8f970a5601a47e95325860e076a053c047014d2df60928b7ca63f034c98dc60107694c5e1c5838d15d9445e15e9116a6230da4a4f86d506994c2e2df848909363cea61cc82b18723d7a13fcf4b269209fa980d4ad0cd2384a8b2c2b922c91fc605887f0a5ff1a8435d52fd8cfe542297dc3a91fd546ee0599111237522460bd8cf68d171a2c44852f98e16404a7ffc70f1ffd4bce37d873508825172977c6fb0e6a12fc2d9871728bd4bb61508afe88ab22ac3a0444d88aa192c22652598cfa512a835d06b0331480617384fa9173480445546bb91721aec36092588d77404c35d88b8a5af1c3499352ad8d821cf21e0c6330c5a0f04956508b8432422a969c20f06614af637d85d903be080417952b9a58e0d3c1a886d50db60b14332866b04524e7c9ad83bb0049089e161822706a94a4e6758e4b02fe36b2948c3db09f53ffe34d8ffea4fb1d2c8c186b4a46704649c29232a1171aa484551e786d6500c15e91e721ee3dec0a7515ba2b615d293dc7352869493e927873ca4ab1bec019803105ed494637d82bd29564bfa927d0830679491e661818b1afd1ef601e87bca36b1cbc8da5245a03a33f28f6c16123da1b342b951f591061df48cb4577895e05842bb51b582c210dc8da87f510a64a4c8fa52318d2e53827fdc7051ff548960d3822aa4371c0c97c520b9162447a5abc01716ad48261b28352a2371c1488d5207a35e289a572c38b15c948067ab9044a3df17a42f68e6ea28f41648a344a19fc21284a0951d98a8e2b828ebc4332241472e36986d125e547160908a2088df1a3423751b986ba28a276ad1af08693aae7c98a1e99db3b54676826f1d551b1e4f89045143d19563ad90150caa1b1a8dac21728a546ae46091f88eaf1cac34f842f0ead14268dc8508a34b1c2c8a651938d261d6a8bbc2a109313e2624792d3115a3e228b2c11f0fe13f8e7f192d2a2c70e24a824f67a0b23e647b351438dca3fca89dc43b0b2144de33b92d2a26b0e448a5866b0ed5445e1b2834ea203443c88f50dd8b2a3e1a86dc5150ac5435e38186770c6e4d0230cc6770c324c447f850bb8e02))) (q (q (ReplayFast.packedGroup 6 0x33f403e88d6805f00344768081132e26144ca86ef0cee3fc44588837002215944b440118c6a0232006c91311da02040078033006a00344cb893d0dde19f434b876f1326124c87080111166248c43b86b30c6a510a008c00f001a24f434b8081132e19f447686ef0e5201840338443093e00bc01a8065045a084c1af82a10562319c7718c15088e1d0a006c91304d6003c006848b0d2a02044a6867d11da004403291e1116621dc3598635119909ae007800d09161a544a48081001e25349dd894a801b35e433c88ed0e521bbc7f8848b0cf21a8c217806100ce110c24f8913001a003c059801100ca22cc455882f10ee1adc359863504d611fc5f683e729a218ac13481e119a509ae2458679001e0044032826b04de53440ef8c0a922700c448949258cee52fa48dc37b23f5242e0c1818b1ae523b6007893501022584018896300c20034033876f1b8e256c05984a312a6123c05890cd11da34044ac85b312ad23b601889630ede256c04089611b8e257c33b80330a7a3e24865895500fa2542470d10f0ac9235e4ce89b2919b077ca1546b583ae3ffa018c0810062242a316c033006a51cc3078675267d0c0637d8f8a85b30adc92d408d806600d4a1d403180620234180800f0c5a24e416c89368c5b00c435a43018dca2d02018c08d0602003c6e088c9006224d41af86850c5900c604683011b82232401886770d2623344b589550e1a0e2474148cd811a0c0446482a10d2600cc01a86ed0d0a235a316c031001e18b449f892512aa1bbc470462d801e018c030806500ce1bb439f88ab1eae18b446688e18d2600cc01a82a111af407c31a860c8c5b003c48d8918860300bc019821d06ce4d52046c08d071a18b4180896712de526c88f430180620c04a82462d80620c043498c6512d50c0637386ed134502360188693001e24fc376808d18ca24da046c08d1b82003c49a893b006224fc88f88b1106e1bb40088033006a01944a581df126e0c6c180856527ce252431a89410e3218b432f860c811b00c400786b5127624fc49c911f11563d5c04646b580621ad44bc89650dda458a35ac383006223b434986ed18ca235a0dbc3831dfd02367c98936806300c439c9048806300c401780350d6a13d44d380350d6a06dc3498033131e1b9c4c1808c8d6b06dc2cf88e0836f06dc8a181b70d26262435a91d71fe61b9c4d846b5937e438437389aa836f22ac7ab88b310ee19dc3498033006a205c37c94730c6a26fc4c486870d6a250c15081b7124d250e349800f1282475c4a141b7a08a06da48dd04512353bfe10b92fe8d770d7435d4e838dde54226e3c6e70dde257a6e0c03100661bec1b28f8a9b631a4c1c58c648cab3e647ab83850ca936ae6938d570b8235626c5c8c110ee1bda5a0c033006a1a1430849038d261ad2144c03b168106de8648968801f06dc4818b19001d06de6bc81b70cfe473c48141b7851206dc4644289805e00cc6c582891239362e0078903005e00cc0908289123535e6040890a997b133c7994bf985323f7414949bf806200d425b855909f1262601880350972164c27d408d8e0200c401a84f5011a14d44c48fb90e410b5e18d82b505ad26f69cb9007232d26467b68f7f272d2606362906492eb1a7c7a748fb86be4972007c00f11f625d44c88981006200bc01a87730b3e13d44d3c5e908f126060318031005e00d403386f50b4213d427d8479096e4a124bac0811302003c47d89bd137e1b9c4d390e1116220dc5fc870712e92fe64b186fb006200d439087230a6a0c5c27c86e124a9260600788fb137a26fc37389a721c222c441b8980934f00cc01a89838c6a205a4c0c00f11f626f42b28974900b12bc402918e92ef08e47414933a48a3fc2497c53d200123ee1c988fb0b7e24bc0318031006a019c499856912ee12e4a0d4977806200d403185bf00ce15a427a8739006601f42d34933a95212dc019807d11f616fc4978739006200d42d386f909f506de1b381b691f71dbc47d492f8eda242a495d0810cb647b2490c67d21e923460c28d828fb31b8427d473b8da21b6427d46298dc213e230dcddb197a35e2290c4112499118e0b093750ae5094633b8f88801f003c128800f11da118c4bf896f0ede26cc4ca806300c2019c2df848f0ad6128c1c9837d006200d478e8f21099e3542231c8ed1892003c47684630a42005c04089808a4302044b944638a8e1ba48008969002e25da147c7030c6e4062144c2190d0e4c9a007c00f122509663739342801f096435483950446003c1a883a905120a6212cc6a9072a088c031806100ca019c7cd92fb1f4d003e8d7876d0d520e541118737001e003414483f30532131c3b783a902de018c033856b00ca1aa41448259066200c401a857f0b0e19cc33a88ed1dfe0a3c4b98961063626e2147c6ed006a018403384a3005e11e47f8877d051e248c48f90b712550a3e031806100ca019c4688db08513018400680b484b3018c007800d241e52a40b7425192ea269c4de8017130509368808fa4836f0a9ca12408d806200d42ac84f481031bcc7be4005811a1a14002404b81aa52e2002c0391942371c0028dcb01ae3f4a002c005036e0204626804b011a00e4650803d1b26080c2fd85fd1b82362c2248921046e368406a82b0836f1a1c0464081809600e49cc8ca0809700e4650803d1b26) (ReplayFast.packedGroup 6 0x3d7a2cbc36908ca166c3b6859714cd3dfe1c78b42947740fc0ef49579022136c36284d48b2f16742cb876d14922a14547849323b21db454786830de6255c51185c306361c9c42f495794761db4533876d151e1db47bf877114762b847c486790926255c4ed8a0d15161bcc8d782bd086a1c445118697054229cc35b91391082222a7c4c36b141928ee1b48a3a9eff1db4524836912513df67f285749edb0a849fd88c09ea701c48bc420f8412083c17b479f8f3e13da7a8c55915013cce11b93929137086444d4dc181d64f4232ec5f307d61972326c35b0c99194e34a848f1b81193e329864f29b11e569ed84490f293c8689f8e2a9e3f528c715497386ca25ca78ece2b202a1d6c42a920c9dff00a409c80cb0ef13b9628a936292d31b6c39a89689d07047c82346f18e1a38ac42a872b095615c4329865720261bc445e4e2b9186464a24ec41b093931ce639823b1d25371e4eb8a09250228ca6e2c14306492c162a38b049b83170ca3c86b2965b1cb45964c7981c64dc488984a298ef044c00f81ce815302a40558019240531be013802d18f231bc38f8c769af31a1439b86731f7e08a4561802492fb0e3c1aa42dd8dde0b7233ec67b12f9114e33e84529a6b020c0b641ab835617c2227c027005a10bc33c848b089d338608f90431f45136637684d91022482a229c027005a114a26cc02d0052136216ec02b00520d6c16e436b8d0e08741b59403039a479c9f64cd5a32e41f48cd497d804e00ac4be4cd383ca079c039802307f91a6e38783eb0d3610dc2578fc908f9003600692b8990700349774c65801a4bca053c00d014d30f600693a2982b003499643dd801a0f72605c00d28f92c3e0068b0e97db00348174749801a1d225efc00d26452ef6006902a844300341104b77801a4d9a5a0c00d278d2cde00693e2963f00348194555801a15522ffc00d0bfd1636006858c82e700340b949bf801a418a3ccc00d0f3111c60068470838300340e049b9801a45524dac00d22a526ce00691da8983003426049b1801a439a4d7c00d20dd26ae0069098934f003484949a3801a3d424cec00d2061265e006902c8a63003429848bb801a22ea4cac00d1f790096006802480eb003403a49938e6e1cd40b8498f84c2087c10e816c93171ccca5b4989853649920f0c6a90d4a07824c3c00d084e423a4c2c37d22c9260e2df909e92ff110c985497981aa4c7a4a3c679128d253601f894c9233055448c42eb82a20baa4b9c2bd1ea525be2d68f9692d71b848bf47bd80561ef24b4c6f91879259e37694828c5b1b74316449f8916127a4b2c67f287d258e0a3819e878319a41e046198dd2471a142c6e70c31019637d806485070354142404b8506012a4b0c393211500261c9800885e71bec17942f98df60be2002c03b0009257e2d98bbc8faf1c543eb495b8cb626ba4acc21927bd255e3818b768a0b1bb428249558e5a474a4a9c6eb2505254637d933282cb1a540b246598e561962222c6fb0889253e1c69050898f1cb4a2942ed8e024ac204cc02d05d900be33c9438801308642634007801a10ac106909880031124003879101320004004802e8497092c3d7494d819a50024a5c35f141919363be8f71056e4b7c3268336917322e48704949801a0f8c25e8531205a027c23b483f905e20fa4a2c17b193d250e0c1818b1af9250647588fd0082010c2478dc919fe011c9a480470082010c4a1847b128237124a1c0470082010c6e4894183160e8c33a493f828204fc392493d8876218a49dc041008624e60c18181194124de89b900729490bde37d82f6926b14548c3492782920494095852525a1248e848888a923f108406b84a2923b00348084919a0aa15a2489c15128da0baa3c7c0270f1d23b61db8405079d1e1601380c90f09235e206802d019a04fc3c148cd8e6e0af497448c987d6494a435c06d00d6191240ec7050d2a0fac31b861710d611f23d2c7010e122f7a3a1c6e70dde2cda33acf1f19ea11ec791462d82a21384175460d8d2a21dc417848b228109e641b87e50e0e0c6c2b2830f0c6a09e224fc42f0d2a11f223fc27104de3ad2223cce119aa09b467a436d854e47c41498ecf0f4909ae33d8213054208fa131c00d0dbe424c82e408d826604fc64a40818df60b0417c406789262072032c36d1f15018e1118294806b0e7c3ff4033997638ac1378e2c8063003402190a6805f00b4224840d2239003e32f866b04c50036017803112fe00bc0078031127200d40068f79123a00cc15086970df6183c31a8d790dce407a018c00d006a3de401888c880c32c7c8418f5c8063111c6bc835d00620184441800d0df61a5c150862c80c335e47b8877d163e1cf4373896e8063003437d800f006600d49548b410c1e3de433a893b1232003c31a8031129e018445988770ede251467e893c80c335e41ae800f1eba252a017cdc1001900466418d3504ea34fa006c02f12261dbc00688ed010201844dc898f0dde19dc008808c80c300bc030806712261dbc251800d001e018c019803500ca111c135863508fe24ec4c5848f102e18342b589870d0e4764158891f05423b9223fc447002209aa223c6771af109ae01789130ede0034476826b131633f444288370aca259a135c8ed0dd600bc489876f010202344da8cfd110a20dc2b28972811b00cc7f888b310ee)) (q (ReplayFast.packedGroup 6 0x255480f8a290dda141451690a9255643740968a2b02b6289c80a811f095222fc461883d11261eb491a85d717e9407e4aa82bd0fc228bc37086d50b3e01f41f1920092ab0af451282bd203d1f863f082bd2056283c4978a370e1a0bf44e3867f12a9407e8cb8a3292ab477c51947e1857a40ac507892f146e1d6445e877d118221dc4f086a10cee44dc51489550c6a437c8e08a250fc2271a4aad2312626271c7bd8a24925f0afc16082bd0dc224bc3b78a2f144e1da446f83931466278433b86e71fe2433480088b3145a151c4178bdf1452466c2cc8a24890b075c1f58484925f0af4497876f145d24be15e892f145a25544f082bf203e271c513908b20ea1afc866508b93c2283c429886d238218d483f8a311d3628cc1f386e720b9407e5168a2719a319fc1098729086e1a8c668887d10a622cc83a86bf23a1334636486bd21a1255615e892f145a283c36d86a90ed60acc3b78a2f146619dc38386e71fe2407c4aa84af145524be15e86db144e334435494a90ed628ac2d78a2f14661b9c4974cd1857a289c50788df20560b044f080b119a216bc2d98a2f025a28ac08f8c9721aa123c6da4cd1857e0af47cd8b1f1462079c87d81d719a141f60eb8284a0df4e5c513506b918222fc43b8837262640645128ed91451418e81c8a26a0bb123c34a843708fa41f47f950519442284c50f8a1714361b9c29e90cb21be2842824c41f05f64ec2823ce9b045600741fd49338cee24ca34dca131436285c50c8a1d091e1a6a821c421094940fe39c8772a0671b9c84d493d8b3224f2816d039142540ae815902d070a40c61be8a22a05b40ac8179031205a0df43b68a20a0630df43b78a1aa05f0e041be89dea05b40ac1bc82c90db61aa43b5837d11aa236450f86e7205a285c382853d0dce3fcc45888b5106e1dfc7fd84fd0e4a171431d81fb092e04fc192502d8b6628648668a12a0570af436d8a0f070e0e2c4f08a370ede45b43b68a2f146a28cc373901f145614f48008a26a03f16cc51690cd144d404646f835d121d3f961ae82150cfe4ab419b4fdd8c6e486a7e9c4931f9723047e4c67910ee20942258bc90d653efe39a8715286d3ef64cb8fbe923b054c070891c843308647dac6870ce51aee10a86ba9f2f3e647ab82b906fe4b5a7c5c6fb295d192635386488ff308541ae87f89f1346fc8224f4b81e648aa242c0b10d463d2c13f87e70cb612120d3c1a7039d3dce36a86e109e53d4e044808f05313bce235926c9d2f12ac582c6e9160923460bd88d08c5f01bc31749d593aa27bc58a8a529d17329c6ea817f1abd37de3898a229bd714dc7ca94a496e7006c5b94d19835a078a659ca1114920dfc5124c73823a42c40bc817f196531c66fb8d1905a637aa634c87726252d8e38687090e162d8a571c49315c5253e50689fd129e2772630c0d500e92f1e517816114e92dce00c82c696e3283c5adc2b50e1a5272584cf732325080e022820300e92afe0178abe92ef3e548c9423598e225dc11a823b18d125de4bb8c6095bb354c7898e9318e62b72581c48b16052b1e5ad8bc7158e51145844b33a50e15d4599495d92ba29025a2c1fb027e41ac19546cf85721b3a579c38913c12b8e2458abe95bb0b544e142b180da01cc158406780ce2dcc2478b70956f0e2c1c68adc95630e041c68b44955b2bcc1c58ae2861f1c34187457b955a2adc2bd8ab09aaf04ec0a18d589a9735bc0bf8cb485170a2c860867298333a2c77982d31a952e2e375831b234e4e5a570c4bf131522b60fb90a090bf10fc63247d38b8e22b43a046178e2e45b2280c705200a20dc8fb86170a021c82139c2730f171db451142738ee209ca2cbc41f0c8909ce3b6859714921db47cb8273235e0dac542843513b6124c33c86970542084c35b8883206a3e2232bc6e9277d09ce3b682731419165e1b48ed90eda2b847cb8273151e1c1c50691af06d6299c21a89db095647641c386970542084c5e787d310a2217c13d93a523d509ce3b683690ee209cc76c8f970e5a288c15a8ae10d061bcc5478a670e0e12ac5e7865684e71db47dc8a230eda165c3b88273073e3df418d849b0b723c1232bc6570f152af610e8f8c84e70da437987710d06165c3b6935d1f163b647dc8abd053e0ebc5c58b431476355c7be8a7d1446292421a872d08660c6c33c86971d463be460c86b704e64de26abd2a300be3d4a5c5c36926ba1a0c37982c9275a3e2c55e88310ee23b64951939f08ca13c42cb876d0b723df456ccf171aae0b5474b4abd8d060da47c58ed926ba1bcc3b882c90b2e1db456c821d044608a49cf83db157a0d3c1628b8a957b1bcc164935d0d064e7c1e3815b1efa2af256cc68306d23e2c76c935d0de61dc416485970eda0d341a882c51f6a3e349cf83db15b23df6542849314912b669ae8ad91717245c0124ad98de60b249ae8683273e0f1c9d6815b0e6202243c6916905262af655e8a7d149210d42198b8a957b2b6455e867908663df42254fb98eda2a3a7dad26d27e64c6a7a9cf530f324a8c1f090ec9f171db47c58a8e9f4f0c6c38387249f47187c9e54f978b2e3e4e3b68a7c9f17165c3b68a7d0ee21db457086f30d06299c8ec8a2309561cb415a831b0e0e1e2c39386578cae535a5c5c67b0e5a084c34b82a10d6e220c81a8b8b1ebd3e26219872d09261adc85588830d92) (q (ReplayFast.packedGroup 6 0x4c4c4408f570eb50efe34980210d061bcc550863506f20efc0ad834912c61c445c78af91566414c1508614877f4f043798683258e4e7c1e3875b1182230c41287d50efe168c51c40218d061bcc55086350e6e1c641bc846526621a4c80988c1117e1f5443b88370af64b1c9cf93eb27ba0efc01086e312d616e44439313155e2e3458a8af68af70de43499013118221dc38c873702b60d2438886e3094e297c790931317310c7e22c8379077a05941b484650ee21a0c3b682730e6e15ec1a4834b0e3a1a4c998901311821f5445e9035117e1f940ad831f0b06255635586728f4b2b2c5af8b0d288a2f3238ec15b0d261bcc4b1871d0faa230480986ff24f61e9238ec15b2782258c34986f30e3a49ec37f9013118222fc3e68877106e25544979313092618d47e4900f036210d44ad89d6925f24bc9e0495592aa195c14789d596520c6c5a6495595722ec45a7944515f91c769e089550e39258e2558f2092ab4f0478f88e3125f476454e48e396d2511c58b471d95f22ea45a58c11174d0c7e5638b330aea15cc21986cd173e2bdc5a3831f173915ee379836902ca1a0c9e783bd04e61a4c22c83790ee24b1c9cf93ad27d64ecc1e39145004201bc5be86ff2026230446188250faa21b43bf88e306f215ec2d1843513aa29546088a128b4700bc5c291d915722c5457e457b8af600bc4f38b9f168e53bc5ce457b976a2d445db94ef160111660b286f306d21dc4341935d273e4eb49ee914508b200341a793b30db601ac03785510ad615ec4b1852e8af70da434186f326ba116400693b30aa21dc41de8165273e0f1c23285a304e62d8c0ca86930eaa230445f88c3104a21b443b88370efe15ec38e88e3a7822e6c0178bb28e3b2d8c349875511861dfc2e285c711a24b7429e871f0e3a2c1c5ac93ff17892346249848f172915ee5b1857b110e171498988d1172a19ec67e48d1a03214f45cb488795024f04443856516b915ee2bd9313157d11660b2836908ca1dc422c85a28c934c5c55b86eb217518b68c99305262d185646088bd10ee40d4481864b0cf619e42ba8ab28aa34e841da8831041a182a22cc36908ca4e049ae8165077a1dc4139857f29f2126c34186f3273e11642a8900f039e4e8430a45518c6a180c232855115024f045ae888712a62c2a2a8c62d0aa24c5c56e462d956e2b722a8c6930dd642ec18b831b076a065411a92dd154d116634186f31062182c31a8add262e2adc37590bb15b20c6c4ae849314210ef60b283690d061cdc1c78223269a4d7422c8b43077911661b4838f26ba4d3411184650de61a0c39b8551273e4eb422d84588aa30da47b482c50dc20e3c9ae934d08ca1bcc34182a706da2af4020808908d6117401290ed0c9241242a643bd8de61a0c9cf93ad27d60ef422cc4590ce512d614f809515790c7e18d81d7061d00361a78351001a1b6c3359450801b417c7c7800c85b70c7c18881370e4905961b48ed908ca166c3b88273059a059450f8a81148a124c34984331f96412a0b2c77106d211942cd82cd1db209cc0b289fb0c5a28120b2c2730d261c043b8836908ca166c1668ed909961bcc37588d111c6284452082b506364c0c5ad90bb118222fc25784b50c6a18dc31d863d105e1f7c41b8a3d201e290c39281b10e3244bc2a882db07ce28e4957843702c9234613986930ee20da4232859b059a3b64219862d11a2484c460895d1f9123463b88a1b071609ca316c4330d263f4c98142cd8eda29e453e8a19066629d41b4892f118222fc4368811106e234450186fb235e2784a778a77059a29a429e868308ca2a7456d8a3f0b422972166c333235e278415e86fb0e6e23dc4669251177a1c6452e839f01fa05bc37191d9167602243168a4f0b720b32497d397149d234618d870d14ea159432b863514ba1be4341860921be0f1c51f84930cf2293c2668fe7272d224e6b28ddb02fe32aa445c88b031205f40c38c8e9117186c0bd8179192d1f8635c88d102f2328235ccde711a2331a24fc0171495072e0e6849f05c60cbc397902b057e0acc34986b9118222f441288771ee2222c4e28a1f042a19ec19b8683039611943b88a1b0fc2224c508488b865e127c09086b9117a3dc44608877104a1a4c0e682bf13ae19ec766877115021a0c0e5888b148a224e24993130d6e18d411c88930fb5222e1718465065e127c09086b9117a40d43a285a114f2298c3c5cfe114a91ae624f832f2056484c755449f8f163ee4341832f002e0b9c171902b0dc20acc36a87510ee21db45428a670b424cf45248f7d14fa19e421981cd13b6127c44584f90a6a1ae44408f6a8d7308545428f99066e1ae443085c2911719e41e3844b104e222c7b5449f839a072c2198679057e1b6c36a863517961f6c89783c714b20f9c2259221093d224e1e3844c8fc31c042d0859d142a286437487598956193ca4e432f857a224c5178a0f14661c1c3f08a3520561b541b8876d146e1d6445f8811106e1a0c19787451db228b474b8a28865f0af45198a0f0e0e1f8451a8371112628bc81586db0eda28dc3ac906b0c6a47044e3867b21da0f1c23286830c6e28c446088250daa289419784930896166c2198a2c91270af4a3287e1857a283c4978a370e1a40ac3f088ab1eae404c34f8a268fc30af43f08a2f141e24bc51b870d0e5240ac16086e10566) (ReplayFast.packedGroup 6 0x9cc3b8846502ca0ef4010859d046a18b445e9035063e01741d0835102b60b348f58a4b26e60b3218fc3690eda1dc423280210b3a16e202ec1650ee211341398369077a0c7c31688c30efe22f481a88bf106e23043ea84650042059411a859d0ee20d2c1f3805d0db61bfc38c8517069a0d4c1bc83a302b614942358abd094e0fb492191eb0c6e1e92292c6f30d064f2c87644a7957a0fb48f58a6087db2b1c471901923b219242e1405d86961bcc02e831f06d21194010859d25661a0c1f689b30dc20b144d38d790a4a14b40928071094d1496010805d134e0da4232859d25661bcc1628d79063e05943b88683083a15ac253c06f094e2af4235809f166e4ec2253d3b3039e187c30543ed84e60da41de86f3063e18b445e903508ca00840b2859d25661dc4341873702b603f40b78083157a4eb425386e1069214949c3852d07da0ed2292c1250292051c1da44a78e6e129a1a5c235063e0da41478353069609cc1b483bd0de60c7c31688bd206a1194010859d0ee21cdc0ad80fd12d6129e37184a70ae60b321a5c235063e0da423280210b3a4acc1de86f30d061db439b871906964ecc55e86ab25910d2e9ac845b12a908d6379805d063e0da423280210b3a4acc22183bd02ca1dc434182730e6e19ac3388229043a35e4260939f275a0b14371845f08d61bfc38c93b300de46142b5811b0aa20de41d0834b02062ddc2928235089b4f0452f4235a74207a411a82090c82355c2268f450ef63d02226c6930c9225dc91d8c7b1c2e3cd420b80c5007e1e3a11ad015117a40d445f8837118221b43ea860b046a18d422685a3152a2b2ca778ac88b4740644718fe1158111365528aa71fc22aaa18fc36908ca00840b2844d270a16743b687710b6e158c02e92b3077a1bcc34182730c5a22fc46187e5106e1dfc18f85a30c2a4e7c235871d110e20c43058add0c6a4c5c55b87012032159450a4887876a06548c285c5039e08d4562471d86d21194010859d25661a0c379805d02ca1dc42b1844d270a168c30a939f08d6117c22d8273077a1db431688bf0fca0c7c82685b70e6e0de41d183a10696056433986ab21f60394a6086430e3a19247a2877b8b8239ea38ec97718f63c5c7748239158919263588eef0b8238ea320cec71e0a1ac47864615a09a0da4232859d20524acc379876d0e6e08748ee81c90c2a1ffc1d183a102b22af423580a1013e43b403a80250c821c6c07e461586d211942ce86f30d060b144d3816f01062af41d98159135e0f7c889879908e5168e1b484650042059422693850b3a1db43b885b725660ef4379868304e60c5c1d7839f274218042d187ff157a0b1404f816e8b47073c170860b15ba18d4324444d86d21194010859d0eda1dc42db92b3077a0594379868304e618b445f87e5063e11341cf93a1001a3e3c9d9431fa7822c2c5ae8389063d113631688c30efe22fc41b881114761134096812b00320b14037806906a608740e780a30b4618bc11a45a3958a2e144e5444d8b46113450f870115b63a5c5b0444d8ac611342e4d1d90a6e29ba2d1ca1514c6158c22684b58a7a296a226cdcf1d760c1c785431f95024f04380831e80bb09cc349836908ca00842ce81650ee21db402f8043008e016c857856b00ba00341bc84b5089a4f044cf444d80be016c2b5844d134a26b44b8853709521c2c670444d80861c0480988bf107a11344cc896d133615ee29e918e896b16e4295405d86d21194010859d215e017402f92b30de61a0c9d993b11f1e11ac1d08abc889b47642db92dd1b9e05e470c43bf8956260a147c2c512d5008601083bd02ca1dc4379868304e60efc2bd84b5089a168c13986830de61dc40b283bd077e12d42bd9193117e20dc52287012032195c1478635154227522d1c2730d061bcc3b88165077a00841df84b50af64cc480a844d11822e7c57b8b47164621b44a994ef165d12d654093c1166a2c2c5ae89530c6a18dc56a444d84e611344609192889b09cc3498877089a12d437e43bf877a05943b88273077e15ee98b8459125e0e341c58ae688b30e3457243bf804205943b882730af6025455e829f077e1a4c9989015118222fc43b87e50b460c7c37e84588b472a0437e8b9e877f00841b482730ee205942bd8095157a0e848d083bd055e46ec1d985632782168c1df8a6e8b4747647298cf302fe36da2bdc6f30d0615ec9e085a32426476446088bf0e4e1134408883715b62d2418d8b248b470efc5b28ba320961134460457ba662405446088bf0fca15ec540844d173d15ee18f844d08b311645cb444d90ee209424993131792113222cc53d153a2d1c30a8b22863f2cd45ae8615178500861de81650ee209cc22c837900420c7c54093c1166a2d7438092131786047c18d85c8863f1a4c18f9331202a230445f88770fca15ec2d18b4716462e5c30ac11f1599168e43b86930cf2124c7e486b7085e2c041508ac5153915ee5658b9f0ef62c3218fc693063e0efc5688b6517462c44825867b09263db21dfd4a50e1637ac45f8493107a3a0c5a7431f8d261bcc34187012426476437488c1117e1c9c4ab87cd10ee204441b8bcf15b640643648635201e06c418f8b2515be2a7c33c895b1ec50c7e18d82d1155209ac574402188b20da41de81650ee21db4139831f00424f0434186f3154218d41bc8693077e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2944cd846a96b71dbc03384650d0e1be414d907b075e0e8415682a71f361cec90e8fed07c647040e18803275e2d663cf8ae320a12d1e33191909687197ca6749ad8a622d1a098c9ad02612576399948a8f3f2574249848f1471019e03385d30ed21d843b283ab0f3e2d0c14d8b070c352d3620e840096870d9c3998b43169a1be4343878d1f7d2d3639986f90d0e50c25a1c733243a05c42c38b43048f091c8b8479f80ce174c0a586ad933215a421187fc80cf0dcc033425582a243e2033c76f07363e6c90e806709da1ff2033c76f07363e6c90e806709be1ff2033c76f07560e6c03386f905361ccc3cf856900de052c356824704aa2d343af867316a342f430d4b4da2da2d2e05b861a8d5b3e6c3438fec80cf1dbc1b3839b16961ab43cf80670ad203fc02d8c148d5b12e40b840678ede0dbc1d5839b06ce2d2c7cd921d05361ccc29a879f0dc615a425186ff0ebe01bc0a590df0d0e3fb43c68fa912c202cc55d8f470d621ab40334b4b8da21b4c3b586690b1205c223ac68d08e92d2637c9290968f1be4948802484af095c3154b438df24aea59ace7f1d7e0b4c69e4b338036022c9bd4b2f8df21cec290c4fb097216d212bc5111f35014612b8050817b02f42904b299f361912593c0250a620f12401c14b133215a4039842310062c8e37c93f891a32c8c4688d4d05a63a32592c2d31e052c8e46882d1059e34c2590c677265e46b23d2cedb1c6a05f46f844a79dce129c7808e410f4a3c1a588c13928bd23467438d4705aa3bd2033c0671e8e123c24988d10c6e2e4a033ca8100ce18dc5df848b1759262621590688e771be47cd873b09f61dac25b865f243a18223c7c5e91311012685e8049016904363c7810c95cf06040bf8cf0901b2b244b68ad915ce1e743c9880d110e23b40c081791c052b266918e511c82388c6be8de103ee2b22098c1311a1e04d468e4b0d961a05f40bc8d98961b37bc0c08d5e961700fc01d8dc2960f16d485e93d295df2c9c54ac48f1641297e67f81831e491c7638e8d0c8f4f041c3d38d888f1f032c54a410d952a033c0638c588003132c7e0878f021a1ac472d8c591afa031c000446b88d6297a452c01d2829019e0338b270dd61c84452889f10ee1df49fe825b17c504367248a95021a38b23c7cfc11c7a398c62f8d850f1e00024cdc7e113362bbc3588ae4958f501c6d744979f361be440b8611243a197c8ba446b9c9211ac24b8ac6958b39643588e5094bf39245628e3514be31423bdc77b1c752c0e0ab8b01840e0cc257eccc91b0a062c72c4afb8c2a342a57cc6151a052b8e5718ef91b6a0c1c7584ae395c636941818d8e95c70c141868ea291270c141868ea48c37224c30d4ac192ae348c71a8e7103f22b023ecc6d50fb12aee7378cff02fe372a54ccae50d711abe357806712b60a845718abb297e2a6257bc1791b692bd6158862f0ad12bbe38e8cb695d3061c6ec4ae78f66041c6b44ae59c2e05e46e54adf9ae61ac46c24add9936250c6da4adb819a10548504ad99b8605e4708499f8196267a445cf9b0d52440a30dc61b111632940c58d5c958b2b14691495792ae267a56ac1790302382a152c0cb054926ce38b8f9b136526b609c89ac93670bec299477b93663682235c46b1cca35f4691877b1ce12b2e39983910ec62e1a564c3051b8111ae358846a92af033c4ab40019c92132c1448001026a34742748e448003132c14480010936348c2748e6c821b31447198d731f82043471a4ac78176031c8218c5888d711ac2038e6894bf121c0648a5e958b346c3588d2895833f041448d7c957f01140ff8074957b33940c08c94956f38d46f881791b3528ee51d8def0316357a51dc189030a366205ec04d017a28ea559c39f072617641784aaf85122abc01c8c9a955f00a49c645a383f6168a4eacd6b0302381a4d2cd510302344a4a9c953111627546524795881a1e52098c13b027204c46ba499b93361da44d245b7881a0f3a290cd411dd63b8c76185b71b35043609a8000812f04fc086879d0f262aac04b80791a0633ec64d81fb0a412aae63e8c750b6e312a554c04118c12a9e0f78e288b6f07ec2db48939116224c0c1818119192a861be8aee817b02f40648cde947731146208c6b18ce311c0618a3a892f125c24a849117212a5654a80c5019a319a54acc51019238d205fc0bf15422a52552c9d519812a8606480c3187d2a5662c80bd198102fe06280cd017e310a52fce351c7a35cc51dc415051127564a18e50936705fc67149ad827e04cc68849a58fc23a2a4cfd0971fbe337a4cdc88b1d1526662158568930719dc37393f692ef01ec90c49719a46344c0bf8c8692db348c68b817d1aa1256e57a8b0315f5255e0608cc092ab19149ab807492a7222c657892f82fe35a217ccd191f520be2443cc4b1b123ccc6b447a5805207e4065813922d51e3e06580cf1ce11dee2058288878744b41fd83c309f51c760bf8dd28c9305fc68a46418302328a30ac17f030636f22dbc4110511168e20b93948aa309b41388c808a4b148c0964517876a0e4c3b944a782764b0c086446b9a520a246c243ed883a14640a58568877b16fc1a5c7330e621dca118c40d04610c7e18f834b03f207b4753434b863e3a640f88ec8863f07bc0fd81f71d4108d616882d51d09059694d88ec80bb51a451a402186d2) (ReplayFast.packedGroup 6 0x200a172d35d069e2f7c61d40978002012c27684e10df60bbc172876f243a183a000c78f0a2e012c0288733000244a438a86a5230e0be43b78b870ad2055c7e38b3b05e20afc04b8f9b22da2acc1189047078217f433940978ed216d404b857f20561e7c6da8e51063f05e470242f9874e012c37d8001230e1c54894878f0a2e1ccc3b783a906ca0e6c14d8f9b0b6a12e43718f8b012e13942bf82f9279a007405a861a85f3132c3cf902b101a3b6a04bc5b509724d5c38a86fb07860c6427d862b0bf611aa000c76f0f1e145c02582c909960a6c90e831f094e137417c800102ae0ebc2b484030eda0e7c2d391870f3e025c87490bd0b21025e0868ac11dd22be44b8813903f22aba000c2f909be0c7c90e829b0f1e145c02582c9099601447e391870db645b457a80b7021a1e7c0008ee91e2e37b44b88aab0472025a17cc4df094e48745c3829b0f1e145c02586fb0e661da43b087650b6a15fc2cd879f0fda254c17c80b5016e2d641d78b3289bf129c90e8b870f1e012c3a683a70736461c4458b58894f0c7c02586fb09f61f6425c85b5094e3f1c1cf873a894f0e9c18f804b0df613ec25c9187170e1e3c29a839b11161a6a18fc29b0f1e145c02584e509be108c2b4918700b6055c18f8b3b05e23f1c3cf8b490c0a1b6c160846b22da305405b8a9888d71bec3b285b512ba31949e9431f80962e1c211856902ae222c8c384e5243a2d343c785170592132c1d4839b063e1e7c2358ae3094e2692445cfa91a320bda40bc4ed1336205a401c999009613b437d87330ec2266c307404b8ede012c276805102a22e1c63b8999102d02f61cd80bc8d5f22242da44eb853641ec1a1c3e308f102f67cd809280971dbc14d907b00a22e1c02580bd07c611e427384dd1f6644c403e40bd8ede012c049d21d21bd012e3b7804b073e012c48c80bd01260a6c3c780510eda0e4c1d08391230e02dc1a18ded12e239bc56382d1141627e41ae89c2835b18cc74d81ad1f650d0e357877a80972e1ca0580931f36487448c80bd05361e3c028876d076a2bd47f583430f3e012c8748f171bda26b44b88b6105a218dc50343438296200c2b48423092d02f60498b8705361e3c2658051075613ac272874d0b4e0ddc1cd83a707523e6c90e80bd00864eac61e40bd9f360d0c874888b03ca1e7c21a80bd15c60a844e249ad8e3a2bf2275c29b0756024c3c780510eda0e6c1bb9187068643a43cf8aba868740945a54093970e1e3c02887330ed21d843b680930686139c4bb89190f3e1fb4a05804b876a186c83c804b00362b8c41888d113ed0d0e049876d0ec21da43c780510a6a1e7c275834311a228244fd8a0513fa14845054343970e1ccc89883428a431b9c86544eb82ae26642b484231606205a049c76d0ed22e1c14d878f099601441bb83ab074e0ea404984e512ee089c0e789350c3602d400e93cd0f3e203455b40938536024c8748b06812701443b683770ec21da43998093068a0d0e2758b2e812701443b6837701261be429040938ed2089c3b08733084613ac2b48343058a016c4d685b50882024a4c7c2751d3925de2bf85a68bff17fc7e346ad8ede158a2becb3505aa0b4473e40518ede014222ec15124e90fee15f82f6861701b40348566848b31cc6b6405180a2158a118d12907f618aa043cda102f237d2033cd2518b639147368de51cbe399c09d803f0461014603385df09ca0c2c03385df05360914043805124d9021e03385df09ca021c185c6a516f9021e0338087048a014622e84e709ca1ccc0289166810f091403385df0536029404384dd061616444bb430b848a019c2ef829b014a021c10f87330eca3ed2122c06709ce1ccc35687150afa091418580fd1f360e84343898e86171ab41228f9b0afa019c2ef829b09ca0c2c34683a1168e2e32185c57d00ce1ab42ef82451f3613743b685a707422d1c2c8424580ce1ab42be830b225213742738fb30d4a139439982a7171e09148b34b8fa84e3f0c0d48e9a92ef1db42d3430b8ed215f403385df06161ab22bec0670bbe1ab435284e509ce1ccc1cd8f9b0d0e1844123857d0b6902665c78b91013225dc93840999baa37746eb80991bbd2e4668d8d211a3a026468f4b8f98aa315c6298c51013307dc04c4b8da0f611ca5c3c07325492e1632f866b1f16097a5bed21d0ff91ab603385df16fa01c43564b7d80ce13942738b7284ab09544894b738d0e4ec2172c7330e2a3ecc12ac2e504a92d961068aa896c72814541835b145d2d865468a3306b628225afce791c721ac47364b5d9b0239540c38de496b705f40c08d7088ff11fc22345178bda2462140c13f1fad019e39980670a2e174c3b487610d0e2b2c14086ad02ae05541da4acb8df213b44cd86108503145c3b286870e66174c03382a705020ecc37c87610ed216d459787ed111244b49458acb26b64872565c6870e66182c12285870c350c2e8949299061615a21fdd42b07f6008c0ef469b8f3e2b8c34d45178e66145c27784ed0d0e1ff49ac86110856191438a899b82a203d493f89129137004c0b6451780ce1dbc37c868716b6145c89487150d4a15a41e1916d00de18cc44d85d904b9145e5ad876f00ce119434386f9053641ec2658733243a2d3486f91c10ffa4a2c26f8423253215a40ab814b0a2e0ed43b3876315960e447b786e316e6)) (q (ReplayFast.packedGroup 6 0x55e70781791b7d039643485a480cf0124033869b21be4f0a033c06707da145402480e5096e139c3a68c0f0ee5019e02480e500ce055a0dfc3052185055e25b855b09ce1d343b985a707361c5c2d98257260214cc1fe8305282d039603394190091019e024874d0ee60e6c38b80670a2a052c3b580a325960fb428a850f01ca139c60740e5983a44ec07c82e10106093a051c4e52921019e024874d0ee6028c2d985110a1601243a687730736095c38b83ab0b4a132c27384e9140e019a051c0490e9a1dcc1cd82570e2e055c072850d083a0ff486f80a281cb4e9c07285328147007460e913b01460d9ca0b415780921d343b9871707361dac96584e51366039625f85a4817b2abc60240ab85660cbc8158338812703e4915404980921cd41d583a7073653543b987470e960dcc1b883690126156c2ae8157017a02aca3581bf01ca0224874816d12ae21aa072c94101ca01d4101864305261aac3cf878d02da007c07c8224837f51ac4a0900f0f3e4d840df808921f643a40b68b1b00d6007c9d941bf897e1cd40728075037e089407c851517bd089655d851316623f3a0abc4cb097e1cd49e9858b1f0e19a422085150a263f3c24d94610c36095405a879f00d625b43d291310c0a2b243ce8793110e060418f40bd8e6a13bc9c08fcf261102ae39a899b0a263f3c07e90fc81270c64a6a84bf183a4f0c04990e905c251ac1f280ab10661e3c037861122621c42055d3c30f3e39b452f90db0af9024e60e858b0862436c5a84049844a1c5c39983ab1286012425b855d08c6024c1cd86f911ba281c27d879f0c062f543d283a7017a2b22049c049044a0eac4a1839b131e095c399871708c612dc26585150a22019c37c8a0680cf024c58680ab019607e4358863912da2c2c1448b111ad1012611287170756250c60e87b7085620cc03786450d4a0e6c7cd851100924a9c0b890e9201a4d6a024c42b106601bc3228f9b0a22052c0ab87330e2e0bac024899f0bfa17ec342925f1a5e019c3cf80bc8f6f30741d5894307362d7c4c78af921b6205c874857d953215f2024cc1d0e66436c3b280490c3508964a183ab0ee61d1c3a5837106d20e6c11284b702e20e9c39885b9131e2bec27d860311ba1e7c4968e1702fa3c92112c1710e6230742dc898f085620cc037814b0c8a186c05a80b7044a1edc9674afb89da095438c878e92872bec9e184b715fa1c645818afd0e3212dc3b987470e6209544a14b038e66126c4a1868515952bf6213886b0096129257dd3c321be126a54cca990d62242a57cc17d02f2263c28a8db895eb503472747e182b61f82367c37d0d9d2bbe33d92308fb319dc67e41eb83d6499a2a6c0d90fb113be07f84ee887310e42a6495f92be320a56fc697285d1bce379927c8faf1a8c3eb4ac7803e2dda13fc38704fd2b1634893ba95831c6460547498df61d22110c73504412ace66e8c93030e329a557cc3302fa2ff2485d4a71216324c0c08cb8935b0e144d64aab871a0e145564a9995f62bf2503c30502e1190657e86150c8126b65848338933f14543b4861a93374c2424d499993ae271c09089c4931f3cfc77886b11e8d25c638689f692bb035c83d49578e3203f24a9c533128b10741fe494391ba126a182c73723c90c0e18283031b2124be20a863e91bb1be496a48d59222235409088dc925b39bc7138aee9233515448b4903a02a406c4814817902e3852468c8d1019a032c77448d19c76033c737489b82720422445c67724b90b1e50c81211459072e17881cb1f8d06be9dc82c7035e097240bcdf30d623872406cd4f1a920b3c69947478e8e1dca401d2db0d6d1fb67c7915106a10b961728e768fb34e0c95f47a7913630523c7c42b27611d7e2158fd88e77070c30846398c7618e4543471d8e3a39ea357c48b11a11ab633b8679148d1a6e2ee849a810f021c71d44eb89d62cd2302c1070f4e36922becf23128633fa12fc66b0cbe097c5c293b88193032406780c3188115a61618024890b0e1c24244ef81060d140b644eb8afa34ec1678d2a89c31a3413044df8cbe24b226ec99f12ad0d0e1a184a7894e05ec49744a7995e05e464d41ef83de3aba23fc6a9016d11b6523846b8916295a231c4ef04a9091e1239130888f3a545928d5487873a2c1e0c3c102f605e464943c1997206146b943439afa33040c28de085f312bc23140679c8a38e40fb8066848b0914639894521610bbe23f8447131e3b7a172ce1b02f23742171c2e3226108c66c0818b198902f670a81791b9102ae5ad8e0d02f236f2049c093012f39446be81871bc1024e56f80850d622b140c38de8810b38c40c38dd480a34bc481440018d5a1dbc000404b931201f2000c00100a20a6c05580a3003a006c9e6804b08da021474d805100020a6c04980aa810b1ccc354808480970004028829b01560bbc051843d10c50006177804b0df6000404b82e50bbe13a426e84e5170e02f417c871526ae3ecc7cd916d05820afc1cf8231132e0bc42fe847285f3000417285df012502f600082e50bbe025c05e42ef8bd2498a172c00109d617a41a140978002174c35740018a2e012c399878f000213842748151021e4d8c04b876f0ad2017c17782f90db61d7c3b182e5182a1e7c5728e6e85cb0d3433282e485f300040a8876f1332012c37d8733102d0bbe00081510ede) (ReplayFast.packedGroup 6 0x32ec0c28d7495d305ec0bc8c94910f02442c3816e8c87190c4438ae91aed185667c86151cb10cc6038807306612e7e36a936a910f06040be8d628c87392c6d681791bf104de09b88870c86390a5cec04900012d5e06f925684e309c45ab4b9b8e024c743924b99a6d24e1491c811b00e2228a5cbc4b70da646742954b2b8daa12dc5958fd096b72b5c1508b1691e734fc76082d31d0107be0fd81ee912723cc5ad430391260c0c6d44b95896e14ac369852d174213ca451c4bf0a5614b438c88a291e712dc479452f896e14ba138c26d04e12e4e7548ecb04de33aa325c64b1e312ab61cd8aac97231cdca3f4b8f89860b1408146d38da21b4c2964b7d9ab632f47a14b7996f22df479e84111e591886310886a954319947ec860a8c4f2a84313886a970b2e14735840f1cb52e16209840d1cb92de62098b84826f050409b4b0b96162de25c2c40d082a3cc25c0c5d91d9e40325bec40f082e3cba5bbc0d71f6d2d7e9368b292701118e6ec85c11bf908d611a8d2d059e3512138c271199d06a60d484628d57187c3554b5d896e2caca384b5ba6d24ddc296478988261e22479c11b023248e447945578826155a5acc4b909ed2d5e9af8cda88b713dc22d84f896a3053487c4b4d8d4a1c543064a93979e22fa499c6371265192e78b85c11c9d09667fd8259113e192c5494b4ba60e3fea5a4c63507ce18ac5184b398dce30ba59ac6eb1f4d2cce16588be96630ea476f498f8d1a263c1304af98c6e2be23a7cbd906362d9a362c213086e1cb43a786c50d923d845c0474f886e1cb483a874f10a61b0c7d64b2f8d4e0a62594c2af2635090e33d82a10426090a592c6e70e412c6e7f790c8960f2c1c9cb4b118e02489a585cbc116ae2ee2584d021005d2c1e45e877d243d2bf61e38afc96071b9c45c4afd8c6a1ff2323cf970c8d2bee3738ff28c8f191c22a49498d1a252227acc7709e909e615a827895f353bc4328aee8a0350f417f850095ab1a1456a49b9a29626e4a244af7821e040a56cc8650d650c4ea1581d1062512ee25d917a95ab0f8c37c939e8c1b19e43064ac9836201f2411c37310452aee31b8982956b0f1c0174ab38d52018a558d08d116e4bd2557cefd1b760c1c75b427584e209d474f487b8b3621ea427c59b109d2ab61aa837692f71cd4331866908764fba434c86912f6395a550c41f24e6080a4c4ce451a4a0b4c71240979312025a52fd34d23751fee3fd8de31ca6061c6bf40fd8df203f251dca3b140e061c650496d92da297c7294a998842451252fc96d1bc606246614a3b8312281a434c97b10d1281e67b8e0b030a36ea4fcce1b1ba2061c79549d59e52373c0c38e1893670e1c55846618cc23c9a4cfc681248d266e76b8cef04de3ab24c7c3bd259122464c7817d1121263e7058183196925ee4bd8ad51add26264c4817d15ed262670281811ad125ee0be81791b751fee3fd89d492db25b4703817b19e525b60be8183196119263248c8a925b24b4541495799ee36ec0bf8e5692ab1cdc4a5c2a704332d1c5a182188f4f2c7c7e343e581e61e9a118c3e504624fd239dc6870e7513be2778a8087df2a0c1f789d2925b28141af89d2896b12d45314137826e24b24a1c9d70a7a273a496c1431ae9221e09f81331b4d21a66f381871b05213e55a93d2906728d4505835913b11d2e038874a902f0e2c1c28a0e8c7340bc31c47e1a60a529453747b788ca1dca3d2d45d14dd18e64f0838d0c711e4e385878f8e1a285a3c0c6770cf627623abca911296276a3a5c06909451d1e21d849a8e4731e424d46b988524a8234dcd8b23251a060c0818319390c366e8830d1d7919b65508aac8cc334140c18e728b47050c2d14643826a35fa31cc387144518168dc89cc8bf70d744cc458b86ba0d7c4fc44fb946a13ec546457d9e4e3c8c2e08e54880f101c19245518e024d1c39145138a8e2642288c5111ced086e10d80248a233cfc2e08f428a1b354c77e82d31d25142e663818b1b05115e22b8a8e8a0b04c4965943089f7471454844ef950a13a650d8121145d125e2a88d3704de321222bc45714cd118e342939e88af28dc00b8a2288633584654817f1bad0fb633f8215249d0ce619c8b5c87cb0f940c0817f19e90f966dc8183193d0ce619c818102f2382219ccd6d02fa36e218fcdcb03023c9218cc6eb0dd22ce2171c2b50a09094e684817b1c35091e81b8f850e7d06fe00d897a82af1a7c340821525021d5c84686c3109d026633b878080cf39dc6e8817f1a1101261d483ab0091012e51d8ab28093019c02480990e9a1dcc1cd815709ce12dc27281bf009626244bb8496837f1c5c0df8f9a82af10ac419940500de2ca2098c6610cda11ca04cc06700921d343b9839b260202642d285a709ce12dc03e825313150266024874d0ee60e6c98080670e660e9c215939106ae0c6426584e7096e1574272898b0b4e0acc221804b00fa190c9ab86a51f360b8c0e681a9048e255428a8511045a0d9c22b8997017604c404c80e702ae0c7c2478a1b145e29d45418bc706fa462218fca4f144e284c52b837d2329055e4b6815725822b6218cc0490e9a1dcc1cd93010b490c1652c8a55144e04845094257876e10141f842538412094c171425590260fc2127c24f197e35ec0c28dde849f093c656817f1acd093e0bd8179193108963f08d4b0d71))) (q (q (ReplayFast.packedGroup 6 0x10cc98288c1104a11b42254319878e12a42598667063112ce5088a450dce36c2254ca9114922a3c3738ff316122962235c7010e1a287a229c06901690c061b3830120bd040640c810080470074011843f11750cb61b28b3a864b27847ac89c086471b3428442db8306368a142c58b138e0d6c4e142079fde504a0eac38b15d5068e5448af913e5057e41d845082bb0cb4524413d8dce3fcc4588837116621dc33b90d7050a2b149fe943d007a07b424a8206800b00142c984cb03aa1dbc53d8a8d15224c1446086930d5a291c21988bd206a15c43648b2d0aea12cc36686bf02be05740ad88bf106e1f9443b882522421c04484890d0b7e28841c582db0b9a04f44a3817903320c543d881a30ee907562c981d506321dbc53e431994f21b9c6d88a1883ab1dbc2df85cd06321b9c7f988ab1eae07549828a4883ab0c643738ff311563d5c82c90c7064607543338a2283ab132c18c832502be05740ad86e71fe622ac82c90c7116620942298433116220dc3f288771b62075409ecb850ae239d47308e6f096604f43ca8d2718ba470c9e2822483ab058451b89150e0e057c0ae8433128e24fc0be81790ae2066456686cd09661ec450683150eea23340ea8a8a864b1b9c7f988ab20b202649b98a5886474c145394319948a199c547424d8dce3fcc45888370e521a4431b85010509083e36a86db112642d2103c1430f1107f61c986a9054e02b48f8411981e648a2047c6491a4d00160028207271e041404785a90b9a1dbc5478a9114ce2edc08c88b311621bec43688110c1e07f41738a7324f61c4429586ff17962a2c1f38c02829f28540908a28823728cc1bf8a1e800b023c103938f0d2616a42e68005097e2e64296852b0dfe1c641f3811b2026230445e886d0efa2edc54688951511046e3a98817235e18e2002c5a90bf22edc00288ab08823d5c40b820e82334e3c08d8119270a01a400c80b5044902fe34894e2800b4e3c5bc80f324ea4e140a78069025e0b24936824d1bda1c7405f81fb000a0c643738c6f1b620c9218cc32b0fd641b44d089a909b22632126c0892599081e126876f011e0c641038456863309340478319040e11aa18cca8d176e22ac7ab820705973aac519424d8b521dbc2df85cd06322a3c5488a4914ce28345db88b31162209441b824d097e288c22b831b166a15942208bcb02d21c642968a592216122c01784cf1a8d09365488bb7116220dc3948a6712222454547824d14e618f438284a90a720c8c1658c3515b6300218cc5cd06321872235c62700b90c6618c805d102e2d5218cc5910e020c642d484410b02189c5058a2106360ad41c582ed242618dc45f846b1511189e58c8bb68b230c642c88bb711563d5ca528db1142d187654687430bfb36c450f45f9951a16465328a71099228822c1c753155511ae38c930c86030e3c8d7836716be2012103c365057a0c047e38207073e00d48a5935d0cca1f6a222c1f90fb9083e349901525f21e3a047c5a9011e1734235876f0c6a17342d4824d0f261a4c54e8445041d11ae9c784bf0a5a14ac38c841f0c8a228c0379274888b1bec39a836508820af42228bb50b02160c371871b0bfa18748c0444197da0e6c61e432d948a32cc909420f80ba083c9728bb6841f093402e8cb30cee2edc459887727c20c12047c76f088211ac2d485ad041e12fc2c8832d0b0618d459b8379073e023c1a4838f0d5646042fc85fd0e222ecc5068a490d5e29622c8cbed0883115c02e8305102e2edc8039052841f16a423585ad06ae0e6c1d383a90c4e11040ad845700ba2edc4558f99102e2d54055820e888312fc2c886690882115c02e83050d26224433b8bb7016a22cc92e886b148a1c6430646278b5216b425f836706ca30f42c18345065a189c20f87a70c3e1c442fc8b908f4f18d4435864521d23c2410484350c72253c5d988f30542276a196c5290a561c64574903c852f40749f0420f8df6083c17b87110bfa19149e780712245023e1cf83a107362cec7e387a7065a0e5c1608fd102da189c20f808f0112191430f8296966f12fc5f68f9102d24d742c18b3696ab1d0c7f98db111563d5c5aa4b37804a0f1420f8b37220e3f641da4b55a426414c5aa446b8c6a1dbc126879308d52ed65f685810b062ed2235c6930eaa22f42358bb98efa2ede7f986ed0dce298a54ec6930f261d5445f88bd106e1df454e8a8d14ca3e945384bb59f2205a4a24935d004a1c6c31183c491232ed44488de70312331a5dac8911cad09365478a9114e629241268a6697671a4c5d9901320821c3450e4bb3917a1df42358a9d9fe64b6437689fe947740c451b4287850e0e5a235ca4714ca19e446088bd10ee1df4359911f08d525760ad8a3a8a8f151c54e49518fde25420d4c6d503512556071904287ef0ae41fb480586ce255218cc6e706311c3e2e8895c8ccf405c830906484bf199c12f46518e262012166c77105990b6e38382da8c9f5274328864e8a131c3c28446bb8cfe1aea3bcc3671efd095612a877897630e8c1a64bad83ee37125d4c13921412e9e07381288a47148c09547838f0620244764ba381f234d2553c1f7154d2e8600a805b022924ce0b8926b1fa90fee3738932845748941fd822a886304fc2184b0d8a6213da574c07100de1912218c135028635fa042cb0d010a35ca0c2c43115d2) (ReplayFast.packedGroup 6 0x11e01b847b053a0114020804304ce0e5c02388f5023e32846c983a3074209bc3bd4047853a245c38680370d2611ec1bc875b117e20dc41d89070a6a15643738b350e4a2e844698317065900de14e89170cee093c01b88f50b5a23dc81c88ea806f23ac23d818511b6047c1bc838f0b22093c1a185bf053a245c349875b11861eb44638047008a00dc0208043016232440c88c9903a60e7c2eb808d094e03341f490a086870a7448b86930eb6230c3d6815b215e16b44758ff911e9093e14e903e830b0a7439c8773053a245c349847b06f21d6c45e88df0c9a0054009816d118e00dc02080430946093c1d0839f0ba6175c1e184dd030a241c1a181f70862048420344a3874611ee020804308f6128c4ab893b0a15128e020804308f6257414e89170d26016c02c8195033e236c0c688f50bda20ea23dc05b00b250cc02c80410086017c30d90af0afe11ec251894088f70104021861b215e0a7448b85d30bae16b44758907134223d4982848b117e239441e893d11e2446c29c847b133e33ca127c0470082010c127429d920e4d5c47f86910e72011402089e7119e0e4c4b086a905260a74465829f0446404455d49e7920e4d5c47f907d11b51e5e34a87968ad303fc2b4816c93cb1c0499d9212835b1c540d6422b967608aa345c68b1ef1278e346923e93c308541ae8ab1066d03d637d821f01ea086a2ffc32f221103d607a85fe886b19dc37384351fe622cc455886d20b2278450b94ef14d927864ef937d0a7a29dc31b86ae93bf29e49be8a6e93bb3cac75e826d1de1270e34a842f09161202419c69f016220ca4e0d0e1116622ac45a882f1eae1dfc8af45cf8b9e19b24c0c853118226042b849598d520e4c4ac49b3827e032c45649a1954a2b9c56e441b88364a82345c3db0435182606992568b3738c466e817b1bdd13a637a8609004213c419642658b361db45408a8509d2113453a82650d163b645208a81150a417c4f686390e023d9441c89d28d172a141ab833b134109963b6844d150205c40ad8a75150a1c0413285a1148210cc345915a935336cc0bc8e4e8d170e2c50d451b97b6146c8c3459b889a1a2c2cd49a186d228ba2cdc44d0b362a044e9876d150a4c1445e8f7108ca0dc41b48a05265628ba4c7ca9b15a926368d7802092b7051c0b2d1c32846049208bc0f1022e04a2084c16502110a361749360834b0a340d291248a1f069487841178a36143c08b44298852080a4a7c0f922dd23ce4cc89da823315fc08c48ef9e160b446ac48bb8b823c2a451c21305422b7a450c6970c6e2b64a77419b833a066c03a48958d4e0bea449cdcb1e0a0c1c75c48798dce4332420c42724ed1f3e1b392b4847f19fc87987cf047d20ee02190b890730dac0104833890220bc8d547ab969a22ca0c7c2170702063c3d590e29033074414f8ab2900b1b9c38094968fd70e2c47791cc86db0e3c402925f06d91f8600285f08fb70e1432ac35b0caa193445588bd1ee91ec68ac90c501711e9e91e90188f2b2a1c50e801714c11e3e506831b1445171642a877f10824df42e2817920cd164612689f50f1e2782192cfdb15962372126c9e113be0ae43ca89ed086a4b9c817824d0e2e1db44f889f30b221e9c1cd876907421d9c3d890e513d605c40b08e1b064a3fcc4c788ab04223e6445047b18f2a4b9c4f1895b21c222cc56289ef0c1a27923d3c79513da4b9c4f2848f219a27ac2d98f2521ca126a126c00113e21e544f689e90a7a277c08f89e1205e09344f787150f4e36dc093904d245e25b23d3c76d13e61ccc4f0839b0ed23c646e7835b273a2772126c9f10c261db412643e587ca2d623cac9e10ede27d43c7c9df024227c2271c6e109c63f1a3c4c6ef1eee0d7c5c147438d2a21e238ec7931bee29ca379c1b10de51bde34988fa8437087c10d4285850a20ca357c6e726811aaea2c8a368cdb172c002420184023c22324c7e50c311916082832c8c4f160c4d9866c8c3b2dac5f0801716fd07561c681d48c331c1c56644a9895228922fcc149207a0d3a002c771000916a618d8a14893f284c24f8a268b23279c4f0801713bd09364f989e913de09344ef458b94de285c52d80171455097e12f8b428a1312dca384501a932220226cd41700450a465378a4514c62c6c52a428ba1aa0a4414540058bc60012250c6770ded00160028595094229ec3b7859514fa167c3138a7889431dbc25044b394ce053e0a78a62894300142cf84b31522299454687010942295a259c0050b3e12cc28084d909651406235914c89b31bb47f988ab20b231b2259ca670cee40e452543b793b63ddc506431992da049c3fd427b876e0fc20aec2a104f500163b78005078e0c64259845700ba2edc45988ab104a3d5c0ae802f060912ce002831927ba16a425984d90b5a4b8c29586ff0e324e3c08e8501151a29945108a890dd20e2c82088bf0fca20dc5668a0b151a0cb418b943c8a032fdc5db44d989661e4c18c8005078e173426c8a71151a299429c86191cea20d47ab8839202a06048e444d9863212cc5db88ab1eae1f82259c00506324f742d483c714ce2a445248a8f096629cc2d692e30a561c64511938f223e11044588bcb02d220dc2b2910b065a2832259ca8f0dd22a44a588618895328440908a4488970dfc5794319800a164c1e384a9063229ec54686ad148e)) (q (ReplayFast.packedGroup 6 0x273c1e08a0088b30e0421b8161236a1b2435e86c30d96215a1e0ca6f06d651721c4cf79039a058c1ed92f70cde03d2166c7a514e508ae81984930cf21a4c42d88811156170c2e386b70d66447c20b8141019607e490842078eda29c453783fb232e1eac53641d58bca00120b6c3d70435057639684370e85002e005939a80cb01940ae827314ba1a4c0108839235e16444e68a150cf60e243628a4a82bb05743b893c082bb00848d786fb04e616fc1b48683107205b41cf832d020a18b445f815d0e02476426d415da35e09cc3b685bf06d21a0c41c816d073e18b445e903511821f5419691c307460e841bc869303aa12ac4b185710cb627c44eb82a102ba02b41e041d595ae2c5c5ad8213093216e4056877a82db46bc2df8693222e05b40ad8755118222fc45e87d5107a40d48f581d5040e2da4471919910762f42103c8370df6476432b84db062e19120b6c6ff11be1e4a032c3691db21bd4139873108ca008495982cd040e116437f84e300ca056c0b6885511864192032c73106d21bd4232802108b201948d782bd10721a0c8de8353073e19c411484e90456180c311810f1195138e3b6871a88b30af437188cf073e138a103c2cd04e615841b48021235e0af441c8ed90e62442446686ff0d261d5446087d510da21dc10384590b22290c2bc8ab9288a2d3a2bcc63729de2bbc55145618ee20992032d47709e201922afc68712b1156638a860d183512d6373905d07f62d243ec44a582d61632236ca2d1fc2289a0e0c09f03810fe65d28796879311342e484b4815f1bec8e081cd1fda08340574313870a464a165c8ef1e310a7614e8e46851347f436683852365081e21984931f91031e1448312808f011c3b882070ede2a440638677255629f44b38a58818f081c3b882cb0e6e011c2ac85350b7e2a3c48889151522292433b911f21ae22cc545882510ee1c641758a59091600bc9f08aff085e11441e4863d018e17a42e985ed0bbe39b45d48d54840f17f438087710af216b4955820707f222747ab941314ad0fe63568909121a1c0402386e90a6a16fc39287210c7611b402289b323dd081e1658579255616b42fe80470ab215842af85350e02081c44f889d0efa3d5c88f94131471081e38086e90e4218dc1fc8a53040e290a1fcc6e90e021c8431a871911d61644252838f22661a9c0ee884f07f23d4c0b4802491d71c048ff8bb9117915e62bc87710bfa1c0402386e905961cdc2ac853511d61c9439083170c6e29dc38c82eb065a280c59a8a1891d729ec5dc889e8af315e402385fd0e021ba43b882cb0e6e156429a8a57282622fc41b87250e420c5c31b8a890e320bac1968a0b166a28822bcc0470af217f60238771151a1bb42fe42cb8ee21dbc2ac845705961dbc02384a909f611ac9558893a29a42b453c42cb8ab2224c165849f14a90b2e3b7855908ae011c88f88ab1eae4e5c16548938ede13ea402c0f9004916a63b68a48808f1564023876f14cd011e2ac8a630e0214d4449877114ca1b9c2d489cd11e21c8439283170d26201431b88eb0d760d5c8dc8a6113fe0cbc39b8719008d23c644f889d1ee21df47ab8f771fca2c444ff8ed5145116a62ac8a630ee2299444985350dce1a4c4f28b9b0c6a47042d489fe91d71bac38092fc9127156453187010a6a28540a7844b235e292c5c589fe8bc7052c44945cd8b9a177e2f185e70bbe1f8219bc2b9066d23961e1929c84b31b9c12c45698ac61442009c0130ad11a2e009868a81eb004c07a45cf8026173a336c0130cd9066e009819a91bf004c4b947e180261f8210dc0130435136600984d8800b004c00240238026008a220c0130881236e009891c91a7004c58648cf802626e2447c013111d232e0098b26918f004c7de47a380261e8a45dc0131af1228e009894884c7004c13148938026261a003c013000d21ee0098fcc90bf004c42f484f802630f241dc01324a10f7600983dc9007004c58747a780262fb23a4c0130e911e660098bde8443004c110475b80262c7a2c6c0130b1905ce00981728d33004c4df454780261e62238c01308e1070600981c08a63004c4da44c1802641ca253c0130981129600989b08947004c4d7447b802626aa218c013134d101e00989a28803004c4ce43c38026265a1a1c0130a610096009802480eb004c03a429d91763c12127cf290b823c920c8c4010871061637d87330e2e2b8488485a482db4df42ba84331479023633d88a280bf0e6c7e3405b890e011202cc18b1add011e4898fc6808b1a4c40140439f2a1d52020cdd11e6e140c7a14037a60a1c043d340158d0a51aa009c037121e1dc402d8059033e00dc487876d122e23f44838045002a004c020804300be08940b690af06821a6443d804680bf00dc487805f06d20234857857f08c9023602f8037121e0da447e876d0b7200dc48789070eda245c4278f83008f23c42a388e4808b00dc4878045008d017e01b890f008f1db448c40458082010c02380450c35011e01b890f00b601640234045806e243c02d8059008a011e3b8819e808b00dc48790af06d21db4020804308ca00842bf91af0c72255a01bc29d122e1a4c02c80450086017c23d83790eb622f43be8037011a42bc46d804711fa44dc478839f21ca2394252849311250236020804307460892023c47b053a011c467838f1231) (q (ReplayFast.packedGroup 6 0x1c2c02290c9118221dc25081f9085e1a544178481018211f41f4803f104a113c021802f0a7e1e0a030c0a3120a24041c48a8d00c203dc0ee842f0d2a122c33c80bf049a03d4537813d105620bc414903510421df44308881218e1acc35b8a790b5e2a042e185c70e8211444a3853f0a7608e4222413d8d5210bc34a847d09020f9c1f58a870e2a183431987e710a6218445981d1143e431c3898a790b5e2a04870811f0b8e1b040c1831481eb2a3422185b10b662a042d38a79276e1da4415885d210a171a05fc0bf14de16c42d98a8114f2466c9db882a817f1ca421786950cf202fc543865d07d611f44168829200a22047ff82690d6d02fe394842f0d2a19e438a86a50c1a214c45990c714f212e42d78a8121c2466c96c86e50d7a20ac5048fb31ebe085c19740a380c2110c05185d70935028e030838903ba122c051824d017e10bc33c8443027a2a2431b881d27c229c443b85b101ea0b3209ec6a90e2a18341d68861085e110c2c780f58b7e218442985b30b4e29ec2e185c70aea1da429a819509a102fe07b84cb03ba10bc34a848b0cf21b9c05f8b39232e432c1fd88b30a9e209441784cd08fa09ec40a88ec817f122c0ee876f0dce1aa421780bf0b6629ac40e855914fd02fe37381dd091616d45628ff30e2e29fc30688b28147028c37381dd0162270c9a7882a8147077405889c310522204415882101ee0e240ee8695091619e435992ed0c6a276455a87fc80c31ccc1c481dd085e1a54245867908861dbc24d82070e2e028c7cd83a107260e6c1cf83910b2204f403082cd146a466c39780be80c319e466a8a2f14361164a5f806114ea28141f784d901ea4baa09ec42f151a2a045198729233602fe10b8c38814703dc10380a30a121c5c1c4876f09160774221849b017e45b42c8813d150d028e103871707121dbc24581dd01ee110c24d80bf22da16445438a81151a19e429a848914f2028c9d3813d943e334c0eb8eb88147156c2ae871722da164409e8e1329aa197c05184e7276104f61c892951466257ca5f8a08817f13fc26580bf059a23e409e8a7e817f12dc38b87330cf208cc29a82810c6e1c0c05f93e107ce221429988370e421b945ee898a850314845444233885e1a5428483e7017e2a248cb9319116502fe38180be840f110c3b7849b03ba10bc245800104660a04151820714d50a8e40e8f3b0a7a29fa140cf9b07260e8c2c880b11a0239bc09390fb15c908ce00084430ede126c1c480f703ba122c5468901120a29bc540897f0a7608cc38a86a51f3618348b683a1073e0e8c45985911dd23c1473788d125b20a8c140423387122a340ee8a6f0e5210bc2458679150e46dc44c83eb0cba18d44158f350df220843be912d26d611443a0823313ad0c8e242811f07d60c8a05fc6790c6e02fc43293e081ef0e2422180f70b9a16aa14bc679052e447a07bc0f707122a343b780f703ba122c221849b14c61ca421786950cf2447c61b88b31156209443b887d20b2114435b8211045e025414f8a8104a23f8453c89d714de1a1ca6a839b04c103de1c481dd091603dc27186e90ede11348ec884d219629ea07bc48b03ba0e2407b84e394ca1b9c56290e10f56298207bc3890916110c3b7849b23b23ce45ce8563183a3c5438b85b3097e0ee4a6a80f724da217c331867107220e841308284875b1dbc16643898eda055e0ee848b02ae2a3c21786951f922304235906482af055c0ee842f0d2a122c3418fc910a623049cb827308ae4cf453e86ab0ae9055e3a6877106e20dcc1b4876d06ae07741c48a3313ae2824547811b02ad0e26132844309360dc43b681dd09160e9c781878f272e2644460871f18d1077652a8389060a0e2452c870103ba295c2458679075a272c24c898d0b2112661508044875b077441c8a56871307743b68a5683bb295439c848b0886077424d8a51232e22ac45a90590efe0eb452c838909fa171c2e18499032a14d452785a7086615d43b484d182fa15f21c4ca5509162b1452983ad14b21a9438a9197116621dc33c916d1f3616441bc839b073e0e4434b808d144e127c50989cb12360e244fe43ad94aa0a9658c919683bb077452a86e7075a296450982a5117216421d6c5b10b5e293486c8a4e854b0a943b78a58854b099c52a8a130e0e07742e785bf091619e43a993050cce04840228305118222fc45e8a4f240e0e3c43b88370efa12645a089fd09422cd47bb854302b618f415283ac83bb29543b78a5914260c1426884e30b220e3c0ee8a4b1632447a271d1f514a9077652c869314aa122c33c84a10d6e18dc14f8a5303ba138c3338a4e89c73ff4200932889a32c0c52a449991d2239c52685ad0b66294452c822b1eae412c509448b8916126452c84430ede1e7a24cc4990916295437390e109162c6452a44998916295c22184658ee21e7a1e0ca571ffe2a22166c265150506b60d68a6b0f4a1dbc53941ad859a29c453786e70cee1e9453981ad049a29341e08a6920ba0fec7f983e714da22cc315887709a10f0635485bf14de1b9c1fd8ff3200229b445983c90e2a18344448a3c835b29340d68a71059b1db416641ad94561a8c1e08a730cee116453480b107021dbc535848f124a280437d8a6f1456085c3518267142e162c45084b914da1a943eb81ad0c6a0f9c359892309050f061c086bb124a) (ReplayFast.packedGroup 6 0x2e0038bff075e305c61280530bee17d40a58423005630b41068b6509822fac06d803917d2009c03c81d902524d8c0738bef0016132c2b341d98a2a30aa015c14b019a014c2fb85f503f610540158c07040a01d455480db17d62fa401c8027256e01e40978ba70ee900ae0fd802b025e4eac9b18bfb17de04ce0ee926923a9001e1d78c1703b2309c211800708f604cc61681ef040a30246039187022f00ac2f98117025e068440d41d981be051c1d78c17184a014c2fb85f30826081c55f8075181207a41068205007a30b4603815f005621bc43a885900ae1f0c3c280c303b22fa45f582672711081e20981470bea17cc2128419185a308c0af886f10264fc41f841ff82fa307a018c42101c600c20f8c40f027507762fb82d30375063610684c082bf17cc38f81fb082e18fa09dc5f5099e0f3a099c1ff08f504be28c8c23007e014c08b840b08c1045e2fa85f309fe1464611840b07e103c60f681f1181a001c616405382762ffc0998bf302722fbc078813f182e05046138053025e2f9c2fa85f326c6045c93c84ff099613b46119409184104ee1d88c17028604ec09a8c2717de2fcc7728c2a81ef461482a8147047a45ba055c061145e02ac2c88217059a057c50d83f7211a22dc57d8a8081570184166867704ca03dc1f780aa81ef0b3433b818d0157115410380f702be1c5c39981dd1f3202ac884844c831b081c1ab8959005e1a3452040f781ee0d5c0ee8061145e0b3433b836f1502274c3738215031903de0308a2f059a19dc10c80f713a50866030802f14820864226815b20e22f1a10cc02f14821a345358a51040e01845178959143640bc2c882b9023e085c3f8420780c213ba0eeca05059a01841328b63235a22ac7cc8a2f1436057c8c5418da10e286a0afc15b00c211345e39071005e2902030c06113a60dac03089d306ce0b3454086e71436281418d80c70b224ffc53f815f150a1a941c88f9b22c23e3c16288872015057e54082cd0dce458a063c36706d9018650d8a81059a031c2c891af140a3ddc45888370aca18d40178060818f286c54082cd0dce113457c8a7f018e0e1c09e9505150904f638a811d8722233a063c2cd15022be453f82a10d2e08b4383844d099619dc1328a05125a0c6c7bb82b5130622cc45888ab0f1218d431e863b10ee1f947ab80610d6e411424a80c7150903de54086e70b0a286a07aced90b422e745d540bf84d6223457740a3829e437c25440438d2a19dc39c802f008629240518757141a2c84983896714cd028e02189db005e292434a867715f622cc43b86b30d6e4c1c1508ed508ad010e34a86e70cee4c54373802f0c6a010c31583e720ba1dbc030ca4121be1132021c6370c6a290c86f8a61109a3122017c48b03ba0e24030802f008610bc22180a3207629e450c8121145a1cdc05f89d106ce03d418082a720be4fcc10c40bf805e0774245838900c2010c051903b14f228642178695024228b437386791fe6541445988b10896209443b87df235e114435b8a03047208dc16b40a3891607741c48061005e010c34a8679151e29f437390e121b22b144598a731516209443b871924b21adc04a829f0146276c97685910d4e1832051ca8f017e115c022c367103d010e5488a7b0cf21a545468701085e3d6c0228a64805f010c1c48061005e2a440ee842f091619e4546804580ba288438086951066504c1c58591118201143ae838f10ee0a7c05686b30df20a4c9b68b812305010e1c48061005e2a44546870103ba10bc24586790886299428982cd0086276402e8a21093216441c784c9071617345ba8a7080871a1c548811d09f500be0ee842f091619e42218043005e028c07b9397118222f443b877d0942447c31a91c10d0e27fc96f8a29023b1de407a40f7a72e230445e88770efa447c7ae89cd06be18149768ed513fd028e0178043071201840ee842f0d2a122c33c844314c60a4488f82970ee622cc4558635104a20bc43b8f57099a114435b83c7008e028c4eb822f0cb21b0ca0940a38d2a4dac05191ca805f010c1c4806103ba10bc34a848b0cf203dc4808905005e282437789c11502164c4b7871d14de1d540228f4f118222fc1ab8b61105e21dc3f2840708fa12840ad8a1f08160e2c0c682b5023e26cc188402f808603dc08e89051202132c03081dd0916057c09e846b005e2a020afc9d70d2a1c743aa88c110ee50b4250413d8b2616fc7a885ad24de470c5ca411d81ee12e4021873503ba1a54245813d0df6047437186ff0d2a19e43aa8045118222f4150877d0b2246bc519835d29ee1af439f402f8d2a00bc970822a827b03dc021838900c207745048f7711563d5c8648a6f12de1dca08ed02b0d760cba07bc2a5008503d6419859080870e2403081dd09162a3c0218a67017e2a3c8fa919711563e6445887df1166209433c86950d6e1b9c21789db25da164451180f5141a1d5c18d82b502bd03d68d791a9146d02fe37386950cf23fcc459882510ee133457e86b2808701841c4877303ba1a54030848b223e22cc217882f0996010c24080b10b220e3c22b4043891607740308297223e1a54459842f105e2f2c02184bf008e16b438c852901470f9c23e404380c2447c458883d116620bc54781dd085e1a542458a730b9a11f424091c90a720f9c056811d031645cc33a402f8cf2))))) (q (q (q (ReplayFast.packedGroup 6 0x10341e68443185211245f48055000e015c5fd926d01a230743368af480af002c2fa840d079a30a42248be900aa2ffc003817917e5015606c85e1283d00fe005805317ce17d40a8803f185a10441e683cf0886132c02a8bff00ae305c4208c25089203345f4811524720bac054801f00320b24174822d014a0c2c60387bd00d61c640f18c0880ef21d43e44057807e30b40fd805517fe17d40058411079e132c1e6844302a200b40038bf3007617dc22e811517f6039c4208c250892235c5f48777278a01fc5f540558bea002c01f8c2d08220f3c26583cd088615345f48449214a309201fc151007e015461285f500160f3c265884080ab17d4005803f079e132c1e6844302a2001c5f9844917d2153493a8bff009b05e45fd403f885605442fb8055081a10146128c230a8e30340188bff005603843e28075266a1eec60381bb03720b24116823726fe2fa2018c00717e605e40bf8bfb0f0e2faa005c02d000e2fcc40788070f8e002c5ff803f08060154207840d0822309c6128c2d00ae2fbc02680d70061015e0038bf3007617dc2fa80e90eea05fc03b832117d501360038bf30bee17cc0a8887b0406305c9928c08807f002c5ff8801005a00f60038bf30076014c0bc817f03022fec5f58c1f27b23034065805703da07e40f98c09185a0694603403182fe2faa005c80f0f8e00b4015800b099600f461384cf17de053493a803117f500f640787c70056202c3c88801100e00b40038bf30076014c2fb85f5007a309401f80bb01be034c06c8057181a2fac5f480f103ee07cc04d80791812305c603822d0eea0a340748bee807f00f46128155101e1f1c015800b0996201c409802d0be600fc6118257185613fc2ea8562807f2004407800717e600ec02985f3083a029c0f480570186033c5f58c0d16ca2afc0b98205185a302460b81a1180d00f60aa880f0f8e00ac00584cb084e17ac2b5402b800e2fcc2f9840f081a10442028c27184a30b4611815501c210a446d93351812305c0f58c06801720043d0800717e6002c0838bee8017201c016800717e600ec2fb85f50016039c079877500562fea018c807000e2fcc01d85f70bea03bc3ba802b80fe01ec5f5925f17d1002e016814d1002044c61585db000e2fcc01d805324ae2d5c05d8c0d00ae07dc0f98c1705d2301a003cc2b0016051c0038c210be6148c8e1922f126a308c5f784ff184e102413d88150275002e5ff803f0016470c5f780071842014c20784cf0276202440088430f42154c3d984ff209a2fea005d1c317de001c61085f30016309c20784cf027630ac403880110261e843d9889b17f6039c826852509fe09ec611400ba3862fbc0158c250b7e001c61080530296109c7fa91870a32039c61181f50211001e0058c250062001c5ff802b8b8200fa003c03d17f6470c5f78007181a051c8b7804d185a03040158c170f7e180c3ce80da809b001c606800b0d623092018d1c3001630940038c0d0062051c8b7804d0f7e00ac3588c2c80572fbc0608c1703ee00aa026c03122de051c01e8bfb23862fbc3ce804d185a030460b860301b7475460340c1a5a6180c040404d908e00c491784ff23862fbc0148007181a002c61280cf00a607e420a812f184e503c2f38c28806300c40ec403da3862fbc0148007181a002c61280cf00a6253c8869295209a2ffc60b8c2709fe17040fb841301b6212442387c110b2253483681dd02be308c01e8c07185a143c604400b801600fe6138031926a30aa005c421000e3034029803117fe002c06091c317de03740a48c17009a07dc065803f0812040483688ad09fe1e7429b812d01ce226a080c5f50be6102412a40dd97fe01d481e80d717f605ec5f540c18052009c5f78be9028a037403a404d98460eec8518c2a801707a4037806b00622ffc2108007181a17dc2fa903d024a04ac8e18bfb0032039c07d8bef001600a460b87a3132a30b46048417007a02d477f8beb00fe1dd2018c421000e303402985f70bea051c2aa894f01c207a45fd922f22de470c00c80e701f62fbc014800b182e1e8c4ca8c2d1812105c01e80b517d6030403f8faa80172fbc00c81e90be6002c61682090852301c60482d30f72099c13780b317d5002e5f7801909fe2f9c2fa85f3082e057c437887110261eec1f881dd1846301c3038ac6800f001c2108031182e002c5ff81470aaa151c0f48205185a301c0268c2702be21c43dd81dd23862fba026c04d2279002e0038031182e002c9b18bef0202309c2f193ab03d208145fd8133180d04060038195185214d422f800512a9002e0038031182e10840268c27001616fc614845f12a90136071814b0bc6151c55f81e9040a30b46048117180d00c610580308017001c27f81950016036c20b8c2d0a8e048c02640db8a6a014ca07804f800a30a2026c40918461494615400b8a6a001c210800b09fe014c424909d0f8221643da815f185a01340278198809b2fbc0ca81ef009a00ae0ee80da801713fc0718053028a223c2a38075157e305c61681e9040a30246038117184e1c7c20b810102bd001e003800b005613fc5ff8c25184e170420980cd03df309c5ff805318520014422940e83b330a400280aa81b7180c603402b800e2ffc0158beb025a413400c8bfb050607fa015c02b025900e68968c2280572ffc07c817b17f5) (ReplayFast.packedGroup 6 0x4ef40dd806f037a507440f93f30106036410e81a92052004c5d841a992f606a485441bb903e036410e93bd27e6020c1d1935d22ae458436a86e1058a10c4805802507b210e49fc861f0b2d06e61d1835083533e442c6858125e106962e6877283470d4488b81a681c30384a2041a1a6ba06fa0c3c24f1cad06162548a4882bf1e6c1b0414d88e2512207ac9cb02be02ac0a689db0086002c37c83e321be01f431a8173087a061476c80f500d21d2c7d88478830b27643c087d90ca6220c29a9035224e2ebc4e740f587c61be4342935900fa3b6407a8b9d09e905ce86f83e30d0a218c35c847682bf05343b789da829b010c0a689d90f0204f20aac48f1395053600589d7029a1bac2b78114829b275c98288bf106e1c0486f863500160d8c39084b71286158209ed0391395010e021800b09721cd44b48685064902a6519835d1519010e0548a7b00863e4a054c04314fa1ccc53c89d10dce02a453484b70e2e04f44558f99029a057c25b9449221228b4159902b261d05361ae835f145a512408a413d9eee43cc08a835d0bfd02a653c86e7008629f44e8867b0ede293c055908926422d2a021ca7913a2002c0548a69027a29ec37386930e0219ec7a7804306ba28b209ec56f0ee2045405586eb294a48f45a540a994f202a453d8065058d02a63a9873921d61dca021c6e70d261c0433d87551e9e23041af8877022a437c8d7863515de1642005c599001627442d08a7b0b3e02ac53c86e723a222cc43b867f2112293a005c04301520524005814d13b6167c0558a8f0dce474445988b110da20f48d78591144615ec53988cd15164c1c83f404382920ccc005832f029a167c05585990b4206148d7813d0722164446791170dfe056c021885310da10d45378a1f150e1ad452a4043886a277a005c0a9008604542d0800b151e22c441b90df0c6a15945114043829a045437780a90b3e02ac0218f77219a29540aa8a4d096e057e37c83e300fa06a44c54155916a1c1429e85c48087275c4e5848f008505362d08a8d0b4227640548a910292055408a91af027a05320aac5a10b3205240548a9105920e444c7414d834628820a4c5a10292295c2d08149086e276451a8a21210241dc3674149829a05242cf80ab13ae21e44e5414d8152271c51b8a271466167c05586e723a222cc43b84b4829308541ae81610fee24ac19e88550d8222d44b2413b8fee04ce4559059125502a609985990152271450c867f205902a609980a92066275a054c70d0266166433f80a90b22112c82288bd0efa474435e86e71ec629e421b8a54815304cc33f80a90b3204ec0a48a790dce46bc7f8811511620d7c3ef8ac901bd0526099867f2072295481981328277418c51641338b422a342d08781260a230443b859f0156168486f863519fa295a097cf1d117a3dc47158855051102a62d0833300ba02a4097813306ba272a099c37f05721c34323412f942602a62cc85a1025e286419980a9048d04be34f83330ff22662091c6fb09761a3437d914f0246087c10d810f11a5048e346914f04ba09840e3809f01420d0c1ee4117820e048a08ac117020f045450189fd020e28340979027141504be03281159412045450580210247041ca2b8a0c822f041ca2d8a0c822b00bc4fd811513fe12e42cc90711fb63a4446e4115820e283437689711861041e3b780ab020e2804504853d0e0a1db450586e70cee04544ff8ff30d5e22d431a877f09fa437c54a4115820e28043b6876f141602ac12889fc820f27f43b6876f141602ac504802f0dce27ec0838a030b6643944ff8109a3b24002083ca0b14121b9c05590cd13f904063b780aa81e300bc52340ef9d6e3b841378cf681d313141e2400da37a003206fc6eb05ad037620084a481b7173ca0240d18b9e25da067d31100c9032e2ee81d481871cb432840c18e5a1d6205dc3c3117502a65078a2106ba271204dca0f13ee0d6c5104055929e0152018c303006101fe8b08f8f26a6004a03dc38d070e2dba03cc6d50c51015e18487ec80ab0d3c162916e80a708d460c404f89f617ec9ea404d805e12a201fcdb31c02061c789403d824a04ac26180fb131500e636b86dd0a5900c675a83031b720c1c77d402b80263da2014c3c32791002e1db8a90800f30a4003802900622ffc070800b1842108494440298052001c0ea8c288053001c61585d1006250a45ff4007800e2fcc0158bff185600e4614857f0052309c2e58181286a307a01cc02b17fe001c0268bf2805700a4613800b184200ac2728c288057002c6108029184e05542118c2b0baa15aa014c02917fe001c5f9803d00522ffc015800717e6061c01c403d97d6062c01cc3a3183d00ae1e88bfa8053309420985c100562fbc0148195007a00e4614853500a6212c002940e8073002c610800717e613fc2818038805730940158535032a013a015c5c1089a002c61084f11851002e2fa800b0056309c20781f1079a0f3c5f78443099630a401f8c2508922fa42a68bff000a17048ec8a80807f00ac61385f50016103c61483cd088600fc0188bfe807f179424d402b801617d402a8c25084e015c5ff85eb00560f3422193b480570154612842700ae2ffc0aa80e100ea07a401f8bef082210140158c2d18461f1446d93350f76305c0ee8c0680af01540188c2480ab002c2fa85b70996)) (q (ReplayFast.packedGroup 6 0x2d22185c22322b10c260b8893301e60cb2181d1c3046109168e18244860309349028220834b26a4700402180420692054c0210151039601080e485d700849ea404f8042013a174c0210781026e010809a81e3008407842db804213ea142c02105090b5e010861c85ab00843ab42d380424fa202ec02100b90b3601086ac858f008455642bb80421d3a152c0210f010a8e010892c81b7008406d429780422d82068c02101a10a56010913a852300849eb428d80425082144c021136d0a0e01089ba850300845b3427b80422c4a13ac021151909ce0108bd884e300845c4426d804229ea135c02113b109a60108a2084cb00845384261804228d212bc02114c909560108a88849f008452b424d80421692123c021152108f60108b6c846f00845f2423580422f5a119c02106ed08be0108b3c845700842d5422980422b4a110c0210b4d05e662e8c4d02f2313a10cc2c50049035e10c889110d2088406b86fb12a200f438b806908fe1daa110c0bd1122497c1108979016d0886010905f12960a1210cc2191e25035e448886901ae035483c8a5f003207740928ff500e208842e68f2a844302ac9b7818681af224443480bd076a442c00c80fb016a0d3c4bc80d703ba1bec28d87e1030e02aa10cce0102fa393a08cc75f246e0ed2073c02101a2036c00590c30d1a173c2bf9029132616e43b2878d00261ffa04ec0ab043200840c08197032a268418f925f1896372408c80d101b615fc4d284430996002c914822d01ce027490b889a843300840c085c11b9e1a046e690c301a2036c2bf800b245203fc3ff4211a26e44548cc420d82b626120dcc1b91019082645f817f0c9107be37387050a7a07bc7f942079fe622cc43b882f0cee123c8688f810d92131a102c02f1471080e0418341103d080602689c883ff53542b441eb844e07ac1aa41fb82c23d9c4558ff30d7e1b048f9857280cb01946ba8cbb031638fa0fbc6930a021aca0f6c02f1489037e41b87df0aca4f9406f41cb84de0c520e3c87f20ee4d2a0d5c3b301b106162e6879882af055c33185cd2005055e955818502ae16b425f85cd0bda2cfc369852b172a4f3a0c2c5cd02ae16b497880470b5a12fc59f852b09621f820abc5cd02ad05ce3d38399109d055e2d692ab2672253c94a81ab2079053e37d94b482930f94994411785720df408b41418c9a1f8c30c4117895e3e7c2bb84af29c904160b08a5c81df09c45c940cf83da03ba02cc95d140e016465a40c18d52403205fc18302fa329a051cee119c6060c71d4065957a05fc16d405ba58a4a9c463404981964e2a01bc0210ee500b601085a700161692010c02d017e1c0401b85910d42028c01081170df60dc43a287711db201942c1814f2026041445f40218592008402480a3017e00dc2c8802d0e021dc402d82d906ae3b6405f802d0e0202ac0a080c12159016e3b88049014602fc01b85910d4200b4516805b1db228a48ec80ce80b702fc0169305118221dc3e680370b221a841ab8373138e0a8433d86f304d5012605180370b2200b405f87010ada16743b880ab02924694a4f837307560ea44e38043054219ec024805b249101260248562829302fc350802d0e020e0c10b82d920260d5c45e8f831ee2056c87140cf8dd61c0439584ab2606052459940a38712033c05189c8819f19ec01680bf006e164438084650931028e1c480bf0ea620e40c24037871202fc01b898d095100de01b8223071e033a026c0f5139900de016804d022e1bac05f877101560e243808037029e168498288bf106e028c29e81ad096e0d8a051c6eb0e021c8431a80a2806f02fc349817306e626641ab8689005a013408b8771015647640ab90ad0b3a10ec9828037117e22f431b88371ee22cd45078a1d056e0854353833d02b608820b9c0bf1db2053c016804d022e1dc43498157125242b20abc6eb01561c0406084ab16e1013601680bf0ee202ac3808371235e01343a28ed9029e42b498284ab15250416341802d017e1c048ec872709b60c5c08281ca809b013405f41498d921b2c3274141829e02fe3b681570eda16a434481410b423b64411877107360ea4233835713b6437c03e9307041206c49b081a702e602fc33482950b2105063b8814914ce00b42268273028105260a485a11046010a0a4c27308ad05064268b0a805b1db4547876d028200b40a489d706e624a20a4c02d0eda08b450f838b2096230445e87d51ee2055c52287450d1216746e3836914aa1d4458a86d51ed216420a0c157148900b67dc802d00ca046a016c76d151e01940168a7902820dcc5228ed914c6287c3788a090e920dd20a0c1411c5621543c54141a32622f47b88a631b8e29140a4856e805b1a4c3b88a810cf2124c53c8e2b038e10cc82b8f1f0d362154413802d082244844c084510ae2170c91d8877012a1b2406281410dfa2cb414f81f9042208bc9088f8d126107d60178a3e83d301340f441f399d2322c1698ccc83e30b449b48d5283df171445a41ed84ea335c1368ce283d708a401241e9805e29220eec817147503062559147113a20d437491d9002e0efc80c80c109aa07ec15b82bb24c1076625b898a83ab470c8be41c78866124ca338980837b20d44088f57116245220ddc06b040106e67478e8905aa3bda0d4cd431a7209bc64440d9843a06e440f80d9043a) (q (ReplayFast.packedGroup 6 0x1b9c7f988ab20b203541ae80771ef603d2086d059086e41d42ba86c9066a057206ac56d0df60cbc513825908da06b40ec8a2880f701ec513946f019b012408a832f00ee1bec1ab9027145a055c0d690c9117e20dc342886714524f9c5bd84d6819301247bd811480f71dbc18288d500ee0d740268049022a07747bd845702422364a16807a809b271400b804c815342b452e407b8e021b9c33b81f705da240c4f28491091a2eb203bc02f01e228941ae89c9040a1b9c024811503d23fcc4598877020250b43ec405789fe047c29e800112a2134a024c2c9050a0d5c02b835b009228c403b82910dd6426a03bd1a505921a9438a802f144a1a3451380770ede02ac8118a2d1c2649ec7f483a101fe06ba03bca270dd600bc5128001035a040402ec677114e09445168fdb1451015e024825504c2015c1bc805d05220e4c1348591002e09e410b82570fe60fdc0ad828d20e203c202bc04904aa0b24142835705b6157c13080570ede02ac2c88171049e0a341c080b11956123c86a8e0480cb1be41f1873b114613ca02bc76f01561a947cd87330b6603c41278265000212b4346853d0b221ec4a63404985920124164861300ae00ec14882850dd64ea40e889610b22075c04d40578dd619dc02b85072879015e16480498636026a01dc2550c6e012434982690076045418d85508093095431b86eb022a00ee3a9826905b63e2476a4027805e015c504803b143e0ad42c88367148a019453c838700922a043b781570b2a009c537871d080e22fc461811f02b61f943d681cb0325012601d8367053e087452284e100ca29e49cc92c50d1a1f3c2ec8057141209d43778591143e0e1c1b3821d09c209d46d88a8f07220bbc52a80490eca123c792406580ae282413a86ef0b2201941038a5480cb015c5048a1f04ea1bbc2c88a810ede458c547405786d600ee4eb800380060a842c840278d8e2a3a001c27b004209ec03d800306ae009c02b8077075e00ec06a91bb015100ee1168357019a2824138935d007620c403282cf01910336116862f06ae059411840c99c42361c0bf8cca80ef009c13d807b1dbd015e013800306ae09ec03d822d0cf60ecc1d88ec1006e17b42f7819d151e09d448089050152015c76e8edb237611ac1af80c90b46240a013c3a30742009a01dc3570075009e13d839700060d5c1cf80270077470c59d8a0906be09d2013c27b006e16fc1cf800300ee38b46b98135019a175c2e98e351c6e104c013939909ba287c08f83070aae38a442385d9251a387a013c1350076043462880270476387c2ec8e29154e0ca2066cd730ef64e64628823b1c3e17647148307143d01de778839f04f600dc2eb85d3026e01dc55b8d9b02fe43ec66f407784f600dc2e98eed04f600dc2df80cd03321ed484e800300f619ec2ab8a1f023e1c4c6ca807705120a0c11b83cb120501de0cc87b50fd20d7c2c88b450656074c457400384f601ec116817b073606cc01b85d70ba6176c1cf83a10b7e3b447698ebf000638bc066814303321ed43f4909d0aae13fc0968d97023e08f45b78aed00ee0c9a0bdcb311d9618bc1d98faf1c9633ac949817b207a37e203dd31700f62c720d9c39b07423b5a03bc2130d2e0a8433d8f770dde22cc11f94970faa21dc0d981b50e1209dc57786b7125e01dc0ed427186be0d64138427b84f60ccc2c8821305421dbc540867b143e02a452a837b07f20cda13dc59104f61dbc540828114de2954150867b0f2e220c3be8275146609447bb803114c6233c504428194661c5c46f8a091502295410982a10cf61e5c058888311021df43e88f7722ee0e1c11e427b87220e843b4839b0b2228cc13a82a106ba3b5a139c6fb0a35079e0189134830300c48f4410785ae297206ed10d1e9a442a05fc59b017e37542cd80bf031232e2018c76f00c200c40f38107143e271406e87150dfe06041b28269143a27dc7bb88b1106e18dc59241078062041c29e8a1e83031b6ca3d87170ec21d8c794834f2342373c0c0818b1cea4d4468341e78db608ba0f2ca1f0086284c59c8a1081bb1c5c0004041a6c64eac27b40318722041c38a87170db21b440f2876103ce4134028804101ba16249ae86630e8e0eac28883a7243a318c0184041953601049b2830d1e55010601881e300e62e1c1ff804083cf0e443b081e50db61c5490a834f044e079c1d489dd0b2107963b086db045e0e4436c828106ca07944278227052a2b5411041e585020e440838717068e0eac1d381e50d520ea414c878704e60a6c8744273a09a09ca0f2c2810e2e41341d58391020e1c540f2827b155d079682681e5170e4a5c139428187221b6c08387171ed2468408f8dbb04f70e1c2c84273830e02749a242358f3e2682117c3910ffd08a618590fb06a9041e11487150e2e1b6c1c887ff020e27145688acf0dce19dc31b907d152e51ec8d78357153e238439e41078e2e29bc38a871714da1c5c50b8229020e2be42c841078dce1c5c36d947b235e0d5c8798a17020e22c418d94a084531c5c36d827307221ffc114831f045e1bac15d87150e2e08d414082730dfe18dc348867b27fe4ea4947881904f50c7e38b86db07221ffc1148715046a0a0413991af15f209ea18bc6e326d644c4307431585822bda06fc6f901bd0c460eb869d06450966257907510a220f412c92531192) (ReplayFast.packedGroup 6 0x47200ec07d038a0f8c34286f90a0a00a409882c1097a4b44081401b8fde413490a400f8e2e1dac335865f1f361dbc399800f00360074284841b05f6029c0558fd5069a083c28840a781ae1ccc38b876b0cbe19ac00e84b7174614b200ec4b7015e15741da825d05be2c0200dc0d7001e1c5c3b5866b1f361dbc00e8119233e006c7ea834d28161b541da824b2575006e3b7801d183a41ec22680a703fe035c00787170036020c7cd8177114a03e44a940a7803a035c007871700363e6c0538ba3282e254a053c76f01ae003c00e8c1d1de63e6c08c87170ed619ac5cf834c803b035c00787170036020c3b5866b0a5a03e469a935d1faa037409b83b480371b8426184bf22c205d2007c00f0dc2458425f817101ad003e7cd87170ed62d0c00780a7003a006c0a082af0cd2197c3b780e3128a14cc0a584a301921dbc115812c81c71dbc22687170ed63e6ca3880e31f6e0bec965822a82830ab438b8733096e02bca3882fb07fa107c59186fb22120b9c5ae40af8aba156c25140a79f36035c38b876b0d522d0c1d782af2222003c334865f015e070c09b80a70296054408d8114814f129c15682af0946029c85988050a6504de25382af075e1c5c3b5865f01ae3e6c3b7852d28e203e47db82fb004a0fd47ec84a321de0514226864b053a04541688daa826b00c4882409f8dc2455c594881f076a49b404f83310322004a085cc13021504b63b7879f2011038e1d985110a52038c7db4121865a0e5a08dcaf5011f37b4168808e81370134169809b02420a5a08bc2bd05e5014e02982f10229039608b8147033e034c1d180e51e5634240c48e1a822f0e8c4fc80e581ca09340b980408167086c270401981a645bc00c80b2821b25e4059410999da06a41688ce71d4a09bc76240ed96760e748de40df86ba0fb206ac089209d033626489c48193108c5c6407b927e2b6a020c0410359013e1298e76800f2a3c12386770df601040d6804d0dce013c4ed82eb042a43cc45988b1115621b441b8f991446115c19b84b717a640ac545871114b207a453e815d0016492c003404f848e1b9c33b80cd00990106020807b048e2a3c373804f009a19dc06480cd85fa164451184570c4e0ae47bd80770c49032603d8041151e091c027804d022a0b4c12d88b10d0e288c06f845681031a348a781c1004901ee385804d00f616441c186a12026230443b804f008203241b782db126e19dc25981cd019a043c04040cd8d16058a064c04d022a0b64024829680f7010416d804f009a01ec32a82fd022901ee03d8041006d01ee38580410d260b6c08d867700f6092201dc03b04e902362658057805e0802027c05713ae0104026804f009a015c0208a8f15e2287a02bc041009a0b6c479804f0dce19fc02b854b1445015e3738705024225d450940418202010402b8269143e07bc50c4057808209a402080570ada284c017825114222854a4481e480af01040268591124a04541c08677143e1b9c382853d21ae1abc7f98a1d285a22cc3528715011a2712020c04d05720df4066867701aa164402b86e70082189202bc0cd009a035402b81010b220844531821714aa07b4058820d20e1015e02680d5019a015c2c881fb14f1015e02682b906fa047c06680d50b2205c406486770dce0504312811506ae1dbc02b80aa819319dc27f80010ede02ac07686e70a7a18940648db681ab033408f8713009a0df415c84ff00021cbc1c9876f015603540b880ed0dce050429e81170a9604546db89d106de2542076c4ff14f2058417c80c91ac903562b680cd0ede02ac108802f01aa291453194890085035601780cd07261dbc0558211023e01341be84ff00021b9c0a0853d0082152c08a8f0f06de0802066c11f009a0df427f8001019a0e4c13a876f015614f46db812d209a48bc095801908a625b2066c04d0b221dbc05580cd0d2e085c38982b9049e03c424780b10622261413f825502b6074435287150c6641c41f38257090620fc7ce40cd84da0a340e38437049d03261ab835b12a20452054c02d1e2101760b8828d1bb10136026805d020228da02eca2714660174130804d019a02aa02ec04d015651bc1308a330dce02a439f404d946601340178a24809b289c13086e7009a4334516404d84c21b9c02e8a37009a10ec13086e700ba28dc2df83b90b320424514405d84c228cc3808a2700ba26f4512405d84c2289c34f8755117a1df40648a2d206e474402e89c6819303242b6805d00850326519826114521bb451389bd272e289445e805d0efa47444e3405d946603248378f7b022a22fc41b805c81930984514868d045a469451385bf23b21c043739397160e231445f81bd106e1c9c26d8b05127e03b4168815e815322ac7ab906e80bb437c31a9462808301ec05586e700ee012408a86fb01aa01041978a27145a2b84026c1ad00020172020c07706ba013403b80d5019202a43738049022a1beca44859100822b844af82b32056056c7f990831fed010603d80ab01aa0d7402080c9015201dca44843b0e661b9c0248115035a0f2488c87951ef21a9438a912d13c64d6a064c07701aa0324021404180ee012408a86fb06ae272c5279489093e166425c9071299201048178a4d0002284c02b91a281ab01ec05586e70cee012408a8ff31156416406a810d093e012408a807b0156)))) (q (q (ReplayFast.packedGroup 6 0x2242012c3ab1bcd006e09d92f48013013408a8029032a0024012801b01561f6c12d88b500621dfc17a8a588037006c0044025808200240ab8009005204540268041009200941234049832a16cc38b916d0b2203c41278fe902b6063a004c029022a01340b88009051a09b413a80490676091c3b780ab20aa012c127944b091e37ea004c029022a01341ad91ad115641647cc8053015641543ed892b14fa012ca268009149e00b42478f14805300a402880538ede013408a82b70136077416d86ef0cee46b489588ab28b211aca664051803600a60208029097e04540268051004a091c2d9871722da09d42c886eb00920e0434b88970fea1fcc43688371fba095413c8268804b04540268313117a3dc41c2805302b6009487f40538156093c24780f10626230c3bf907104ae170c8ec827480a300a4055804d022a0adc377835b0fb619dc8d68925116622c445588770fbe3e6416e8031122a00bc52c8a49091e1f643cb81f900a241c453390010fa615142a481970fba037c0be928080a319dc026815b03ba44aa018c115009a24942c89095008100a608a804d008200a4018835b0fb646b449288ab0b2241647cc892b0c2e29f2018c04d02e20454146826d0062038c1234031809a010438b916d04ea1644024838123c500a60268115009600a40b880ab009a010401894350c8614540288009015200b4726817d1bfd01460b8804d051a0174127826d1bf2118c0c18695086e12048699372809702ac026811506ae08cc0188009051a093c136804b10563dc487f837d04d1012e21b848f0d2a463408c81fd0b2100260178733235a249445988ab0b2220bc82c8f9900121aa449580ad149e28fc34a929d085a0462018c03128b2091c53e87f7026646b2018c2b70fb60a344d6402986b6009602482748037055c02040118b220a84135400f806e000600780010b21003e1c8800f269a46bc008816b004a0fcc00d402592f202d200dc391001e4d34008947b29521fbc0c0857f046100460c091af001e51ec1628391269a48a41f980c1075e012a007c76f235e1aa41c883a907562e741d3836700c20304031811526c2003c7a98787002200b406a92290afa02740798988802306043c38115295215fc0b480b50afa01a40948113013a2622007c76f173a0eac1c8800f2602006c3fd83c920e2126c3cf8096801f46bc35483910752018c1b393610ede04541d383ab005a003c24d833923861e7c223400fa35e485416286d50722089c35480ba801b0b0c10c400180220ea41c883b30ede099c018873700020b14759834f0f5203e407e824d0461000600883a9075e00a41d983910ede099c006806d00e20ac48dd8113045e3e3c36a80250096003c391800100a20f8403c4051889a09342884025845e1b5434383911f1e0874039807126ba1cdc0b5840100fe3f1404283d50d4a4fe482480ae801b00441d48391075e00a4006935d0ede014c0b5840126de009402d822f20161b54352876516e601441ed83d90455016e1c8801107524d740b58025075e099c3d4802907661dbc018862f0f5e049402d834d0daa2b0c11a40858ce6184430586a510d6063202dc6650cd61dac2bf89a128d61e7a006d35d1f1e0d3c1a8800d10621b545504053872200441d4935d04ce0ebc01483b3006240a493587a9069a1b54025876b1f360ff432f93b11fb20a3c3058001234220c4251815929f213c4033404ba4d60d3436a816f01224d7439b876501763ed408a80d110620c0c0dc4029872200c40f39117029a0c22011c6410c290046011804b07560ec41c8801105421dbc0188737230a016c0149117069e040c36a89c516a20e1c029402987220eac9ae83b100520cb40e781150372036c00580d080b71dbc011918520aa012c1c883ab26ba0ec400882a104ce00c43b5813503ce48b4a2681e1129e271457180ef02aa0a8a025c3ab072208bc7c780d9058a1d9402d93f3103d008e1c880110ede00c402580850ed619ac04f8023069a0d545ce80f90542271409280ab0e960e1c0c3402380621dac3358f9b0e6e1b5416287ef12d6146c01e91c301ba2cac038874b076a11341fe8511068a008c126409f845e0d9c00787ee810b099c008802700960a843b78737010a0ed449386d50bf102165ce836706ca018408a8085013e274498089430631027e1359023139502161b3826b0dce0a940308b9d06ae056c87d808513a23f8c4908200810b15fc2d989430cc1012e008804b0c360a84042809f138a0e1c4ab409f9f3608bc1b3800f013d021630d80e70461012e00882a10ede099c86a90fb1f1e025c0aa80aa8023099c05180bf0ed2004448590fb010900463b4876f04ce0eac1d8801101a646ea008d18504ce4d740ef804b01de0474008802916760452014cf5500523e82008c2c905a23d54008411d9d8236540c58cd8817f1dbc05f83ab230a0e441d881e726ba036409a81cf1eaa13ac08a40bf8146099c04390fb0ef5028e133812d017e0e4408e80a2817f1da43b2812d0e6e1dbc1338935023a02fc826903d01f216cc05588870e9649ac924867304421a34016412d87560e4402a411d845202dc36a806900790466247848082073e3c0d140e9841606ea071c385025d004624b8010819312f418a40c1872a0302057c43f01d1029e370825e80fb083c7b940298062) (ReplayFast.packedGroup 6 0x7ec00d835703da16443468958803b058400d835d13ad006600283a300161dbc00f801d000a173479581890032342200fc01f004a00a401f4025800a007c02c80d3004a14d400e800b06ae297c0048357009a01040b08157248209b41ae83b121ee2742012c005001617b401283a313a900960028025073a002c00285ed238600941cc82cb00ba0452012c00b000a17b400e876f1e52062468380198032077200ec01f003a0164005876f000a06740ca8e0b004a297c0ee401d800a007c00e80090756015200ec005003a470c03086fb0066002c00f876f076648bc8b780fb25a21c6401883a505ee3ea414986271c1500ce00f80050032002401480318762256a014c3ab0009006600c82230061007e1d18004803b002c002801d0e6e013439a873318662ff41c286aa803b1cdc0208009076217b41cc895b0071001600580050e6e1b7c05e800907360e7c7e380412386011c01c40058016007c002801d009d007e00e800b044a011c8c3401d803a470c00f800a803b0074014800b008e00240ab86fb000a45f43b78007005b0b6c259846b112500a6014802d10d20e3c86a402d80520074007802d058a0af4092910b022a01bc86a9131071e1434713817d18e100b6007802d0a3e149c190944901160b1c1a9402d808a0c2c0314029803a002c02387e0803b002c00e801f8b9a0b9200ec01d0016461c3f0401d803a0024185801f00520e3c09340298016032c172401fa44621a200ec00b003a007c2f88041057a00a4434828b0cca4822014c041235e049a00fc04b003b1734005c00b00121bec01a801d00664b44014801f23860144055804d008200b48be8511009e017c24e85291532386c5be810480bf497c02080090df64b448e1891f09be2ddc7e880370ed6442c02f402d808202ac00486fb0442093401684b709f24424346830108b6117c8158065030e1d9c14380a68067002c36c86db00121bec020898b006d00a600580090df6007401a851a8017007c00580290066007409387ef044625f2019c03300d612dc00f801d23860144111838f06aa224402286d50a3213e482d8895044211a4131403380160124028802d000218e4019800a80d7002c00f8051049a39dc70d817d00670e6c795400b80020ccc00f801d2386014406b8379074200cc005824d009e497c7788e771ab6386c78d881f18fe04e40758239138a09ac4e689d113b6057c38682e28067007402887ef06a61edc10e802c8017007c06b839f003e035c1d0905f003a470c028832d001600cc007806b016e00b4027400b8a62007401a91c300a21b54162851b03aa01f4110830107ae02cc0054033a58e417c0ef801f003a470c19680d7074200041a9800f034e007c00e91c3266e035c1bc81150b2200cc0f9401f803a007c1d583a300a901861b280ec803f007401a80e5028e03dc8c28009076604ac092801f01f64ba40f1805d0526033c2c8405d873a0e644ad403d8df600f201ac73700a20ef45e38bfc803b018401a800900ba0144036801d219e038408881531f8e416c03c845f04410076036806100ba00d4004805107460ec402c80d30c12497ca0f8fc70db6416c00e822080db0eac030c05d006a0024064805110d201841d0834b0736089492f808710d201b43468b4716860a2c032406d844a497c0bc81a5047203d2032c47302da19ca030c22105c900d601a800f00c1018e1cd835280c30b94028802c806b00d41d1805d10d201640698609283e2e3c5cb924103d500d6000805100c2417c01a83a100c6089492f881f005a0b92031c00100c2417c1d1803581ae016401a91ba80c30e6c1d5886880bb0144072824d05c901462208041088200244af8036808b0a3c1858354806b034c034812b0b760162018c94f1e9a45ba007c0c700ba02e401883a10092207c02e80310742012410e806d008a0174018800f00a200d41d1804906d608742e6806124663a447dd806900ca0292030c157209a05a4063859100920dac08a811b110e00bc030820503da284451e80b10636047c64a406180920dac08a811b0bae1734050846f07be018201ac349006901460188045069200d406380492566077c0228f4b012600c41d0859106d6045402880d9011e266a028c04906d600c41d0800f018e01147a5805080c3066c03a85d302b101462e78050808b017401883a10092003c1b5821d06a64b1c0068061008a01c403980a50c02018a039c2c50dc21b6c36a836b0e6e1a34463843907b23e8c18b4071809201b603581c91151017601883a10092003c02e8061a4be207a02ec04900ba0e84030839f00c7012410e8353018e0dac39b85cd0db61b540288f490489014608a80510bb206e2030cb4702cd01761d082028063000406386390092003c1b58f8f0ffe0b1401885cf110e017404480830bb6175c23a82310b9e149433a820480bb0b140b7810d02ae46842e782c526ba000431c859100ba175c401405d805e08145088bbb147900c63ff82c50dc201249ae8f8f001e00c40c2816e80630004063863900923c4c3ff82c51f1e0dac08a8089035600c44ab81f11df900ce0588a1314b2295418d91f9041200ca02dc8c1117a21b43be91ad05d1014e5378265111629ca028c11502121642018d10b00620e7c4ab404986de0122025c27305c901261b38008806324e428540298736)) (q (ReplayFast.packedGroup 5 0xb4479830503d246c40914005802200143b782da800b0044020804d0026091c13a80150ed20e8c0028269002e095ca4080f0802b00440208013048e093c00a8591009a00240588381003e09b498085b329d9007e2b68161003e007200ac0110082013400483932952093c00e828d003d004e3a9803680230004123800f002616441358213002200a2009d1af001300240078031022a00948d688ab1eae004c2c88015208a271400a80130b221a5c0188025054a497400140158026164434b8115006200948d688b310ee0a94004800113b60a8435b84870f9a090c04a8021005e2964524801519a229f2009c009000200ac012803700420e3c0178a5914921a14011800d25562d0421d85db2a0e004a011c0090002045415280231536259c56a8a6680571a4c0188025054a49740128115006246b44558f5708d6504c52a402584ea09ac01285910012000412387010055009608a827500120004123803b04460e3c01283a904d24b3c15a831b03a24c1445f87e507160c3a018c009000200d401c82d5006600c201cc00f001100d60048001006e002400081150062055c007835f0cee274409e82d4806704541af8009001e275c4e7808d019a2732018c0090002003c16a82750076002400082d50e020d5c13580250b2200ae8ff838d11821f5458a824e805309a43f5824e804b00241c78f6920be1a9c9ae86d501fe02ec07840138b9e004c1c7804080470a9453e826d14f21bdc4e84013805e010400782a5000216f42b68b410b0e05ac2eb85d3235e045400981ed040a03c452489c90d2a23ea009c041235e088c0078043270a008c0d08013075e03a45fc4023808246bc08a80010e3a088c007835707520a6459782930d1e4a7c0e8805305c2016c03486210eaa483c5e5802280273da41da8013209a0aa408582ab07a6056403a400d805600640b58169004a173401492f1001900961d180248057055c0128009003206fc28b802b1f4200942e683b107563f1c37082c10f3100ae00486fb0b260522014c0250b9a0eac34c834c804b055c3b78025003200a402090fb0112173400c92f1005500a6012925f00321e1c0148595002900a61ab802f01e20b341028a490d2a497452240258b9a019c8268018800b05c4002401f820200040b880190e6616fc24785b50e2e442481580251c0a007c3a5870f219e09cc30d40258ed2006200fc7171c0a1d2c867803d0a5e2ddc30d401d8ede007400d844d003e0094226801b109a095a012c44d049e007e0b086770dce43347f18a4a803b0004083801b14ba005c5a9801b14ba1ba43b791d92002113200dc2750002013453c801d02c2) (q (ReplayFast.packedGroup 4 0x47fc45e877d000a003457d8a6e801b001c0048003008246bc2c8879323fe22f43be8005001a2bec50f400d800601040078007001246bc2c8811f001a009c15084c900ad00360018041001246bc2e6863906ca25446cf804106ca25441d08db8800f00240018041235e18e41b2895114e6288c08f80370b9a36e40018041001246bc2c88037001e276c1508005151e1b9c2df8a2314e6047c48a891106ca254433b83a3073e0e846b981171b2a2fc40d885d9063a363417f80070186367453e85d30019001e09f821305421c7c2a08aef2142220c06287cb0481000e0048021006e055c003804d065e1cdc00791af06ca18e42c892b3257a000c5478a2313b62be41508a8b10760e8c1cf83a10242470c99b9410800716440238157000a11ac8ff88c1117e1f343ea8877106e004400c815b000602644e840038032164434b85bf000a19dc004867d05422bbc00186b704fa18f4373848700f61f8443983a3061100462c891ff118221dc3ea800902ae001437d851d005e00445778b15000618d431b863114a50046100914d13a1001e01b80470012055c01080050666001c34983850d7600442c886fb005a23cc0f484b709ee12ec0878049054e0202008c0090666001c1c2919311821f5400286930d7600dc0238157004219dc0db821706ae) (ReplayFast.packedGroup 3 0xe000c0008041009a1ccc00280090df6002c3b285b3003a076415982bf058240ac00688e513c203d2006c0090006000402086fb009a002c2d9801d03b20afc00382c107861ccc00d8765000a16440fd804314321a34339907d043e2b0453b400b800600043b7800d02e2002a006c00300020134020871722da164410b8007000a002437d8fe924f652040ad82b320560cfc8418bb6800f0024001800100821bec00381d920560acc026876f0156001433b81ed040a1b9c03b90cd225607d40ad85b30eb5001e001876f0456000c0008041009a00240a7801c800700dc0018041001246bc2c880070f26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33026 : (runProg 6 (evenMask 217) (s33026,get4 s33026 0) p33026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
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
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h47 h56 h64 h78 h79 h91 h96 h103 h114 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s33026 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),(R (R Z4790 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1816 u103 103),Z6329,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u114 Z2601 114),(R Z7359 u47 47),(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R u65 Z202 65),Z3826,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1158,(R (R (R Z4886 u14 14) u78 78) u124 124),Z1158,Z1158⟩,⟨(R Z2001 u47 47),Z6888,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2763 53),Z7503,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4037 u14 14) u78 78) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1344,(R Z5258 u103 103),Z1344,Z1344⟩,⟨Z2191,(R Z7024 u47 47),Z2191,Z2191⟩,⟨(R u57 Z3000 57),Z7712,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4414,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1567 15),Z5565,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2328,(R Z7198 u46 46),Z2328,Z2328⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1857 68),Z6537,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2646,Z7402,Z2646,Z2646⟩⟩,⟨⟨Z270,Z3860,Z270,Z270⟩,⟨(R u56 Z1186 56),Z5081,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6914 u47 47),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u53 Z2821 53),Z7576,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z517,Z4143,Z517,Z517⟩,⟨Z1409,(R Z5352 u103 103),Z1409,Z1409⟩,⟨Z2232,Z7075,Z2232,Z2232⟩,⟨(R Z3073 u64 64),Z7782,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4577 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5673,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2391,(R Z7235 u47 47),Z2391,Z2391⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3722,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1099,(R (R Z4842 u14 14) u78 78),Z1099,Z1099⟩,⟨(R u117 Z1917 117),Z6719,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u114 Z2695 114),Z7438,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u4 Z340 4),Z3884,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),(R (R Z5145 u103 103) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),Z6940,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2918 57),Z7634,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4218,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1476,Z5398,Z1476,Z1476⟩,⟨Z2250,Z7112,Z2250,Z2250⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7840 u47 47),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z895,(R (R Z4751 u14 14) u78 78),Z895,Z895⟩,⟨(R u65 Z1698 65),(R (R Z5751 u103 103) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,(R Z7269 u47 47),Z2472,Z2472⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3761,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1126,(R (R Z4863 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1963,(R Z6803 u47 47),Z1963,Z1963⟩,⟨(R u117 Z2739 117),(R Z7465 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4002 u14 14) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1317,Z5201,Z1317,Z1317⟩,⟨Z2166,(R Z6978 u46 46),Z2166,Z2166⟩,⟨(R u121 Z2944 121),(R Z7657 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4306,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5473 u91 91),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2275,Z7177,Z2275,Z2275⟩,(R u128 Z3243 128)⟩,⟨⟨Z966,(R (R Z4770 u14 14) u78 78),Z966,Z966⟩,⟨(R u114 Z1752 114),(R Z5835 u124 124),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2493,Z7301,Z2493,Z2493⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),Z6409,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7366 u46 46),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u65 Z212 65),Z3830,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1167,(R (R Z4896 u14 14) u78 78),Z1167,Z1167⟩,⟨Z2032,(R Z6897 u46 46),Z2032,Z2032⟩,⟨(R u117 Z2787 117),(R Z7518 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4041 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1351,Z5269,Z1351,Z1351⟩,⟨(R Z2215 u47 47),(R (R Z7031 u46 46) u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3010 57),(R Z7723 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z719 15),Z4478,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1571,(R Z5584 u124 124),Z1571,Z1571⟩,⟨Z2342,Z7209,Z2342,Z2342⟩,Z3355⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3680,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4816 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1863 68),(R Z6553 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2658,Z7411,Z2658,Z2658⟩⟩,⟨⟨(R Z279 u78 78),Z3868,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 Z1213 96),(R Z5093 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2086 57),Z6921,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2847 117),Z7588,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z543 u91 91),Z4161,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1419 u32 32),Z5358,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2236,Z7080,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7788 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4609 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5684 u124 124),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R Z2399 u78 78),(R Z7244 u46 46),(R Z2399 u78 78),(R Z2399 u78 78)⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3730,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1108,(R (R Z4848 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1937,Z6755,Z1937,Z1937⟩,⟨(R u53 Z2722 53),Z7442,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3978 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1288,Z5152,Z1288,Z1288⟩,⟨Z2131,Z6944,Z2131,Z2131⟩,⟨(R u57 Z2926 57),Z7641,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4234,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1485,(R Z5445 u91 91),Z1485,Z1485⟩,⟨Z2255,(R Z7124 u46 46),Z2255,Z2255⟩,(R u128 Z3198 128)⟩,⟨⟨(R u114 Z903 114),(R (R Z4756 u14 14) u78 78),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1723,Z5769,Z1723,Z1723⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7279 u46 46),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3786,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1130,(R (R Z4868 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1967,(R Z6826 u47 47),Z1967,Z1967⟩,⟨(R u117 Z2744 117),Z7472,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4007 u14 14) u78 78) u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,(R Z5213 u91 91),Z1328,Z1328⟩,⟨Z2175,(R Z6989 u47 47),Z2175,Z2175⟩,⟨(R u57 Z2949 57),(R Z7675 u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z644,(R (R Z4326 u91 91) u103 103),Z644,Z644⟩,⟨(R u96 Z1530 96),(R (R Z5485 u91 91) u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2293 u124 124),Z7182,(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R u128 Z3247 128)⟩,⟨⟨Z970,(R (R Z4775 u14 14) u78 78),Z970,Z970⟩,⟨Z1770,Z5989,Z1770,Z1770⟩,⟨(R u128 Z2497 128),Z7305,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1023,Z1023⟩,⟨(R u4 Z1834 4),Z6456,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7377,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u65 Z219 65),Z3835,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1175,(R (R Z4903 u14 14) u78 78),Z1175,Z1175⟩,⟨(R u56 Z2040 56),Z6904,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z7528 u47 47),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨Z482,(R (R Z4045 u14 14) u78 78),Z482,Z482⟩,⟨Z1364,(R Z5282 u124 124),Z1364,Z1364⟩,⟨Z2220,Z7042,Z2220,Z2220⟩,⟨(R u57 Z3014 57),(R Z7737 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4510,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u96 Z1583 96),(R Z5656 u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2347,(R Z7223 u46 46),Z2347,Z2347⟩,Z3375⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3686,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1082,(R (R Z4821 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u53 Z1877 53),(R Z6585 u46 46),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2663 u113 113),Z7425,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u15 Z301 15),Z3876,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1231 u120 120),Z5129,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u57 Z2097 57),Z6927,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u56 Z2878 56),Z7599,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4179 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5371 u103 103),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2240,Z7089,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7810,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z864,(R Z4638 u124 124),Z864,Z864⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5699 u124 124),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2433,(R Z7253 u46 46),Z2433,Z2433⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3737,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1118,(R (R (R Z4852 u14 14) u78 78) u103 103),Z1118,Z1118⟩,⟨(R Z1948 u46 46),Z6781,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2727 53),Z7455,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z3986 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1300,(R Z5162 u124 124),Z1300,Z1300⟩,⟨Z2152,Z6962,Z2152,Z2152⟩,⟨(R u121 Z2930 121),Z7646,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4266,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1497,(R (R Z5454 u91 91) u103 103),Z1497,Z1497⟩,⟨Z2261,Z7139,Z2261,Z2261⟩,Z3209⟩,⟨⟨Z917,(R (R Z4760 u14 14) u78 78),Z917,Z917⟩,⟨(R Z1738 u50 50),(R Z5793 u124 124),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2485,(R (R Z7287 u46 46) u47 47),Z2485,Z2485⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3794,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1137,(R (R Z4874 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1972,(R Z6845 u47 47),Z1972,Z1972⟩,⟨(R u117 Z2751 117),Z7477,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4012 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1335,Z5228,Z1335,Z1335⟩,⟨Z2180,Z7003,Z2180,Z2180⟩,⟨(R u57 Z2956 57),(R (R Z7682 u46 46) u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4360 u91 91) u124 124),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1539 96),(R Z5521 u103 103),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2316 u46 46) u47 47),Z7186,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4781 u14 14) u78 78) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,Z6185,Z1789,Z1789⟩,⟨Z2502,Z7337,Z2502,Z2502⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4805 u14 14) u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1848 68),Z6509,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2635,(R Z7389 u47 47),Z2635,Z2635⟩⟩,⟨⟨(R Z250 u14 14),Z3841,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1179,Z5076,Z1179,Z1179⟩,⟨Z2052,Z6910,Z2052,Z2052⟩,⟨(R u53 Z2817 53),Z7567,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z491 u78 78),Z4122,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1396,Z5293,Z1396,Z1396⟩,⟨Z2224,(R Z7065 u47 47),Z2224,Z2224⟩,⟨(R u121 Z3039 121),(R Z7760 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4556,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1635 96),Z5664,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2379,Z7229,Z2379,Z2379⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3716,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,(R (R (R Z4838 u14 14) u78 78) u103 103),Z1090,Z1090⟩,⟨(R u117 Z1903 117),(R Z6661 u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 Z2672 56),(R Z7430 u46 46),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3880,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u57 Z1248 57),(R Z5135 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z6934,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u56 Z2885 56) u64 64),(R Z7620 u47 47),(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4198,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1470,Z5380,Z1470,Z1470⟩,⟨Z2245,(R Z7103 u46 46),Z2245,Z2245⟩,⟨Z3158,(R Z7833 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R Z887 u50 50),(R Z4722 u124 124),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1680,(R Z5716 u103 103),Z1680,Z1680⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z7261 u46 46),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3756,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1122,(R (R (R Z4858 u14 14) u78 78) u103 103),Z1122,Z1122⟩,⟨Z1954,Z6787,Z1954,Z1954⟩,⟨(R u53 Z2732 53),Z7459,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1311,Z5171,Z1311,Z1311⟩,⟨(R Z2161 u46 46),Z6971,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2937 121),Z7650,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z595,Z4282,Z595,Z595⟩,⟨Z1505,(R Z5464 u91 91),Z1505,Z1505⟩,⟨Z2269,(R Z7164 u47 47),Z2269,Z2269⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z940,(R (R Z4766 u14 14) u78 78),Z940,Z940⟩,⟨(R u114 Z1744 114),(R Z5814 u124 124),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2489,Z7297,Z2489,Z2489⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3801,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1152,(R (R (R Z4880 u14 14) u78 78) u124 124),Z1152,Z1152⟩,⟨Z1976,Z6861,Z1976,Z1976⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z7484 u46 46),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4021 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1339,Z5250,Z1339,Z1339⟩,⟨Z2186,Z7007,Z2186,Z2186⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7699,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4382,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1553,(R Z5541 u103 103),Z1553,Z1553⟩,⟨(R Z2321 u47 47),Z7193,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3323⟩,⟨⟨(R u4 Z989 4),(R (R Z4785 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1805,(R Z6224 u47 47),Z1805,Z1805⟩,⟨(R u114 Z2597 114),Z7353,(R u114 Z2597 114),(R u114 Z2597 114)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1006 68),(R (R Z4791 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1818,(R Z6333 u46 46),Z1818,Z1818⟩,⟨(R u114 Z2602 114),Z7362,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u65 Z206 65),Z3827,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1161,(R (R Z4887 u14 14) u78 78),Z1161,Z1161⟩,⟨(R Z2002 u47 47),Z6889,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7509 u47 47),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z436,(R (R (R Z4038 u14 14) u78 78) u124 124),Z436,Z436⟩,⟨Z1346,(R Z5261 u103 103),Z1346,Z1346⟩,⟨Z2198,Z7025,Z2198,Z2198⟩,⟨(R u57 Z3001 57),(R Z7719 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z713 15),Z4418,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1568,Z5567,Z1568,Z1568⟩,⟨Z2330,(R Z7199 u47 47),Z2330,Z2330⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3674,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1859 68),Z6541,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2647,Z7405,Z2647,Z2647⟩⟩,⟨⟨(R Z275 u78 78),Z3861,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u56 Z1189 56),(R Z5090 u91 91),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6915,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u53 Z2822 53),Z7582,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z523,(R Z4146 u103 103),Z523,Z523⟩,⟨Z1410,Z5353,Z1410,Z1410⟩,⟨Z2233,Z7076,Z2233,Z2233⟩,⟨(R Z3074 u64 64),(R Z7783 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4578 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5677 u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R Z2396 u78 78),Z7239,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3726,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,(R (R Z4844 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1924,Z6725,Z1924,Z1924⟩,⟨(R u114 Z2696 114),Z7439,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u4 Z341 4),Z3885,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R Z5146 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),Z6941,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2920 57),Z7637,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4222,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1478,(R Z5424 u91 91),Z1478,Z1478⟩,⟨Z2252,(R Z7114 u46 46),Z2252,Z2252⟩,⟨(R Z3183 u46 46),(R (R Z7843 u46 46) u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u114 Z897 114),(R (R Z4752 u14 14) u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u65 Z1700 65),Z5754,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7272,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3762,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1127,(R (R (R Z4865 u14 14) u78 78) u124 124),Z1127,Z1127⟩,⟨Z1964,Z6809,Z1964,Z1964⟩,⟨(R u117 Z2740 117),Z7466,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4003 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1319,(R Z5208 u91 91),Z1319,Z1319⟩,⟨Z2169,(R Z6979 u47 47),Z2169,Z2169⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7661,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨Z618,Z4310,Z618,Z618⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5476 u91 91),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R Z2289 u124 124),Z7178,(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R u128 Z3244 128)⟩,⟨⟨(R Z967 u91 91),(R (R Z4772 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u114 Z1755 114),Z5845,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u128 Z2494 128),Z7302,(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R (R Z4797 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1828 4),Z6425,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z7367 u47 47),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u65 Z213 65),Z3831,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1169,(R (R Z4897 u14 14) u78 78),Z1169,Z1169⟩,⟨(R u56 Z2033 56),(R Z6898 u47 47),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u117 Z2788 117),Z7522,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z464,(R (R Z4042 u14 14) u78 78),Z464,Z464⟩,⟨Z1355,Z5270,Z1355,Z1355⟩,⟨Z2216,(R Z7032 u46 46),Z2216,Z2216⟩,⟨(R u57 Z3011 57),(R Z7724 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4486,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1572 15),Z5586,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2344,(R Z7212 u47 47),Z2344,Z2344⟩,Z3357⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3682,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1070,(R (R Z4817 u14 14) u78 78),Z1070,Z1070⟩,⟨(R u68 Z1864 68),(R Z6557 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2660 u113 113),Z7412,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R Z280 u78 78),Z3873,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1216 96),(R Z5094 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2089 57),Z6923,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7593 u46 46),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4162,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1420 u32 32),(R Z5363 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2237,Z7083,Z2237,Z2237⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7791 u46 46) u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4610 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5685,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R Z2400 u78 78),(R Z7245 u47 47),(R Z2400 u78 78),(R Z2400 u78 78)⟩,Z3462⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3732,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1114,(R (R (R Z4849 u14 14) u78 78) u103 103),Z1114,Z1114⟩,⟨(R Z1945 u46 46),Z6758,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2724 53),Z7444,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z3980 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1291,(R Z5154 u124 124),Z1291,Z1291⟩,⟨Z2136,Z6950,Z2136,Z2136⟩,⟨(R u57 Z2927 57),Z7643,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4242 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1487,(R Z5446 u91 91),Z1487,Z1487⟩,⟨Z2256,Z7128,Z2256,Z2256⟩,(R u128 Z3199 128)⟩,⟨⟨(R u114 Z905 114),(R (R (R Z4757 u14 14) u78 78) u103 103),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1734,Z5773,Z1734,Z1734⟩,⟨Z2481,(R Z7280 u47 47),Z2481,Z2481⟩,Z3528⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3787,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1132,(R (R Z4869 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1968,Z6827,Z1968,Z1968⟩,⟨(R u117 Z2745 117),Z7474,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4008 u14 14) u78 78) u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1329,(R Z5214 u91 91),Z1329,Z1329⟩,⟨Z2176,Z6992,Z2176,Z2176⟩,⟨(R u57 Z2950 57),Z7676,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z645,(R Z4330 u91 91),Z645,Z645⟩,⟨Z1531,(R Z5486 u91 91),Z1531,Z1531⟩,⟨(R Z2294 u124 124),Z7183,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3263⟩,⟨⟨(R u4 Z973 4),(R (R Z4776 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,Z6061,Z1782,Z1782⟩,⟨Z2498,(R Z7317 u47 47),Z2498,Z2498⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),(R (R (R (R Z4802 u14 14) u78 78) u91 91) u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1836 4),Z6457,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2613,Z7383,Z2613,Z2613⟩⟩,⟨⟨Z225,Z3837,Z225,Z225⟩,⟨Z1176,Z5057,Z1176,Z1176⟩,⟨(R u56 Z2044 56),Z6905,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z7536 u47 47),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4046 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1365,Z5283,Z1365,Z1365⟩,⟨Z2221,Z7047,Z2221,Z2221⟩,⟨(R u57 Z3015 57),(R Z7738 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4526 u103 103),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u96 Z1588 96),(R Z5658 u103 103),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2375,(R Z7224 u47 47),Z2375,Z2375⟩,Z3376⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3691,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1084,(R (R (R Z4823 u14 14) u78 78) u124 124),Z1084,Z1084⟩,⟨(R u53 Z1879 53),(R Z6592 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2665 u113 113),Z7426,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R Z328 u79 79),Z3877,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1235,Z5130,Z1235,Z1235⟩,⟨(R u57 Z2100 57),(R Z6928 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u56 Z2880 56) u64 64),Z7600,(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4187,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,Z5374,Z1447,Z1447⟩,⟨Z2241,(R Z7091 u46 46),Z2241,Z2241⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7812 u46 46) u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z869,(R Z4662 u124 124),Z869,Z869⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5710 u103 103),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2439,(R Z7254 u47 47),Z2439,Z2439⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3738,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1119,(R (R (R Z4854 u14 14) u78 78) u103 103),Z1119,Z1119⟩,⟨(R Z1949 u46 46),Z6782,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2728 53),Z7456,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z3988 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1302,Z5163,Z1302,Z1302⟩,⟨(R Z2157 u46 46),Z6965,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2933 121),Z7647,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4270 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1498,(R (R Z5456 u91 91) u103 103),Z1498,Z1498⟩,⟨Z2264,(R Z7142 u47 47),Z2264,Z2264⟩,Z3211⟩,⟨⟨Z922,(R (R Z4761 u14 14) u78 78),Z922,Z922⟩,⟨Z1739,Z5797,Z1739,Z1739⟩,⟨(R u128 Z2486 128),(R Z7290 u47 47),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3539⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3797,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1140,(R (R Z4875 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1973,(R Z6853 u47 47),Z1973,Z1973⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7479 u46 46),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4014 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1336,Z5234,Z1336,Z1336⟩,⟨Z2183,Z7004,Z2183,Z2183⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7688,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4362 u91 91),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1541 96),Z5525,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2318 u46 46) u47 47),Z7190,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨(R u4 Z982 4),(R (R Z4782 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1790,Z6193,Z1790,Z1790⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7339 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1851 68),Z6513,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2639,(R (R Z7392 u46 46) u47 47),Z2639,Z2639⟩⟩,⟨⟨Z251,Z3854,Z251,Z251⟩,⟨Z1180,(R Z5077 u103 103),Z1180,Z1180⟩,⟨(R (R Z2077 u103 103) u120 120),Z6911,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u53 Z2818 53),Z7568,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4130 u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1398,Z5296,Z1398,Z1398⟩,⟨Z2225,Z7070,Z2225,Z2225⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z7763 u46 46) u47 47),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u96 Z803 96),Z4560,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5665,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2380,Z7232,Z2380,Z2380⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3718,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,(R (R Z4839 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u117 Z1905 117),(R Z6673 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u56 Z2683 56),(R Z7431 u47 47),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,⟨(R u57 Z1254 57),Z5136,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2117 121),Z6935,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2914 57),(R Z7624 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4206,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1471,Z5383,Z1471,Z1471⟩,⟨Z2247,Z7107,Z2247,Z2247⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7834 u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z888 u50 50),(R Z4723 u124 124),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u65 Z1689 65),(R Z5725 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z7262 u47 47),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3758,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1123,(R (R Z4859 u14 14) u78 78),Z1123,Z1123⟩,⟨Z1955,(R Z6789 u46 46),Z1955,Z1955⟩,⟨(R u53 Z2735 53),Z7462,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1312,Z5173,Z1312,Z1312⟩,⟨(R Z2162 u46 46),Z6972,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2938 121),Z7654,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z599,Z4286,Z599,Z599⟩,⟨Z1507,(R Z5465 u91 91),Z1507,Z1507⟩,⟨Z2270,(R (R Z7167 u46 46) u47 47),Z2270,Z2270⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z941,(R (R Z4767 u14 14) u78 78),Z941,Z941⟩,⟨(R u114 Z1746 114),Z5818,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u128 Z2490 128),Z7298,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3803,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1153,(R (R Z4881 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1984,(R Z6871 u47 47),Z1984,Z1984⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z7486 u47 47),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4022 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1340,Z5251,Z1340,Z1340⟩,⟨Z2187,Z7010,Z2187,Z2187⟩,⟨(R u121 (R u114 Z2981 114) 121),(R Z7701 u46 46),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4393,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1564,Z5552,Z1564,Z1564⟩,⟨Z2322,Z7195,Z2322,Z2322⟩,Z3325⟩,⟨⟨(R u4 Z990 4),(R (R Z4787 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1813 u103 103),Z6253,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u114 Z2598 114),Z7356,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3625,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1008 68),(R (R Z4792 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),(R Z6340 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u114 Z2605 114),Z7364,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u65 Z207 65),Z3828,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1163,(R (R Z4888 u14 14) u78 78),Z1163,Z1163⟩,⟨(R Z2003 u47 47),Z6892,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7513,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z440,(R (R (R Z4039 u14 14) u78 78) u124 124),Z440,Z440⟩,⟨Z1347,(R Z5266 u103 103),Z1347,Z1347⟩,⟨(R Z2210 u47 47),(R Z7027 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3002 57),(R Z7720 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4470 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1569 15),Z5570,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2334,Z7200,Z2334,Z2334⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),(R (R Z4814 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1860 68),Z6545,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2648,(R Z7407 u46 46),Z2648,Z2648⟩⟩,⟨⟨(R Z276 u78 78),Z3862,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1203 u32 32),(R (R Z5091 u91 91) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2082 u120 120),Z6917,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u117 Z2843 117),(R Z7584 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4150,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1415 u32 32),Z5354,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2234,(R Z7078 u46 46),Z2234,Z2234⟩,⟨(R Z3075 u64 64),(R Z7784 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4580 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1644 96),Z5678,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2397 u78 78),Z7242,(R Z2397 u78 78),(R Z2397 u78 78)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3727,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1103,(R (R (R Z4846 u14 14) u78 78) u124 124),Z1103,Z1103⟩,⟨Z1928,Z6736,Z1928,Z1928⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7440 u46 46),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3886,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),Z5148,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),(R Z6942 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2921 57),(R Z7639 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4226,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1479,(R Z5430 u91 91),Z1479,Z1479⟩,⟨Z2253,Z7119,Z2253,Z2253⟩,⟨(R u128 Z3196 128),(R Z7846 u47 47),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u114 Z899 114),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1706 u113 113),Z5756,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7274 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3763,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1128,(R (R Z4866 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1965,Z6819,Z1965,Z1965⟩,⟨(R u117 Z2741 117),Z7468,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z384,(R (R Z4004 u14 14) u78 78),Z384,Z384⟩,⟨Z1320,(R Z5210 u91 91),Z1320,Z1320⟩,⟨Z2173,Z6983,Z2173,Z2173⟩,⟨Z2946,Z7673,Z2946,Z2946⟩⟩,⟨⟨Z619,(R Z4314 u91 91),Z619,Z619⟩,⟨(R u96 Z1527 96),(R (R Z5478 u91 91) u124 124),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2291 u124 124),Z7179,(R Z2291 u124 124),(R Z2291 u124 124)⟩,(R u128 Z3245 128)⟩,⟨⟨(R Z968 u91 91),(R (R (R Z4773 u14 14) u78 78) u103 103),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1760,(R Z5872 u124 124),Z1760,Z1760⟩,⟨Z2495,(R Z7303 u46 46),Z2495,Z2495⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),(R (R Z4798 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1831 4),Z6453,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7368,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u65 Z214 65),Z3832,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1172,(R (R (R Z4901 u14 14) u78 78) u124 124),Z1172,Z1172⟩,⟨(R u56 Z2036 56),Z6901,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u117 Z2789 117),Z7525,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4043 u14 14) u78 78),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1358,(R Z5274 u124 124),Z1358,Z1358⟩,⟨Z2217,(R Z7034 u47 47),Z2217,Z2217⟩,⟨(R u57 Z3012 57),(R Z7730 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4501 u124 124),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u15 Z1573 15),(R Z5653 u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2345,Z7215,Z2345,Z2345⟩,Z3359⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3683,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,(R (R Z4818 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1871,Z6561,Z1871,Z1871⟩,⟨(R Z2661 u113 113),Z7423,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z281,Z3874,Z281,Z281⟩,⟨(R u96 Z1219 96),(R Z5127 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2091 57),Z6925,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u56 Z2871 56),(R Z7594 u47 47),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4163,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1431 96),(R Z5364 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2238,Z7086,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7803,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4612 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1649 96),Z5688,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2428,Z7248,Z2428,Z2428⟩,Z3465⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3733,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1115,(R (R (R Z4850 u14 14) u78 78) u103 103),Z1115,Z1115⟩,⟨(R Z1946 u46 46),(R Z6761 u47 47),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2725 53),(R Z7449 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z3982 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1296,Z5158,Z1296,Z1296⟩,⟨Z2140,(R Z6956 u47 47),Z2140,Z2140⟩,⟨(R u57 Z2928 57),Z7644,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4246,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1495,(R Z5449 u91 91),Z1495,Z1495⟩,⟨Z2258,Z7131,Z2258,Z2258⟩,(R u128 Z3200 128)⟩,⟨⟨(R u114 Z908 114),(R (R Z4758 u14 14) u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1735 u50 50),(R Z5780 u124 124),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u128 Z2483 128),(R Z7283 u46 46),(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3789,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1134,(R (R Z4871 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1970,Z6830,Z1970,Z1970⟩,⟨(R u117 Z2749 117),(R Z7475 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4010 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1330,(R (R Z5219 u91 91) u124 124),Z1330,Z1330⟩,⟨Z2177,(R Z6997 u46 46),Z2177,Z2177⟩,⟨(R u57 Z2952 57),(R Z7678 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4332 u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1533,(R (R Z5506 u91 91) u124 124),Z1533,Z1533⟩,⟨Z2295,(R Z7184 u46 46),Z2295,Z2295⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R u4 Z976 4),(R (R Z4777 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,Z6077,Z1787,Z1787⟩,⟨(R u128 Z2499 128),Z7333,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1837 4),Z6469,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2623,(R Z7384 u46 46),Z2623,Z2623⟩⟩,⟨⟨Z228,Z3839,Z228,Z228⟩,⟨Z1177,Z5063,Z1177,Z1177⟩,⟨(R u56 Z2046 56),Z6906,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z7553 u46 46),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4047 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1367,Z5285,Z1367,Z1367⟩,⟨Z2222,(R Z7050 u47 47),Z2222,Z2222⟩,⟨(R u121 Z3036 121),(R Z7755 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z758,(R (R Z4542 u103 103) u124 124),Z758,Z758⟩,⟨Z1594,(R (R Z5660 u103 103) u124 124),Z1594,Z1594⟩,⟨Z2376,Z7227,Z2376,Z2376⟩,Z3380⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3707,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,(R (R Z4824 u14 14) u78 78),Z1087,Z1087⟩,⟨(R u53 Z1881 53),Z6653,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2666,Z7428,Z2666,Z2666⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3878,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1239 57),Z5131,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2102 57),(R Z6929 u47 47),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u56 Z2881 56) u64 64),(R Z7601 u46 46),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4190,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1455,Z5375,Z1455,Z1455⟩,⟨Z2242,Z7095,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7820 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z875,Z4666,Z875,Z875⟩,⟨(R u96 Z1653 96),(R Z5712 u103 103),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2449 u79 79) u103 103),Z7259,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3739,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1120,(R (R (R (R Z4856 u14 14) u78 78) u103 103) u124 124),Z1120,Z1120⟩,⟨(R Z1950 u46 46),Z6785,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2729 53),(R Z7457 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z3989 u14 14) u78 78) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1305,Z5165,Z1305,Z1305⟩,⟨(R Z2159 u46 46),(R Z6967 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2934 121),(R Z7648 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4274,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1499,(R (R (R Z5461 u91 91) u103 103) u124 124),Z1499,Z1499⟩,⟨Z2266,(R Z7159 u46 46),Z2266,Z2266⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z932,(R (R Z4763 u14 14) u78 78),Z932,Z932⟩,⟨(R u114 Z1741 114),Z5800,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2487,Z7295,Z2487,Z2487⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3799,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1146,(R (R Z4876 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1974,Z6857,Z1974,Z1974⟩,⟨Z2753,(R Z7480 u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4016 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,(R Z5247 u103 103),Z1337,Z1337⟩,⟨Z2184,(R Z7005 u46 46),Z2184,Z2184⟩,⟨(R u121 Z2978 121),Z7691,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4366 u91 91),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1544,(R Z5535 u103 103),Z1544,Z1544⟩,⟨(R (R Z2319 u46 46) u47 47),Z7191,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3317⟩,⟨⟨(R u4 Z984 4),(R (R Z4783 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1793,Z6209,Z1793,Z1793⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7340 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1853 68),(R Z6517 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2644,(R Z7393 u46 46),Z2644,Z2644⟩⟩,⟨⟨(R Z254 u14 14),Z3858,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1181,Z5078,Z1181,Z1181⟩,⟨(R Z2078 u103 103),Z6912,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2819 53),(R Z7574 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z493,Z4134,Z493,Z493⟩,⟨Z1403,(R Z5311 u124 124),Z1403,Z1403⟩,⟨Z2226,Z7071,Z2226,Z2226⟩,⟨Z3066,Z7770,Z3066,Z3066⟩⟩,⟨⟨(R u96 Z804 96),Z4562,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1638 96),Z5667,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2382,Z7233,Z2382,Z2382⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3719,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1095,(R (R Z4840 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u117 Z1907 117),(R Z6677 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u56 Z2684 56),Z7432,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u4 Z335 4),Z3882,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),Z5137,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),Z6937,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2916 57),(R (R Z7627 u46 46) u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4210 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1472,Z5388,Z1472,Z1472⟩,⟨Z2248,Z7108,Z2248,Z2248⟩,⟨(R Z3180 u64 64),Z7835,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z891,(R Z4726 u124 124),Z891,Z891⟩,⟨(R u65 Z1692 65),(R Z5730 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2453 u79 79) u103 103),Z7263,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3759,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1124,(R (R Z4860 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1959,(R Z6790 u47 47),Z1959,Z1959⟩,⟨(R u53 Z2736 53),Z7463,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z3993 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1313,(R Z5193 u91 91),Z1313,Z1313⟩,⟨Z2163,Z6973,Z2163,Z2163⟩,⟨(R u121 Z2940 121),Z7655,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z612 15),Z4288,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1509,(R Z5466 u91 91),Z1509,Z1509⟩,⟨Z2272,Z7173,Z2272,Z2272⟩,(R Z3237 u47 47)⟩,⟨⟨Z956,(R (R Z4768 u14 14) u78 78),Z956,Z956⟩,⟨Z1749,Z5821,Z1749,Z1749⟩,⟨Z2491,Z7299,Z2491,Z2491⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3806,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1154,(R (R Z4882 u14 14) u78 78),Z1154,Z1154⟩,⟨(R Z1998 u47 47),Z6872,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2761 53),Z7501,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4024 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1342,(R Z5255 u124 124),Z1342,Z1342⟩,⟨Z2188,Z7022,Z2188,Z2188⟩,⟨(R u121 Z2982 121),(R Z7702 u47 47),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4395,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u15 Z1565 15),Z5559,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2323,Z7196,Z2323,Z2323⟩,Z3331⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4788 u14 14) u78 78) u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1814 u103 103),(R Z6284 u47 47),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u114 Z2599 114),Z7357,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1010 68),(R (R Z4794 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),Z6361,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 Z2606 114),Z7365,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R u65 Z208 65),Z3829,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1164,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1164,Z1164⟩,⟨Z2030,Z6895,Z2030,Z2030⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7516,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4040 u14 14) u78 78) u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1349,Z5268,Z1349,Z1349⟩,⟨(R Z2212 u47 47),(R Z7028 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3003 57),Z7721,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4474,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1570 15),Z5571,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2336,Z7206,Z2336,Z2336⟩,Z3353⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3677,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z4815 u14 14) u78 78) u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),Z6549,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2649,(R Z7408 u47 47),Z2649,Z2649⟩⟩,⟨⟨Z277,Z3866,Z277,Z277⟩,⟨(R u96 Z1210 96),(R Z5092 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2083,Z6920,Z2083,Z2083⟩,⟨(R u117 Z2845 117),Z7586,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4154,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1417 u32 32),Z5356,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2235,(R Z7079 u47 47),Z2235,Z2235⟩,⟨(R Z3078 u64 64),(R Z7787 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4586,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5682,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R Z2398 u78 78),Z7243,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3729,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1107,(R (R Z4847 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1931,Z6752,Z1931,Z1931⟩,⟨(R u53 Z2721 53),(R Z7441 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3894 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1282 u91 91),Z5149,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2128 121),(R Z6943 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2922 57),(R Z7640 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4228,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1481,(R Z5444 u91 91),Z1481,Z1481⟩,⟨Z2254,Z7122,Z2254,Z2254⟩,⟨(R u128 Z3197 128),(R (R Z7849 u46 46) u47 47),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z901,(R (R Z4754 u14 14) u78 78),Z901,Z901⟩,⟨Z1712,Z5763,Z1712,Z1712⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7275 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3784,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1129,(R (R Z4867 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1966,Z6823,Z1966,Z1966⟩,⟨(R u117 Z2743 117),(R Z7470 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z387,(R (R (R Z4005 u14 14) u78 78) u103 103),Z387,Z387⟩,⟨Z1322,(R Z5212 u91 91),Z1322,Z1322⟩,⟨Z2174,(R Z6988 u46 46),Z2174,Z2174⟩,⟨(R u57 Z2947 57),(R Z7674 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4322 u91 91),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u96 Z1528 96),(R Z5479 u91 91),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2292 u124 124),Z7181,(R Z2292 u124 124),(R Z2292 u124 124)⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z969 u91 91),(R (R Z4774 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1765,Z5914,Z1765,Z1765⟩,⟨(R u128 Z2496 128),(R Z7304 u47 47),(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),Z6455,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7371,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u65 Z218 65),Z3833,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1174,(R (R (R Z4902 u14 14) u78 78) u124 124),Z1174,Z1174⟩,⟨(R u56 Z2038 56),Z6902,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2806,(R Z7527 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z476,(R (R Z4044 u14 14) u78 78),Z476,Z476⟩,⟨Z1363,Z5278,Z1363,Z1363⟩,⟨Z2219,Z7038,Z2219,Z2219⟩,⟨(R u57 Z3013 57),Z7736,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4502 u124 124),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u96 Z1581 96),(R Z5655 u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2346,Z7221,Z2346,Z2346⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3684,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1079,(R (R Z4819 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u53 Z1874 53),Z6581,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2662 u113 113),Z7424,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u15 Z290 15),Z3875,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u96 Z1222 96),Z5128,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2095 57),Z6926,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u56 Z2875 56),Z7595,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z546,Z4171,Z546,Z546⟩,⟨(R u96 Z1432 96),(R Z5366 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2239,Z7087,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7806,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4624,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5691,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2430,Z7251,Z2430,Z2430⟩,Z3467⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3735,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1117,(R (R (R Z4851 u14 14) u78 78) u103 103),Z1117,Z1117⟩,⟨Z1947,(R Z6776 u47 47),Z1947,Z1947⟩,⟨(R u53 Z2726 53),(R Z7450 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z3984 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1299,Z5160,Z1299,Z1299⟩,⟨Z2151,Z6961,Z2151,Z2151⟩,⟨(R u57 Z2929 57),Z7645,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4250,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1496,(R (R Z5451 u91 91) u124 124),Z1496,Z1496⟩,⟨Z2259,(R Z7133 u46 46),Z2259,Z2259⟩,Z3204⟩,⟨⟨Z911,(R (R Z4759 u14 14) u78 78),Z911,Z911⟩,⟨(R Z1736 u50 50),Z5789,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2484,(R Z7284 u47 47),Z2484,Z2484⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3793,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1135,(R (R (R Z4873 u14 14) u78 78) u124 124),Z1135,Z1135⟩,⟨Z1971,Z6831,Z1971,Z1971⟩,⟨(R u117 Z2750 117),(R Z7476 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4011 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,(R Z5221 u91 91),Z1331,Z1331⟩,⟨Z2178,(R Z6998 u47 47),Z2178,Z2178⟩,⟨(R u57 Z2953 57),(R Z7679 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4358 u91 91) u124 124),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1537 96),(R (R Z5507 u91 91) u124 124),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2313,(R Z7185 u47 47),Z2313,Z2313⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u4 Z978 4),(R (R Z4779 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1788,Z6129,Z1788,Z1788⟩,⟨(R u128 Z2500 128),Z7334,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1838 4),Z6493,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2634,(R Z7385 u47 47),Z2634,Z2634⟩⟩,⟨⟨(R Z249 u14 14),Z3840,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1178,Z5064,Z1178,Z1178⟩,⟨(R u56 Z2050 56),Z6908,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z7554 u47 47),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨Z490,(R (R Z4048 u14 14) u78 78),Z490,Z490⟩,⟨Z1394,(R Z5289 u124 124),Z1394,Z1394⟩,⟨Z2223,Z7062,Z2223,Z2223⟩,⟨(R u121 Z3037 121),(R Z7756 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4546 u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5663,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2377,Z7228,Z2377,Z2377⟩,Z3412⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,⟨Z1088,(R (R Z4825 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u53 Z1885 53),(R Z6657 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u56 Z2671 56),Z7429,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3879,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u57 Z1242 57),Z5133,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2112 121),Z6930,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u56 Z2883 56) u64 64),(R Z7602 u47 47),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4194 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1469,(R Z5379 u124 124),Z1469,Z1469⟩,⟨Z2243,Z7098,Z2243,Z2243⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7827 u46 46) u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z885,(R Z4721 u124 124),Z885,Z885⟩,⟨(R u1 Z1663 1),(R (R Z5714 u103 103) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2450 u79 79),Z7260,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3741,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1121,(R (R (R Z4857 u14 14) u78 78) u103 103),Z1121,Z1121⟩,⟨Z1952,Z6786,Z1952,Z1952⟩,⟨(R u53 Z2731 53),(R Z7458 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1310,(R Z5169 u124 124),Z1310,Z1310⟩,⟨Z2160,(R Z6968 u47 47),Z2160,Z2160⟩,⟨(R u121 Z2935 121),(R Z7649 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4278,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1500,(R (R Z5463 u91 91) u103 103),Z1500,Z1500⟩,⟨Z2267,(R Z7160 u47 47),Z2267,Z2267⟩,(R Z3233 u64 64)⟩,⟨⟨Z935,(R (R (R Z4765 u14 14) u78 78) u124 124),Z935,Z935⟩,⟨Z1743,Z5809,Z1743,Z1743⟩,⟨(R u128 Z2488 128),Z7296,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3542⟩⟩,⟨⟨⟨Z175,Z3800,Z175,Z175⟩,⟨Z1151,(R (R Z4878 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1975,Z6858,Z1975,Z1975⟩,⟨(R u56 (R u53 Z2755 53) 56),(R (R Z7483 u46 46) u47 47),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4020 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,Z5248,Z1338,Z1338⟩,⟨Z2185,(R Z7006 u47 47),Z2185,Z2185⟩,⟨(R u121 Z2979 121),(R Z7693 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4378 u103 103),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1551 u78 78),(R Z5540 u103 103),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2320 u46 46),Z7192,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3319⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1799,Z6213,Z1799,Z1799⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7350 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3671,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1059 117),(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1854 68),Z6533,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2645,Z7399,Z2645,Z2645⟩⟩,⟨⟨Z264,Z3859,Z264,Z264⟩,⟨Z1182,Z5079,Z1182,Z1182⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6913 u46 46),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u53 Z2820 53),(R Z7575 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z512 15),Z4142,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1404,Z5333,Z1404,Z1404⟩,⟨Z2230,Z7074,Z2230,Z2230⟩,⟨Z3072,(R Z7778 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4564,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5669 u124 124),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2385,(R Z7234 u46 46),Z2385,Z2385⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3721,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,(R (R Z4841 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u117 Z1914 117),Z6716,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2690 u50 50),Z7435,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u4 Z339 4),Z3883,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),(R Z5141 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),Z6939,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2917 57),Z7633,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4214,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1473,Z5390,Z1473,Z1473⟩,⟨Z2249,Z7109,Z2249,Z2249⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7837 u46 46) u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u114 Z894 114),Z4730,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u65 Z1694 65),(R Z5733 u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z7266,Z2454,Z2454⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3760,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1125,(R (R Z4861 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1961,Z6791,Z1961,Z1961⟩,⟨(R u117 Z2737 117),(R Z7464 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z3996 u14 14) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1316,Z5199,Z1316,Z1316⟩,⟨Z2164,Z6976,Z2164,Z2164⟩,⟨(R u121 Z2941 121),(R Z7656 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4302 u124 124),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1518,(R (R Z5470 u91 91) u124 124),Z1518,Z1518⟩,⟨Z2273,Z7176,Z2273,Z2273⟩,(R u128 Z3242 128)⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4769 u14 14) u78 78) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u114 Z1750 114),(R Z5829 u124 124),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u128 Z2492 128),Z7300,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3823,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1155,(R (R Z4884 u14 14) u78 78),Z1155,Z1155⟩,⟨Z2000,(R (R Z6878 u46 46) u47 47),Z2000,Z2000⟩,⟨(R u53 Z2762 53),Z7502,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4032 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1343,Z5256,Z1343,Z1343⟩,⟨Z2189,(R Z7023 u46 46),Z2189,Z2189⟩,⟨Z2999,(R Z7708 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z710 15),(R Z4410 u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1566,Z5564,Z1566,Z1566⟩,⟨Z2325,Z7197,Z2325,Z2325⟩,Z3337⟩,⟨⟨(R u68 Z1002 68),(R (R Z4789 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1815,Z6309,Z1815,Z1815⟩,⟨(R u114 Z2600 114),(R Z7358 u46 46),(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3603⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33026 ok33026)
