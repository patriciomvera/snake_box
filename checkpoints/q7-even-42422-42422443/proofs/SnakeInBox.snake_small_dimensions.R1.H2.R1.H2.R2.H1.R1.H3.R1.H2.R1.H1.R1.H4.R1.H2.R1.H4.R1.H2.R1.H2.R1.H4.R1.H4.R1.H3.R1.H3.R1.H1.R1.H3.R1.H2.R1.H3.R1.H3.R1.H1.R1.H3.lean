import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s36982 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3473729) (lf 107763951239216) (lf 155659)) (node (lf 10847144907794660253702) (lf 1144027563976278094) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14027399367) (lf 8855355985369596788782) (lf 14027399367) (lf 14027399367)) (node (lf 16175145129) (lf 1022424877485293588) (lf 16175145129) (lf 16175145129))) (node (node (lf 11476770955) (lf 3539307) (lf 14899937368) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 1144040757645852677) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945487) (lf 8855419039062914973748) (lf 122609573945487) (lf 122609573945487)) (node (lf 16040911023) (lf 120960238510160) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 125353251864604) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025301) (lf 1135019264605519900) (lf 134702591025301) (lf 134702591025301)) (node (lf 1540295949653000262) (lf 8855365009061525962828) (lf 1540295949653000262) (lf 1540295949653000262)) (node (lf 16443580633) (lf 104463134605326) (lf 16443580633) (lf 16443580633))) (node (node (lf 15944730714125) (lf 981883680853491717) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564859) (lf 927853678659469356) (lf 1564859) (lf 1564859)) (node (lf 123710025179297) (lf 1144040757645852756) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162383) (lf 846773497304055834) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3457359) (lf 14899675192) (lf 1597587)) (node (lf 7046766629) (lf 139646433132549) (lf 7046766629) (lf 7046766629)) (node (lf 6107521035) (lf 1144009971320127534) (lf 6107521035) (lf 6107521035)) (node (lf 1941731) (lf 15234973722) (lf 1941731) (lf 1941731))) (node (node (lf 43433863553039) (lf 3187075) (lf 43433863553039) (lf 43433863553039)) (node (lf 1450033) (lf 5637505052) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 7600977394952135344186) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507191877809) (lf 7305577262904345001996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 98966248267908) (lf 98959536521221) (lf 98966248267908) (lf 98966248267908)) (node (lf 12013854871) (lf 139646433132572) (lf 12013854871) (lf 12013854871)) (node (lf 1558312547387064346) (lf 8486511192379956658252) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2056379) (lf 846764700808249364) (lf 2056379) (lf 2056379))) (node (node (lf 10403111055) (lf 918836583665713157) (lf 10403111055) (lf 10403111055)) (node (lf 1597507) (lf 119852807913516) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 9298239996915272777818) (lf 1892579) (lf 1892579)) (node (lf 3244315) (lf 846773497706709024) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1171591) (lf 3473751) (lf 14497054808) (lf 1171591)) (node (lf 3154485291) (lf 1144034161046044762) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 9371981913024715604014) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 124809335062566) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473615) (lf 95666437472263) (lf 3288473615) (lf 3288473615)) (node (lf 1080961229026295952) (lf 1035923578652311580) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085573265) (lf 981886979388637242) (lf 123709085573265) (lf 123709085573265)) (node (lf 974931) (lf 846773496364531724) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 126450682658821) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 1080990361923141660) (lf 12416622745) (lf 12416622745)) (node (lf 123709890977997) (lf 8265123242996786741326) (lf 123709890977997) (lf 123709890977997)) (node (lf 1720444884832141422) (lf 855787293226024980) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1318945) (lf 1135009369739460666) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 1035953265466703916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8707908163813707907236) (lf 9298240003512342544486) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309861) (lf 122060555943968) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646725) (lf 3514795) (lf 14765555780) (lf 1646725)) (node (lf 26941055082509) (lf 1144037459715145824) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 9298077846437966217268) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211047) (lf 124807858847814) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027071633) (lf 112155286536199) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 927843783054671900) (lf 12550824083) (lf 12550824083)) (node (lf 696403) (lf 9298167921729048674362) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 122060555780108) (lf 2007157) (lf 2007157))) (node (node (lf 50031738724379) (lf 981880385204600878) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150619963546) (lf 927840484519739436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202699612367) (lf 9298239990318203011150) (lf 140202699612367) (lf 140202699612367)) (node (lf 3416479) (lf 1044957169273602068) (lf 3416479) (lf 3416479))) (node (node (lf 8338730055520019054755) (lf 1135019265209892940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 9297969756748374245422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243913) (lf 1022431474018287628) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244337) (lf 96768163708966) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 118759067680816) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 119855693643860) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270277) (lf 8043708253324154880046) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 1022401787874983958) (lf 893003) (lf 893003))) (node (node (lf 13624369291) (lf 3441009) (lf 15571075176) (lf 13624369291)) (node (lf 97318524510351) (lf 1144046255204073477) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297862) (lf 8486511179185817124916) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 13959651408) (lf 1974385) (lf 1974385))) (node (node (lf 46731190509587) (lf 126450682527751) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759956) (lf 1008919572671741980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 1008918473160163404) (lf 1777753) (lf 1777753)) (node (lf 16376463576) (lf 118756785979406) (lf 16376463576) (lf 16376463576))) (node (node (lf 1279038238836817932) (lf 1008905279020367879) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17114325179) (lf 1026932871938015276) (lf 17114325179) (lf 17114325179)) (node (lf 123709890896033) (lf 8412724223781565628506) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326223) (lf 999900282681229338) (lf 3326223) (lf 3326223)))) (node (node (node (lf 106501) (lf 3244369) (lf 1044939579771912254) (lf 106501)) (node (lf 89464347826477860678582308) (lf 1008926172358901850) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14698520779) (lf 8855419035764380090414) (lf 14698520779) (lf 14698520779)) (node (lf 1958115) (lf 1022424878290599968) (lf 1958115) (lf 1958115))) (node (node (lf 9961593105863866925062) (lf 3416479) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 7583703087) (lf 126450682658844) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192777) (lf 8486421110491804434490) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919587536) (lf 6493947545257412608012) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1237139) (lf 112155286667269) (lf 1237139) (lf 1237139)) (node (lf 101167016493206) (lf 1080983764853276700) (lf 101167016493206) (lf 101167016493206)) (node (lf 122610379350227) (lf 9371972922318135263308) (lf 122610379350227) (lf 122610379350227)) (node (lf 208915598884980) (lf 999887088138846228) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14966546575) (lf 981886979388424197) (lf 14966546575) (lf 14966546575)) (node (lf 13624713411) (lf 139646433132588) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 9298185957018279116896) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440925) (lf 101165807632416) (lf 3440925) (lf 3440925)))) (node (node (node (lf 139271) (lf 3359067) (lf 15570796648) (lf 139271)) (node (lf 3154468899) (lf 1035951066443415557) (lf 3154468899) (lf 3154468899)) (node (lf 12249124497688531386380) (lf 7600896326860307644468) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693613) (lf 936845486160740400) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 8925839388) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 837768490630152220) (lf 3557187619) (lf 3557187619)) (node (lf 132506252353741) (lf 1080966172667183162) (lf 132506252353741) (lf 132506252353741)) (node (lf 679987) (lf 990888684440387596) (lf 679987) (lf 679987))) (node (node (lf 10805780629) (lf 138546786959365) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751532957843482) (lf 1144046255204073500) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1135030266232520908) (lf 9371927887421373104206) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 14093884496544902529086) (lf 12617678868) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6509830169) (lf 112155823800325) (lf 6509830169) (lf 6509830169)) (node (lf 918844288368394372) (lf 1080990361923141676) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 65427989127207) (lf 1022395190134030348) (lf 65427989127207) (lf 65427989127207)) (node (lf 3260711) (lf 846773497975144484) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384601) (lf 3457381) (lf 114362497499206) (lf 1384601)) (node (lf 11068532859376786292748) (lf 1080989263820882020) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707800064226900869260) (lf 8265069185507607035956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 16846127292) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 113258757996572) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 1026922976333217820) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 9371972912422530613306) (lf 14698569875) (lf 14698569875)) (node (lf 7852564565) (lf 7010429358823966933006) (lf 7852564565) (lf 7852564565))) (node (node (lf 10404368996933625331722) (lf 1035923580867362862) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12685099188) (lf 1080962874132037676) (lf 12685099188) (lf 12685099188)) (node (lf 1144037465621479630) (lf 1026940568519524436) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3383707) (lf 96767089967126) (lf 3383707) (lf 3383707))) (node (node (lf 55528894308389) (lf 1144026464598868044) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 837765193840148526) (lf 1646665) (lf 1646665)) (node (lf 132506789404901) (lf 1044959917515800588) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506485) (lf 122060555993126) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 127555160834096) (lf 1597573)) (node (lf 15503515811) (lf 125353251864660) (lf 15503515811) (lf 15503515811)) (node (lf 15638143177) (lf 8855364992568851546158) (lf 15638143177) (lf 15638143177)) (node (lf 909387) (lf 1022425977131155478) (lf 909387) (lf 909387))) (node (node (lf 42334217805837) (lf 3539313) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458762415) (lf 1144052852273938437) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781650092566125265038) (lf 9298185932829023305780) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129454063665) (lf 15235481688) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83417800140907063963435012) (lf 131950455947292) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819308723) (lf 1135020364117164060) (lf 12819308723) (lf 12819308723)) (node (lf 6510288969) (lf 1135019264605585484) (lf 6510288969) (lf 6510288969)) (node (lf 15571026104) (lf 127552879132686) (lf 15571026104) (lf 15571026104))) (node (node (lf 12819112091) (lf 1035926879268028468) (lf 12819112091) (lf 12819112091)) (node (lf 4228325425) (lf 113255335444524) (lf 4228325425) (lf 4228325425)) (node (lf 1013431976714764448) (lf 9371954915616207143002) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227925) (lf 12617728026) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1155205) (lf 3391829) (lf 120959568150598) (lf 1155205)) (node (lf 15637749927) (lf 1035947767908483077) (lf 15637749927) (lf 15637749927)) (node (lf 13893197963) (lf 8486511175887282241582) (lf 13893197963) (lf 13893197963)) (node (lf 1859787) (lf 1044959918857977888) (lf 1859787) (lf 1859787))) (node (node (lf 11745222795) (lf 3539325) (lf 11745222795) (lf 11745222795)) (node (lf 7583703057) (lf 810743593928343580) (lf 7583703057) (lf 7583703057)) (node (lf 101553901350691461298454544) (lf 927843783457488954) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367650955440) (lf 84671790792716) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3825410071) (lf 8926167084) (lf 3825410071) (lf 3825410071)) (node (lf 3825639465) (lf 1035951066443415580) (lf 3825639465) (lf 3825639465)) (node (lf 121510733439131) (lf 9372026965513663807564) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664395965) (lf 90169885884436) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14966841495) (lf 1008908580172857402) (lf 14966841495) (lf 14966841495)) (node (lf 14161633475) (lf 1080983764853276716) (lf 14161633475) (lf 14161633475)) (node (lf 107598678058756990325784612) (lf 9371981940512506298464) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178785) (lf 122058408460320) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1106053) (lf 3490139) (lf 122060556189758) (lf 1106053)) (node (lf 11745452195) (lf 1080987063388209159) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082829) (lf 8855274923874838855732) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177957) (lf 15235153968) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956877) (lf 95660598853639) (lf 9731956877) (lf 9731956877)) (node (lf 1482931) (lf 981883680853491740) (lf 1482931) (lf 1482931)) (node (lf 132506252353681) (lf 8412697184591615311930) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007219) (lf 120958896668684) (lf 2007219) (lf 2007219))) (node (node (lf 14563942553) (lf 139646432804871) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559979) (lf 927837185984806956) (lf 105016045559979) (lf 105016045559979)) (node (lf 138553297944780) (lf 9298167932724164952142) (lf 138553297944780) (lf 138553297944780)) (node (lf 1148555359906676926) (lf 104463537258516) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15100813457) (lf 981896877879017548) (lf 15100813457) (lf 15100813457)) (node (lf 1026932878649892996) (lf 1144046255204073516) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563297027211302) (lf 1022405085738827788) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391789) (lf 12617809956) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1138699) (lf 3408231) (lf 14899789894) (lf 1138699)) (node (lf 34637904994347) (lf 1144039658604183652) (lf 34637904994347) (lf 34637904994347)) (node (lf 1695823) (lf 9371873829932193398836) (lf 1695823) (lf 1695823)) (node (lf 8523735087) (lf 15235268670) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 9060384796) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741415444) (lf 1144016568389681180) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12544308436063486623812) (lf 9298239979323086733370) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007269) (lf 91268994875406) (lf 2007269) (lf 2007269))) (node (node (lf 12550627467) (lf 1144009971790233646) (lf 12550627467) (lf 12550627467)) (node (lf 138551150198964) (lf 102260219002924) (lf 138551150198964) (lf 138551150198964)) (node (lf 1585320401054597152) (lf 1144034160575987796) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260681) (lf 12617695254) (lf 3260681) (lf 3260681))) (node (node (lf 125906229469349) (lf 1008919575289135182) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028807) (lf 8486340039101441851438) (lf 7047028807) (lf 7047028807)) (node (lf 15638257865) (lf 936826794463068174) (lf 15638257865) (lf 15638257865)) (node (lf 3391803) (lf 990893084902883376) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 104465953177656) (lf 1204363)) (node (lf 2751782949) (lf 131950321729620) (lf 2751782949) (lf 2751782949)) (node (lf 5302214723) (lf 1008901980485746734) (lf 5302214723) (lf 5302214723)) (node (lf 1007659) (lf 15234940950) (lf 1007659) (lf 1007659))) (node (node (lf 918813498284261508) (lf 3473779) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 98959536521244) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 9371981916323250487348) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 15571116136) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 810731505810817156) (lf 139646903238684) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819308695) (lf 125351037141020) (lf 12819308695) (lf 12819308695)) (node (lf 15101272217) (lf 8486484170782192386124) (lf 15101272217) (lf 15101272217)) (node (lf 1007675) (lf 999883789603913748) (lf 1007675) (lf 1007675))) (node (node (lf 14966595735) (lf 1135006071070359604) (lf 14966595735) (lf 14966595735)) (node (lf 175926021652528) (lf 1035941170838618156) (lf 175926021652528) (lf 175926021652528)) (node (lf 827491) (lf 9371972930014716657754) (lf 827491) (lf 827491)) (node (lf 3227927) (lf 14765211674) (lf 3227927) (lf 3227927)))) (node (node (node (lf 122887) (lf 3539285) (lf 122059750867024) (lf 122887)) (node (lf 12416589993) (lf 1080983766396960858) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 8855464071760653877294) (lf 1679437) (lf 1679437)) (node (lf 9224444023323630321834) (lf 1022431475628900388) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318457376912) (lf 95663149137948) (lf 97318457376912) (lf 97318457376912)) (node (lf 114912858316945) (lf 8486430117691059191866) (lf 114912858316945) (lf 114912858316945)) (node (lf 958563) (lf 999887087601975308) (lf 958563) (lf 958563))) (node (node (lf 5972893717) (lf 123154228576300) (lf 5972893717) (lf 5972893717)) (node (lf 1515701) (lf 1035953265466703900) (lf 1515701) (lf 1515701)) (node (lf 9224371956933029675162) (lf 1026933971449708622) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054572732) (lf 990888684977258516) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 999903581619568790) (lf 1080966174076698682) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 55531042021443) (lf 1035951066443415596) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307497435301) (lf 9298194966416557129828) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326241) (lf 108862389141536) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1646727) (lf 3408225) (lf 999907982081310788) (lf 1646727)) (node (lf 12550758539) (lf 1135030260460388448) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 918833285667848244) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 15235219512) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715085) (lf 98965106622492) (lf 10805715085) (lf 10805715085)) (node (lf 1532083) (lf 1080962874132037660) (lf 1532083) (lf 1532083)) (node (lf 8855446076609906966672) (lf 9371927876426256826426) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1859795) (lf 999903580276637708) (lf 1859795) (lf 1859795))) (node (node (lf 32437539397651) (lf 918829990421299246) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916399583387) (lf 1026916379263352876) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321435) (lf 9371972923417646891086) (lf 15101321435) (lf 15101321435)) (node (lf 3227907) (lf 990906277163565076) (lf 3227907) (lf 3227907))) (node (node (lf 87650737709102135901454371) (lf 1035940073407561804) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98531217785703672605851654) (lf 810743596075876398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1044962122311188646) (lf 1022413881831981068) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3522861) (lf 990900780679086116) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2885804043) (lf 3359083) (lf 14899871824) (lf 2885804043)) (node (lf 25841409253391) (lf 1080990361923141639) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920481182758551566) (lf 1080962874132299828) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194319) (lf 124809335324742) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403111059) (lf 123151744991237) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 1008918473160097820) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308434414017740820) (lf 8043708269816829296716) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547829) (lf 120958896685070) (lf 16443547829) (lf 16443547829))) (node (node (lf 120409073868939) (lf 918833288956182580) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341883) (lf 1035930175722176556) (lf 8523341883) (lf 8523341883)) (node (lf 123710025212121) (lf 1135030259721961556) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195149) (lf 990879889286758426) (lf 3195149) (lf 3195149))) (node (node (lf 1026919682362613892) (lf 1135020364117164037) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5973352521) (lf 7600977388355065577518) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388457) (lf 16845488142) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522875) (lf 12617908272) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286731) (lf 3522881) (lf 108863462883376) (lf 286731)) (node (lf 11342766243) (lf 1144027563506122759) (lf 11342766243) (lf 11342766243)) (node (lf 14564270279) (lf 9298077843139431333934) (lf 14564270279) (lf 14564270279)) (node (lf 8855486620552901755048) (lf 124809334915092) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624254603) (lf 3285391) (lf 127558248792168) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 1144040758115811430) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439695047) (lf 9298140896832749518900) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114718415) (lf 124809335406672) (lf 17114718415) (lf 17114718415))) (node (node (lf 7748434236364146507923) (lf 125353386082332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 1144026463994478620) (lf 103915996881045) (lf 103915996881045)) (node (lf 1540295949653000214) (lf 9298086866831360507980) (lf 1540295949653000214) (lf 1540295949653000214)) (node (lf 16443580601) (lf 999906878945787918) (lf 16443580601) (lf 16443580601))) (node (node (lf 18143888187405) (lf 981883683739484212) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325179) (lf 112155823800364) (lf 17114325179) (lf 17114325179)) (node (lf 123710025113761) (lf 1135039055815114836) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211535) (lf 7010555466210603302938) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3490127) (lf 882809993186279486) (lf 1597603)) (node (lf 3825606697) (lf 139646903238740) (lf 3825606697) (lf 3825606697)) (node (lf 99739700883462732043010058) (lf 8265123225404600696878) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056429) (lf 1022407286104293408) (lf 2056429) (lf 2056429))) (node (node (lf 9961448974183116652550) (lf 3219847) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3288719405) (lf 119852807585820) (lf 3288719405) (lf 3288719405)) (node (lf 62127843434513) (lf 918836584202731578) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057856689) (lf 990873291277369356) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237015) (lf 98964972404780) (lf 1237015) (lf 1237015)) (node (lf 12819161239) (lf 1008926169741606940) (lf 12819161239) (lf 12819161239)) (node (lf 1558312547386998810) (lf 8855446073854818779212) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2072701) (lf 7305631310497920057364) (lf 2072701) (lf 2072701))) (node (node (lf 12819062935) (lf 918836587491065914) (lf 12819062935) (lf 12819062935)) (node (lf 4765294659) (lf 123151745450028) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 9372026973210245202010) (lf 1859779) (lf 1859779)) (node (lf 3277083) (lf 990888685782564896) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1237127) (lf 3490135) (lf 14899970236) (lf 1237127)) (node (lf 3020251171) (lf 1144034160575987719) (lf 3020251171) (lf 3020251171)) (node (lf 12249124497688531386436) (lf 9298239972726016966702) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194605) (lf 15235072038) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957263) (lf 9060384773) (lf 5435957263) (lf 5435957263)) (node (lf 131953274978448) (lf 1080959575597105180) (lf 131953274978448) (lf 131953274978448)) (node (lf 132505178595473) (lf 1008908577555513402) (lf 132505178595473) (lf 132505178595473)) (node (lf 974899) (lf 7010555458514021908492) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 126452763508780) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 1135033558256893980) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 8412697195586731589710) (lf 139103322218715) (lf 139103322218715)) (node (lf 14093884496544902529086) (lf 120958896734228) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214830105) (lf 1144016568860000314) (lf 2214830105) (lf 2214830105)) (node (lf 125907571876035) (lf 1080989262411497516) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003056068993060733092) (lf 9372026979807314968678) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162407) (lf 14765260832) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253521) (lf 3375461) (lf 14899773508) (lf 1253521)) (node (lf 59926403915789) (lf 1035953265466703877) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629901) (lf 9371864822732938641460) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523751535) (lf 124808529936464) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027202705) (lf 112159246352412) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 102260219002908) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 9371954898024021098554) (lf 6107603027) (lf 6107603027)) (node (lf 8389566565) (lf 14765096972) (lf 8389566565) (lf 8389566565))) (node (node (lf 50031738707987) (lf 1026916381478387758) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224218816401005428890) (lf 981883680853491756) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14967070927) (lf 9372026966613175435342) (lf 14967070927) (lf 14967070927)) (node (lf 3449251) (lf 14899380244) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 1144026463994478597) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 9371756733043346669614) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454243881) (lf 1022435872064864268) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375413) (lf 12617826342) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 122060556075056) (lf 1138821)) (node (lf 15503532199) (lf 119852807913479) (lf 15503532199) (lf 15503532199)) (node (lf 15638012101) (lf 8265069182209072152622) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 1022407285433204758) (lf 892971) (lf 892971))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 1144046255673950320) (lf 105015240155303) (lf 105015240155303)) (node (lf 8191291231262545068174) (lf 8855446060660679245876) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913489) (lf 124809335472216) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801122323) (lf 126452897726492) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002839869819446395028) (lf 1026933971449659420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288981) (lf 1026932871938080844) (lf 6510288981) (lf 6510288981)) (node (lf 16376463544) (lf 122060555796494) (lf 16376463544) (lf 16376463544))) (node (node (lf 1279039888305586188) (lf 1026919680013271092) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1564847) (lf 1080976068271767596) (lf 1564847) (lf 1564847)) (node (lf 123709622460577) (lf 8486511200076538052698) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424531) (lf 101165404979226) (lf 3424531) (lf 3424531)))) (node (node (node (lf 172037) (lf 3293521) (lf 12752224318) (lf 172037)) (node (lf 11342766245) (lf 1026940568519524357) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 9298140893534214635566) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 1022435873407041568) (lf 2056431) (lf 2056431))) (node (node (lf 11745239183) (lf 3441021) (lf 11745239183) (lf 11745239183)) (node (lf 3288703017) (lf 131948911886364) (lf 3288703017) (lf 3288703017)) (node (lf 62128917192721) (lf 8855355991966666555450) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367919587504) (lf 846761401736445964) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1253401) (lf 112159112134700) (lf 1253401) (lf 1253401)) (node (lf 104465954029718) (lf 1135026961187029020) (lf 104465954029718) (lf 104465954029718)) (node (lf 122610379350219) (lf 9298194953222417596492) (lf 122610379350219) (lf 122610379350219)) (node (lf 208915598884972) (lf 87970862596116) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 14966841499) (lf 981886982408585274) (lf 14966841499) (lf 14966841499)) (node (lf 14161584323) (lf 1008926169741606956) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 9371972933313251541088) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473693) (lf 855787294031331360) (lf 3473693) (lf 3473693)))) (node (node (node (lf 204817) (lf 3391835) (lf 999906882167013438) (lf 204817)) (node (lf 3959808043) (lf 1035951068658057312) (lf 3959808043) (lf 3959808043)) (node (lf 12249124496039062568972) (lf 837768492375031860) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501005) (lf 1022431476434206768) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288604689) (lf 9060057116) (lf 3288604689) (lf 3288604689)) (node (lf 3557187603) (lf 918833285130780700) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556881) (lf 1135009369000935482) (lf 123709085556881) (lf 123709085556881)) (node (lf 111830139851395718072385586) (lf 96766418878476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393365) (lf 138547391594540) (lf 12416393365) (lf 12416393365)) (node (lf 11585104749883086422042) (lf 1144052852273938460) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123160135155916) (lf 8412724217184495861838) (lf 123160135155916) (lf 123160135155916)) (node (lf 140204511707358) (lf 7305766418486741418004) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 6509830161) (lf 112159112200268) (lf 6509830161) (lf 6509830161)) (node (lf 8412634141899923931268) (lf 1135033558256893996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 1022398488668962828) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309863) (lf 7010555471708161441828) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646745) (lf 3506533) (lf 118760544075846) (lf 1646745)) (node (lf 11068532857727317475340) (lf 1135032458745249797) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132620) (lf 8486430114392524308532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 1540195) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812127763) (lf 5637373957) (lf 1812127763) (lf 1812127763)) (node (lf 11363716797751741530148) (lf 1035930175722176540) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 119860928987282) (lf 8855473085556978401338) (lf 119860928987282) (lf 119860928987282)) (node (lf 7852564533) (lf 81373390077966) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404369013426299748362) (lf 1080959577006932014) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 138551150198964) (lf 1144013269854748716) (lf 138551150198964) (lf 138551150198964)) (node (lf 1843297) (lf 1035947767908483156) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 101165136543766) (lf 3178761) (lf 3178761))) (node (node (lf 55528894341157) (lf 113255335444485) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 8043618181331607306286) (lf 4899528773) (lf 4899528773)) (node (lf 15638257893) (lf 15234859020) (lf 15638257893) (lf 15638257893)) (node (lf 3178809) (lf 14765309990) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 120958897029176) (lf 1138823)) (node (lf 15503581351) (lf 126450682986501) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 9298086850338686091310) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 124809334931478) (lf 909355) (lf 909355))) (node (node (lf 80999653353768227677749252) (lf 3359091) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403519221903) (lf 1144052852743716988) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092016033906830) (lf 9371972909123995729972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510992464) (lf 15235530972) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83418980732527781374738436) (lf 138547391594524) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416606375) (lf 1144027563506122780) (lf 12416606375) (lf 12416606375)) (node (lf 6510288921) (lf 1144026463994544204) (lf 6510288921) (lf 6510288921)) (node (lf 1024123) (lf 6493947549655459119124) (lf 1024123) (lf 1024123))) (node (node (lf 14966595739) (lf 1080962874132037637) (lf 14966595739) (lf 14966595739)) (node (lf 4228325409) (lf 981897974504865836) (lf 4228325409) (lf 4228325409)) (node (lf 1013431976714698912) (lf 8486529214475047567450) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277077) (lf 104463939911706) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1220741) (lf 3424597) (lf 122059079778374) (lf 1220741)) (node (lf 11879653541) (lf 1035947769988956250) (lf 11879653541) (lf 11879653541)) (node (lf 14698504387) (lf 8855446057362144362542) (lf 14698504387) (lf 14698504387)) (node (lf 1859755) (lf 15235022880) (lf 1859755) (lf 1859755))) (node (node (lf 13892706443) (lf 3359103) (lf 13892706443) (lf 13892706443)) (node (lf 91882494582086001678942224) (lf 837765192095219740) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901350691461164236816) (lf 8043708259921224646714) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085497268139327664) (lf 6493974566855176880140) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5972893719) (lf 5637505031) (lf 5972893719) (lf 5972893719)) (node (lf 3825639449) (lf 1080987063388209180) (lf 3825639449) (lf 3825639449)) (node (lf 121510733373595) (lf 9372081008709192351820) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104127525053) (lf 846773496901402644) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14966841487) (lf 1026922976333217797) (lf 14966841487) (lf 14966841487)) (node (lf 8338874188302428700867) (lf 1135026961187029036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 9298240000213807661152) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211553) (lf 12617777184) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1187975) (lf 3539291) (lf 14765506622) (lf 1187975)) (node (lf 12550791339) (lf 1080987064931844192) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849541) (lf 9297996781644673400884) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980517101) (lf 16845766704) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805715087) (lf 95666571690012) (lf 10805715087) (lf 10805715087)) (node (lf 12550840499) (lf 1008905279020367900) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906966728) (lf 8486484160886587736122) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056419) (lf 122058408296460) (lf 2056419) (lf 2056419))) (node (node (lf 14564139161) (lf 139647037456428) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559963) (lf 95663149137964) (lf 105016045559963) (lf 105016045559963)) (node (lf 138553499295948) (lf 9371954909019137376334) (lf 138553499295948) (lf 138553499295948)) (node (lf 3162371) (lf 990899680093700116) (lf 3162371) (lf 3162371))) (node (node (lf 123156108083344) (lf 1026932871938015237) (lf 123156108083344) (lf 123156108083344)) (node (lf 1630279) (lf 1144052852273938476) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1022407284762116108) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440941) (lf 7305793448880598712356) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1006739467) (lf 3424615) (lf 127556637229126) (lf 1006739467)) (node (lf 34637904994343) (lf 1144039658738401380) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523139599) (lf 981883680853753908) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449731119) (lf 1022425980218163268) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 119852807454725) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447603) (lf 927853678659469340) (lf 103916265447603) (lf 103916265447603)) (node (lf 12544182333624451366932) (lf 9372026955618059157562) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007221) (lf 7674638246268285353998) (lf 2007221) (lf 2007221))) (node (node (lf 14698111115) (lf 1144009971924451374) (lf 14698111115) (lf 14698111115)) (node (lf 16912982196) (lf 981886979388424236) (lf 16912982196) (lf 16912982196)) (node (lf 193520556769312) (lf 1026943867054456916) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293449) (lf 122060555862038) (lf 3293449) (lf 3293449))) (node (node (lf 810740302977712260) (lf 1026933973664432206) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436416069) (lf 8855274920576303972398) (lf 5436416069) (lf 5436416069)) (node (lf 15638257833) (lf 1022431474152505358) (lf 15638257833) (lf 15638257833)) (node (lf 3440955) (lf 101166881374256) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335435) (lf 3539277) (lf 108863999754296) (lf 1335435)) (node (lf 3288670247) (lf 131950455947348) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 1035923578652622894) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 1022405086678351898) (lf 614443) (lf 614443))) (node (node (lf 112159649513604) (lf 3539315) (lf 112159649513604) (lf 112159649513604)) (node (lf 8781505959783715651726) (lf 102258474057756) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523155985) (lf 9298239976024551850036) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488242360368) (lf 999877191997177868) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 83572884127876) (lf 139646432673799) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416508055) (lf 126450682986524) (lf 12416508055) (lf 12416508055)) (node (lf 123159866572952) (lf 8855419052257054507084) (lf 123159866572952) (lf 123159866572952)) (node (lf 2072827) (lf 84672327663636) (lf 2072827) (lf 2072827))) (node (node (lf 12819112079) (lf 1144013270325116980) (lf 12819112079) (lf 12819112079)) (node (lf 175926021652512) (lf 1080977167783411756) (lf 175926021652512) (lf 175926021652512)) (node (lf 843875) (lf 8855473103149164445786) (lf 843875) (lf 843875)) (node (lf 3277079) (lf 14899429402) (lf 3277079) (lf 3277079)))) (node (node (node (lf 188423) (lf 3359063) (lf 13960183888) (lf 188423)) (node (lf 15637815465) (lf 1135026961187028997) (lf 15637815465) (lf 15637815465)) (node (lf 44535388921925) (lf 9371972905825460846638) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 124809335046180) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 131953275027624) (lf 981880382318559260) (lf 131953275027624) (lf 131953275027624)) (node (lf 123709085573321) (lf 8855364999165921312826) (lf 123709085573321) (lf 123709085573321)) (node (lf 958547) (lf 87970325725196) (lf 958547) (lf 958547))) (node (node (lf 3825475609) (lf 125351036813317) (lf 3825475609) (lf 3825475609)) (node (lf 1515689) (lf 1080989262411497500) (lf 1515689) (lf 1515689)) (node (lf 9224371956933029609626) (lf 1035941170838667342) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1139548160517701820) (lf 999895884231999508) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 999903581619568782) (lf 1135009369000722437) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 55531042054213) (lf 1080987063388209196) (lf 55531042054213) (lf 55531042054213)) (node (lf 134705543946405) (lf 9371981942711529554020) (lf 134705543946405) (lf 134705543946405)) (node (lf 3359011) (lf 990906277968871456) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1187973) (lf 3440993) (lf 999913479639531588) (lf 1187973)) (node (lf 837765199679471754) (lf 1144037459110920197) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510062301325) (lf 8043699249423435006004) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 124807321976894) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456909) (lf 102258473926661) (lf 11879456909) (lf 11879456909)) (node (lf 1466531) (lf 1135006070465789980) (lf 1466531) (lf 1466531)) (node (lf 8855446076609906933904) (lf 8412724206189379584058) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1859763) (lf 104463000387596) (lf 1859763) (lf 1859763))) (node (node (lf 50029725442067) (lf 927837189676056622) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911211163) (lf 1080959575597105196) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862863) (lf 8855473096552094679118) (lf 140202833862863) (lf 140202833862863)) (node (lf 3252619) (lf 114359142055956) (lf 3252619) (lf 3252619))) (node (node (lf 11208532131) (lf 1080976068271767557) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 8043591159733843034158) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071983720075411622) (lf 124807187365900) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359023) (lf 118758262374436) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2885902347) (lf 3391851) (lf 127557308317776) (lf 2885902347)) (node (lf 34637770743823) (lf 1080990363466727526) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322920480632667160590) (lf 1135006070466052148) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194287) (lf 124809469542470) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 123151744991239) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 1026932871938015260) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308436063486509076) (lf 8265069198701746569292) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523800679) (lf 122058408312846) (lf 8523800679) (lf 8523800679))) (node (node (lf 981886983751221386) (lf 927840488210939956) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8523341871) (lf 1080966172666970156) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212113) (lf 1144037459110920276) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244301) (lf 999887088541499418) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 1135020364721520718) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 918829987132964910) (lf 7047094345) (lf 7047094345)) (node (lf 15638241481) (lf 1022401787740766228) (lf 15638241481) (lf 15638241481)) (node (lf 3350935) (lf 990896383437815856) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286739) (lf 3547567) (lf 7969930285327948841008) (lf 286739)) (node (lf 127004935774371) (lf 1144027564110495822) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638012103) (lf 9371864819434403758126) (lf 15638012103) (lf 15638012103)) (node (lf 909421) (lf 124809469132820) (lf 909421) (lf 909421))) (node (node (lf 10403045515) (lf 3375473) (lf 1818844) (lf 10403045515)) (node (lf 97318524510375) (lf 1135039055815114757) (lf 97318524510375) (lf 97318524510375)) (node (lf 113813078204559) (lf 9371927873127721943092) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718383) (lf 13959454800) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 126450682527749) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 113255335444508) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419557378146326) (lf 9371873843126332932172) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16443449529) (lf 107761669537806) (lf 16443449529) (lf 16443449529))) (node (node (lf 1279039888305635348) (lf 1008905279020367877) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325103) (lf 981896874993221676) (lf 12819325103) (lf 12819325103)) (node (lf 123709890961617) (lf 1144046255204073556) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244303) (lf 990888685379911706) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 120959031279678) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 139646433132551) (lf 7046832169) (lf 7046832169)) (node (lf 13893214411) (lf 8412697177994545545262) (lf 13893214411) (lf 13893214411)) (node (lf 1941707) (lf 1022413883174158368) (lf 1941707) (lf 1941707))) (node (node (lf 9961593089371192508422) (lf 3375485) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62125695688749) (lf 123151745122332) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 8043699252721969889338) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057660081) (lf 999880490532110348) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1252013892092182534) (lf 102258474057733) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 104465954128038) (lf 1026940568519524380) (lf 104465954128038) (lf 104465954128038)) (node (lf 12765696388194831515674) (lf 9298167931624653324364) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756268) (lf 7674566191972782178324) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14966546583) (lf 102263507550266) (lf 14966546583) (lf 14966546583)) (node (lf 5033730115) (lf 125351037141036) (lf 5033730115) (lf 5033730115)) (node (lf 1859747) (lf 9372081016405773746266) (lf 1859747) (lf 1859747)) (node (lf 3375389) (lf 96767761055776) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1368199) (lf 3211609) (lf 1802428) (lf 1368199)) (node (lf 3959791659) (lf 1144034161180262490) (lf 3959791659) (lf 3959791659)) (node (lf 12248998395249496195084) (lf 9372026949020989390894) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389501029) (lf 124807187660848) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731789) (lf 138547525812229) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1135002771930857500) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1026922976333430842) (lf 123709085556937) (lf 123709085556937)) (node (lf 811091) (lf 7231916387398939181068) (lf 811091) (lf 811091))) (node (node (lf 12416393367) (lf 131948911886341) (lf 12416393367) (lf 12416393367)) (node (lf 11585104751532957909034) (lf 1144040757645852700) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 139103053766861) (lf 8855419053356566134862) (lf 139103053766861) (lf 139103053766861)) (node (lf 1720444884832141374) (lf 122058408362004) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 2214830097) (lf 1144016568994218042) (lf 2214830097) (lf 2214830097)) (node (lf 125907840311491) (lf 1135032458745249836) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 9372081023002843512934) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211559) (lf 14899478560) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384593) (lf 3391845) (lf 127556503011396) (lf 1384593)) (node (lf 11068262641749675245580) (lf 1035953267547095140) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898132676) (lf 927840484922605620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211023) (lf 124809066807384) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 113254932381701) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 981886979388424220) (lf 31339638579221) (lf 31339638579221)) (node (lf 745555) (lf 8486529196882861523002) (lf 745555) (lf 745555)) (node (lf 8389566549) (lf 14899314700) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738707979) (lf 1035923578652311557) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227823600260169882) (lf 1008905279020367916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587355) (lf 9372081009808703979598) (lf 17114587355) (lf 17114587355)) (node (lf 3514795) (lf 127553281785876) (lf 3514795) (lf 3514795))) (node (node (lf 29140078338083) (lf 1144026464464650316) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035941177416278150) (lf 7527109347266800336942) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13282160193960348811304) (lf 124809334849548) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3424565) (lf 104464745218086) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 14765391920) (lf 1204357)) (node (lf 11745419427) (lf 119855827861588) (lf 11745419427) (lf 11745419427)) (node (lf 14564335817) (lf 8412643134799017001006) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 1022408384944848918) (lf 909411) (lf 909411))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 1144046255204073479) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781587041621250719886) (lf 9298167918430513791028) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129856716849) (lf 124809469689944) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801155093) (lf 131948911755269) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 1035941170838618140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973385289) (lf 1035940071327039564) (lf 5973385289) (lf 5973385289)) (node (lf 16376332472) (lf 14765113358) (lf 16376332472) (lf 16376332472))) (node (node (lf 10805797015) (lf 1026919677798285319) (lf 10805797015) (lf 10805797015)) (node (lf 17114325167) (lf 1135019264605519916) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976714764496) (lf 8855446081551400173658) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178773) (lf 120958896783386) (lf 3178773) (lf 3178773)))) (node (node (node (lf 303109) (lf 3342673) (lf 122058945560644) (lf 303109)) (node (lf 11879653543) (lf 1026940570734198874) (lf 11879653543) (lf 11879653543)) (node (lf 13893198019) (lf 9371927869829187059758) (lf 13893198019) (lf 13893198019)) (node (lf 1958091) (lf 124809335013408) (lf 1958091) (lf 1958091))) (node (node (lf 13892722831) (lf 3473789) (lf 13892722831) (lf 13892722831)) (node (lf 7583703085) (lf 138546786959388) (lf 7583703085) (lf 7583703085)) (node (lf 101553310987325458780586000) (lf 9298077849736501100602) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8892402629997261095088) (lf 990876589812301836) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1677910037) (lf 113258623778860) (lf 1677910037) (lf 1677910037)) (node (lf 104465551376534) (lf 1144034160575987740) (lf 104465551376534) (lf 104465551376534)) (node (lf 122610379350171) (lf 9371981929517390020684) (lf 122610379350171) (lf 122610379350171)) (node (lf 1711436586065756268) (lf 6493992585651732906004) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12819030159) (lf 1008908577555300357) (lf 12819030159) (lf 12819030159)) (node (lf 13624729795) (lf 1026940568519524396) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 8855473106447699329120) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490077) (lf 936852087324147744) (lf 3490077) (lf 3490077)))) (node (node (node (lf 335889) (lf 3440987) (lf 114361960628286) (lf 335889)) (node (lf 3959775267) (lf 1080987063388209157) (lf 3959775267) (lf 3959775267)) (node (lf 12249124497688531337228) (lf 8043618184630142189620) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389500973) (lf 124809335144496) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436088337) (lf 95660598853637) (lf 5436088337) (lf 5436088337)) (node (lf 3959840803) (lf 927840484519739420) (lf 3959840803) (lf 3959840803)) (node (lf 132505178579089) (lf 1144016568389894202) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007267) (lf 101164465455116) (lf 2007267) (lf 2007267))) (node (node (lf 14563877013) (lf 139646432804869) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124557991190806554) (lf 837765192095219756) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 138553499295962) (lf 8486511193479468286030) (lf 138553499295962) (lf 138553499295962)) (node (lf 140204511707326) (lf 7674701299961603538964) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 10625756950164750401552) (lf 112155823800327) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1026930679425286276) (lf 1144040757645852716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798918) (lf 1022399588180606988) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522857) (lf 96768029491236) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1646761) (lf 3539301) (lf 122060556255302) (lf 1646761)) (node (lf 11068532859376786243596) (lf 1135032459349426276) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707854107422429315212) (lf 8855364995867386429492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 1859772) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422773267) (lf 8926167068) (lf 3422773267) (lf 3422773267)) (node (lf 11363716797751741530132) (lf 1080966172666970140) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 46734814781461) (lf 9298194943326812946490) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852433461) (lf 82472901722126) (lf 7852433461) (lf 7852433461))) (node (node (lf 12550627475) (lf 1135002771930857477) (lf 12550627475) (lf 12550627475)) (node (lf 138551150198964) (lf 918836583665713196) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332287299617) (lf 1080983764853276756) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211529) (lf 120958896750614) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414891845003001860) (lf 113258623828046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416071) (lf 8264979110216524578862) (lf 5436416071) (lf 5436416071)) (node (lf 16175145191) (lf 1022413881966198798) (lf 16175145191) (lf 16175145191)) (node (lf 3277113) (lf 14899527718) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 12617973816) (lf 1204359)) (node (lf 8486285992611741450374) (lf 126452763508820) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 9371873826633658515502) (lf 5302231115) (lf 5302231115)) (node (lf 811083) (lf 124809469149206) (lf 811083) (lf 811083))) (node (node (lf 81000833945388945089052676) (lf 3391859) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7010555477762724118670) (lf 1144052852877934716) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 8855473082258443518004) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 1859804) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 83418980840614172431630340) (lf 138547525812252) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416606359) (lf 119852807913500) (lf 12416606359) (lf 12416606359)) (node (lf 12691792317210304249880) (lf 8265123241897275113548) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1040507) (lf 846761402273316884) (lf 1040507) (lf 1040507))) (node (node (lf 10805764239) (lf 1080962875541815348) (lf 10805764239) (lf 10805764239)) (node (lf 4228259873) (lf 1008919572671741996) (lf 4228259873) (lf 4228259873)) (node (lf 1013431976446263456) (lf 8855464095949909688410) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162391) (lf 114359544709146) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1351813) (lf 3473749) (lf 13289095238) (lf 1351813)) (node (lf 12416524453) (lf 1080983764853276677) (lf 12416524453) (lf 12416524453)) (node (lf 14698504331) (lf 9298167915131978907694) (lf 14698504331) (lf 14698504331)) (node (lf 2056395) (lf 124807187562532) (lf 2056395) (lf 2056395))) (node (node (lf 113811198697611) (lf 3383707) (lf 113811198697611) (lf 113811198697611)) (node (lf 132503030849705) (lf 918829986595848220) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709085573325) (lf 8265069188806141919290) (lf 123709085573325) (lf 123709085573325)) (node (lf 974965) (lf 846764700271378444) (lf 974965) (lf 974965))) (node (node (lf 2214797333) (lf 119852807585797) (lf 2214797333) (lf 2214797333)) (node (lf 1405154423310975000) (lf 1135030259721961500) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610245066907) (lf 981897974504915022) (lf 122610245066907) (lf 122610245066907)) (node (lf 1139548161054703836) (lf 7010555462912068419604) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 855771900466610318) (lf 1026922978548154426) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1613893) (lf 1144034160575987756) (lf 1613893) (lf 1613893)) (node (lf 130307766132901) (lf 9372026976508780085344) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244321) (lf 990896382364074016) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1253511) (lf 3318163) (lf 14899724350) (lf 1253511)) (node (lf 11745452171) (lf 1135030259721961477) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 9371783757939645825076) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 124807187726392) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456911) (lf 98959536390149) (lf 11879456911) (lf 11879456911)) (node (lf 12148170915) (lf 1026919677798285340) (lf 12148170915) (lf 12148170915)) (node (lf 8265082710607389065360) (lf 8855419042361449857082) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056403) (lf 12617613324) (lf 2056403) (lf 2056403))) (node (node (lf 7969822190145161576596) (lf 810743599364210734) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916399648939) (lf 981880382318559276) (lf 103916399648939) (lf 103916399648939)) (node (lf 123710025195727) (lf 8486529207877977800782) (lf 123710025195727) (lf 123710025195727)) (node (lf 3187075) (lf 990900779605344276) (lf 3187075) (lf 3187075))) (node (node (lf 1335331) (lf 1026932874152804428) (lf 1335331) (lf 1335331)) (node (lf 5302181955) (lf 6862999539014284247086) (lf 5302181955) (lf 5302181955)) (node (lf 1071984270166999238) (lf 1022408384273760268) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3457325) (lf 990899681167441956) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1812045835) (lf 3457383) (lf 122060556337232) (lf 1812045835)) (node (lf 26941189316623) (lf 1080990361923141637) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 1008905279020630068) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 15235317828) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 119852807454727) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 112155823800348) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308436063486623764) (lf 9372080998813587701818) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549861) (lf 96766553096206) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698373275) (lf 837768495663366196) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 1008908577555300396) (lf 1564735) (lf 1564735)) (node (lf 193520556703776) (lf 1035951066443415636) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326217) (lf 6493974574551758274586) (lf 3326217) (lf 3326217))) (node (node (lf 1026913085091496068) (lf 1035941170838618117) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286981) (lf 9297996778346138517550) (lf 5973286981) (lf 5973286981)) (node (lf 16175145189) (lf 124809334865934) (lf 16175145189) (lf 16175145189)) (node (lf 3473723) (lf 855787295105073200) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597579) (lf 3359055) (lf 114361557975096) (lf 1597579)) (node (lf 7046766631) (lf 138546787287045) (lf 7046766631) (lf 7046766631)) (node (lf 5302214667) (lf 1080959575597416494) (lf 5302214667) (lf 5302214667)) (node (lf 109412288176133264657432618) (lf 124807187480602) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 112159850864772) (lf 3252619) (lf 112159850864772) (lf 112159850864772)) (node (lf 8781505959783715618958) (lf 112155286667292) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412361) (lf 9372026952319524274228) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312604388730732592) (lf 6493920523659648335884) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 810731505810817156) (lf 139647037456412) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819259559) (lf 131948912214044) (lf 12819259559) (lf 12819259559)) (node (lf 1794139) (lf 9298140910026889052236) (lf 1794139) (lf 1794139)) (node (lf 2089211) (lf 6051252713483388846100) (lf 2089211) (lf 2089211))) (node (node (lf 14966595727) (lf 1144013269854748679) (lf 14966595727) (lf 14966595727)) (node (lf 175926021586976) (lf 1135020364117164076) (lf 175926021586976) (lf 175926021586976)) (node (lf 811043) (lf 9298194960918998990938) (lf 811043) (lf 811043)) (node (lf 3293463) (lf 127553684439066) (lf 3293463) (lf 3293463)))) (node (node (node (lf 319495) (lf 3408215) (lf 120960776110168) (lf 319495)) (node (lf 15637881001) (lf 1135026961925505114) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921869) (lf 8855473078959908634670) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194661) (lf 15235055652) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973581) (lf 3506559) (lf 1140973581) (lf 1140973581)) (node (lf 1080961229026295952) (lf 1008901980485435420) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178595529) (lf 9298086856935755857978) (lf 132505178595529) (lf 132505178595529)) (node (lf 958515) (lf 6493992581253686394892) (lf 958515) (lf 958515))) (node (node (lf 5972959257) (lf 125353251864620) (lf 5972959257) (lf 5972959257)) (node (lf 1515673) (lf 1135032458745249820) (lf 1515673) (lf 1515673)) (node (lf 9224362949183415074970) (lf 1080977167783460942) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9335178535360133824700) (lf 96766955749396) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 999903581619536014) (lf 1135009369605242938) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 55531042086981) (lf 1135030259721961516) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229124) (lf 9372026978707803340900) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424547) (lf 114359947362336) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1253509) (lf 3473761) (lf 8560226106682844512324) (lf 1253509)) (node (lf 26941055131661) (lf 1144037459580928096) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 8265060178308352278580) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399366860) (lf 138001461510206) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 14026940557) (lf 102263641554972) (lf 14026940557) (lf 14026940557)) (node (lf 1466515) (lf 1144013269854748700) (lf 1466515) (lf 1466515)) (node (lf 8855446076609772716176) (lf 8486511182484352008250) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1728691) (lf 990899679556829196) (lf 1728691) (lf 1728691))) (node (node (lf 32437539397643) (lf 95663149137925) (lf 32437539397643) (lf 32437539397643)) (node (lf 9224227824150620029098) (lf 1135002771930857516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101321423) (lf 9298194954321929224270) (lf 15101321423) (lf 15101321423)) (node (lf 3260675) (lf 122060555845652) (lf 3260675) (lf 3260675))) (node (node (lf 11476967587) (lf 1080976069681348684) (lf 11476967587) (lf 11476967587)) (node (lf 127007486173379) (lf 8264952088618760306734) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908841) (lf 1022424876948422668) (lf 1908841) (lf 1908841)) (node (lf 3408175) (lf 122060555976740) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9597722763) (lf 3457387) (lf 122060556402776) (lf 9597722763)) (node (lf 34637770711055) (lf 1135033558256893957) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609573945543) (lf 1144013269855010868) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114718439) (lf 15235334214) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 123154362794012) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 1035940071326973980) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973270551) (lf 8412643151291691417676) (lf 5973270551) (lf 5973270551)) (node (lf 1040503) (lf 12617629710) (lf 1040503) (lf 1040503))) (node (node (lf 18143888236565) (lf 98964972666932) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705583) (lf 1135009369000722476) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025212065) (lf 1144039658134208596) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260685) (lf 87971265249306) (lf 3260685) (lf 3260685))) (node (node (lf 10846892702916925472774) (lf 1135020364855738446) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047159881) (lf 8043699246124900122670) (lf 7047159881) (lf 7047159881)) (node (lf 15638241449) (lf 1022405086275698708) (lf 15638241449) (lf 15638241449)) (node (lf 3375425) (lf 104465416306736) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548883) (lf 3178821) (lf 114361021104176) (lf 548883)) (node (lf 11745435815) (lf 119852807913477) (lf 11745435815) (lf 11745435815)) (node (lf 14027399365) (lf 927837186387722286) (lf 14027399365) (lf 14027399365)) (node (lf 893027) (lf 15234924564) (lf 893027) (lf 893027))) (node (node (lf 11476885643) (lf 3408241) (lf 15571058792) (lf 11476885643)) (node (lf 105015240155307) (lf 1135039056419192944) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609439662223) (lf 8412724202890844700724) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040714415) (lf 15235416144) (lf 16040714415) (lf 16040714415))) (node (node (lf 29139004465171) (lf 126452763508764) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 981897974504865820) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1540295949250248726) (lf 981896874993287244) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 15638143161) (lf 108861181181966) (lf 15638143161) (lf 15638143161))) (node (node (lf 1279039888305635340) (lf 1008905281503756340) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200551866543) (lf 1008918473160097836) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709890961569) (lf 1144052852273938516) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260687) (lf 96767358402586) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3211601) (lf 122058542907454) (lf 1089541)) (node (lf 7046897705) (lf 139647037456468) (lf 7046897705) (lf 7046897705)) (node (lf 13758980291) (lf 8486484154289517969454) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 124807187529760) (lf 1941675) (lf 1941675))) (node (node (lf 9961593105863934074886) (lf 3391869) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3288719401) (lf 125351036813340) (lf 3288719401) (lf 3288719401)) (node (lf 62127843418129) (lf 8265060181606887161914) (lf 62127843418129) (lf 62127843418129)) (node (lf 132506789224625) (lf 81373255860236) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1253527) (lf 102263507337260) (lf 1253527) (lf 1253527)) (node (lf 104465954128022) (lf 1035947767908483100) (lf 104465954128022) (lf 104465954128022)) (node (lf 12765696388194831515674) (lf 9371954907919625748556) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756268) (lf 990879888884105236) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12819062927) (lf 102263641767994) (lf 12819062927) (lf 12819062927)) (node (lf 13356277955) (lf 131948912214060) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 8855464099248444571744) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 990893083829141536) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1630343) (lf 3277145) (lf 1818812) (lf 1630343)) (node (lf 3020251147) (lf 1026943869269082208) (lf 3020251147) (lf 3020251147)) (node (lf 100344827885064449117683724) (lf 9372080992216517935150) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315693645) (lf 855780692867924016) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 2953019397) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 1144009971319816220) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579145) (lf 1035930175722389562) (lf 132505178579145) (lf 132505178579145)) (node (lf 811059) (lf 7674638245168773726220) (lf 811059) (lf 811059))) (node (node (lf 14563877015) (lf 131950321729580) (lf 14563877015) (lf 14563877015)) (node (lf 11585104751532957909018) (lf 1135039055815114780) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103322218701) (lf 9298140911126400680014) (lf 139103322218701) (lf 139103322218701)) (node (lf 1720444884832075838) (lf 1044938477575929876) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 6509830173) (lf 927853682350473292) (lf 6509830173) (lf 6509830173)) (node (lf 125907840344261) (lf 1144039658134208556) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 9372081028500401651824) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 127554087092256) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646737) (lf 3424613) (lf 8560226107782356140102) (lf 1646737)) (node (lf 11068532859376786292772) (lf 1080989262411497477) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8117504253868195217548) (lf 8043708256622689763380) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584210991) (lf 15235514556) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 113254932381703) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 1008908577555300380) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 9298185936127558189114) (lf 14698569923) (lf 14698569923)) (node (lf 8389566517) (lf 5903624714399380570126) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404224881745549475850) (lf 1035923580733145134) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 139100906021045) (lf 1026919677798285356) (lf 139100906021045) (lf 139100906021045)) (node (lf 17114587343) (lf 1008926169741606996) (lf 17114587343) (lf 17114587343)) (node (lf 3547567) (lf 87970996813846) (lf 3547567) (lf 3547567))) (node (node (lf 29140078370853) (lf 1144026463994478599) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177349128326) (lf 7600896323561772761134) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282160193960214593576) (lf 124809469067276) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3473717) (lf 999907980068044838) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 14899609648) (lf 1335429)) (node (lf 127005338427555) (lf 125351037140997) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077641) (lf 8486430111093989425198) (lf 15638077641) (lf 15638077641)) (node (lf 1007727) (lf 124807187447830) (lf 1007727) (lf 1007727))) (node (node (lf 24740957921293) (lf 3506545) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015240155279) (lf 1144046255808168048) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092566125297806) (lf 9371954894725486215220) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722695761) (lf 14496325720) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46732801187861) (lf 131950321729564) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 1080977167783411740) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385241) (lf 1080976068271833164) (lf 5973385241) (lf 5973385241)) (node (lf 134155989614776) (lf 14899331086) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 10805797007) (lf 1035926877187244037) (lf 10805797007) (lf 10805797007)) (node (lf 2089151) (lf 1144026463994478636) (lf 2089151) (lf 2089151)) (node (lf 8302034753247350751392) (lf 9298167939321234718810) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195157) (lf 122058408411162) (lf 3195157) (lf 3195157)))) (node (node (node (lf 565253) (lf 3375445) (lf 13154877508) (lf 565253)) (node (lf 12416524455) (lf 1026940570868416602) (lf 12416524455) (lf 12416524455)) (node (lf 14698537163) (lf 8412724199592309817390) (lf 14698537163) (lf 14698537163)) (node (lf 1958059) (lf 124809469231136) (lf 1958059) (lf 1958059))) (node (node (lf 113811198713999) (lf 3506557) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703081) (lf 139646432804892) (lf 7583703081) (lf 7583703081)) (node (lf 101553901283135817486237712) (lf 9371864826031473524794) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919390896) (lf 999883789067042828) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214797335) (lf 5637505029) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 1026943867054456860) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 9298239989218691383372) (lf 121510733439179) (lf 121510733439179)) (node (lf 208915598835820) (lf 846766899831537684) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 14966513807) (lf 1008908577555300359) (lf 14966513807) (lf 14966513807)) (node (lf 14161600707) (lf 1035947767908483116) (lf 14161600707) (lf 14161600707)) (node (lf 107598382910851810972958756) (lf 9298194964217533874272) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3522845) (lf 120958896832544) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760605869320014184452) (lf 3473755) (lf 118760007204926) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 1080987064797626464) (lf 3959775243) (lf 3959775243)) (node (lf 121510062301387) (lf 8264979113515059462196) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315497005) (lf 11811971120) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 95666437472284) (lf 5436219409) (lf 5436219409)) (node (lf 3959840787) (lf 98961684070428) (lf 3959840787) (lf 3959840787)) (node (lf 132506252353737) (lf 8265123232001670463546) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007251) (lf 855787292689154060) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 139646903238700) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559987) (lf 918829986595848236) (lf 105016045559987) (lf 105016045559987)) (node (lf 1135030266232520908) (lf 8855446074954330406990) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 140204511576254) (lf 990896381558767636) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 15100813465) (lf 981896874993221637) (lf 15100813465) (lf 15100813465)) (node (lf 1026932878448541828) (lf 1135039055815114796) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798886) (lf 1022401787203895308) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375405) (lf 855787294299766820) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7379454317793767374980) (lf 3359079) (lf 14765572166) (lf 7379454317793767374980)) (node (lf 1433647) (lf 1144039658134208517) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 9298086853637220974644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735119) (lf 2056380) (lf 8523735119) (lf 8523735119))) (node (node (lf 82814444134824463330082835) (lf 5637373959) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11363716796102272647188) (lf 1135009369000722460) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48933972254741) (lf 9371981919621785370682) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072821) (lf 90169483231246) (lf 2072821) (lf 2072821))) (node (node (lf 14698111123) (lf 1135002772535476270) (lf 14698111123) (lf 14698111123)) (node (lf 16912982202) (lf 927843783054671916) (lf 16912982202) (lf 16912982202)) (node (lf 193520556769360) (lf 1135026961187029076) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227913) (lf 122058408378390) (lf 3227913) (lf 3227913))) (node (node (lf 125906229436579) (lf 981897977390645326) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286983) (lf 8412553062806469427246) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404841) (lf 1022425976594284558) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359035) (lf 127554489745446) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 990896383974686776) (lf 1597575)) (node (lf 1384489) (lf 131948912214021) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 981880382318870574) (lf 6107537483) (lf 6107537483)) (node (lf 811051) (lf 1044959918186889238) (lf 811051) (lf 811051))) (node (node (lf 79174300680324) (lf 3424627) (lf 79174300680324) (lf 79174300680324)) (node (lf 8781505959783715651750) (lf 95660598984732) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 9298194940028278063156) (lf 53331750412365) (lf 53331750412365)) (node (lf 111225344864161882050265136) (lf 1859806) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 83418980840616371656237060) (lf 139646432673797) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12819308711) (lf 123151745450012) (lf 12819308711) (lf 12819308711)) (node (lf 15101272265) (lf 8412697194487219961932) (lf 15101272265) (lf 15101272265)) (node (lf 1007707) (lf 990876590349172756) (lf 1007707) (lf 1007707))) (node (node (lf 12819112087) (lf 1135006070465789957) (lf 12819112087) (lf 12819112087)) (node (lf 3825606689) (lf 1026933971449659436) (lf 3825606689) (lf 3825606689)) (node (lf 1013430876934635680) (lf 9298185953719744233562) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211543) (lf 122060555894810) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1613957) (lf 3490133) (lf 120960239239248) (lf 1613957)) (node (lf 15637749925) (lf 1080983766262743130) (lf 15637749925) (lf 15637749925)) (node (lf 8043708269824413548682) (lf 9371954891426951331886) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1663147) (lf 1022424878559035428) (lf 1663147) (lf 1663147))) (node (node (lf 13892968591) (lf 3408255) (lf 13892968591) (lf 13892968591)) (node (lf 132503030849681) (lf 927837185984806940) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178595533) (lf 8412643141396086767674) (lf 132505178595533) (lf 132505178595533)) (node (lf 1007733) (lf 990879888347234316) (lf 1007733) (lf 1007733))) (node (node (lf 3825410069) (lf 119855693643820) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 1144037459110920220) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675210) (lf 1008919572671791182) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054703804) (lf 7674638249566820237332) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 999887088542466190) (lf 1080966172666970117) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 46734412128323) (lf 1026943867054456876) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108474179749) (lf 9372081019704308629600) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277089) (lf 104464342564896) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1384583) (lf 3375457) (lf 127556100358206) (lf 1384583)) (node (lf 12550758563) (lf 1135030260326170720) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 7600977391653600460852) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484325) (lf 12348842040) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940559) (lf 98964972404764) (lf 14026940559) (lf 14026940559)) (node (lf 12148170899) (lf 1035926877187244060) (lf 12148170899) (lf 12148170899)) (node (lf 8855378520966094717072) (lf 9298140900131284402234) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056371) (lf 990896381021896716) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 837765197128482862) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 1008901980485435436) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202833862875) (lf 8855464089352839921742) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195139) (lf 108861583835156) (lf 3195139) (lf 3195139))) (node (node (lf 2617548835) (lf 1035940071326973957) (lf 2617548835) (lf 2617548835)) (node (lf 6912860231) (lf 7600869301964008489006) (lf 6912860231) (lf 6912860231)) (node (lf 1071984270166999206) (lf 792710506875322380) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3506477) (lf 107763145932836) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1812062219) (lf 3309929) (lf 14765654096) (lf 1812062219)) (node (lf 34637904994319) (lf 1080990363332509798) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758551622) (lf 1026919677798547508) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114734831) (lf 1022431477910601798) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161191059) (lf 119855827861532) (lf 14161191059) (lf 14161191059)) (node (lf 103915996995749) (lf 981896874993221660) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974708232082422267924) (lf 927853679062138956) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980549813) (lf 101164599672846) (lf 16980549813) (lf 16980549813))) (node (node (lf 120409073868947) (lf 918833285130780677) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341807) (lf 1026922976333217836) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401054597152) (lf 1080987063388209236) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178765) (lf 846764701210902554) (lf 3178765) (lf 3178765))) (node (node (lf 8412526037914533249156) (lf 1080977169192976462) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 9371783754641110941742) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388489) (lf 15234875406) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506491) (lf 122058408591408) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335443) (lf 3440975) (lf 118759604551736) (lf 1335443)) (node (lf 3825541157) (lf 138547391594580) (lf 3825541157) (lf 3825541157)) (node (lf 6107521091) (lf 1135002771931168814) (lf 6107521091) (lf 6107521091)) (node (lf 1958125) (lf 124809334964250) (lf 1958125) (lf 1958125))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 113254932512796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434569) (lf 9372080995515052818484) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192074417) (lf 846758103201513484) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 98966046916740) (lf 95666437472300) (lf 98966046916740) (lf 98966046916740)) (node (lf 12819259543) (lf 138546787287068) (lf 12819259543) (lf 12819259543)) (node (lf 1558312547387064394) (lf 9371927886321861476428) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2056411) (lf 6493974571253223391252) (lf 2056411) (lf 2056411))) (node (node (lf 14966841505) (lf 1144013270459334708) (lf 14966841505) (lf 14966841505)) (node (lf 175925618933792) (lf 1144027563506122796) (lf 175925618933792) (lf 175925618933792)) (node (lf 1876195) (lf 9371981937213971415130) (lf 1876195) (lf 1876195)) (node (lf 3195163) (lf 90170691190816) (lf 3195163) (lf 3195163)))) (node (node (node (lf 581639) (lf 3424599) (lf 122060287737944) (lf 581639)) (node (lf 1400875) (lf 1144034160575987717) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 9298194936729743179822) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533805) (lf 1022425978204897318) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214731791) (lf 3539327) (lf 2214731791) (lf 2214731791)) (node (lf 131953275027600) (lf 1026916379263352860) (lf 131953275027600) (lf 131953275027600)) (node (lf 132506252353743) (lf 9371873833230728282170) (lf 132506252353743) (lf 132506252353743)) (node (lf 974947) (lf 90169349013516) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 125353386082348) (lf 5973155865) (lf 5973155865)) (node (lf 12416622761) (lf 1144039658134208540) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956382669815962) (lf 1144027563506171982) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089087) (lf 101165002326036) (lf 2089087) (lf 2089087))) (node (node (lf 999903581216882830) (lf 1135009369000722439) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 97926090784102505085681668) (lf 1144037459110920236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229092) (lf 9372081021903331885156) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227941) (lf 118757993938976) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384581) (lf 3490145) (lf 114362363281476) (lf 1384581)) (node (lf 24741897609229) (lf 1144037459110920199) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 8855355988668131672116) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 124807724630084) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 112155286536197) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 918836583665713180) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 8855446063959214129210) (lf 1728595) (lf 1728595)) (node (lf 1126034062429536434) (lf 990906276626694156) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 50029725442059) (lf 95666437783598) (lf 50029725442059) (lf 50029725442059)) (node (lf 9224227824150620029082) (lf 1144009971319816236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114603743) (lf 9371981930616901648462) (lf 17114603743) (lf 17114603743)) (node (lf 3293443) (lf 14765162516) (lf 3293443) (lf 3293443))) (node (node (lf 12013838499) (lf 1135019264605519877) (lf 12013838499) (lf 12013838499)) (node (lf 927851487757353094) (lf 8855247898978539700270) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129454243941) (lf 1022425976460066828) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457327) (lf 14899511332) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10403029131) (lf 3506539) (lf 14765719640) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 1135033558861054054) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858267791) (lf 8265123228703135580212) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 1022435876628267088) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 125351036682245) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025317) (lf 1080976068271767580) (lf 134702591025317) (lf 134702591025317)) (node (lf 7986683927) (lf 8486430127586663841868) (lf 7986683927) (lf 7986683927)) (node (lf 974951) (lf 7674701296663068655630) (lf 974951) (lf 974951))) (node (node (lf 18143888236557) (lf 98961684070407) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 1144016568389681196) (lf 12819325103) (lf 12819325103)) (node (lf 123710025179345) (lf 1080990361923141716) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326221) (lf 999889287564787738) (lf 3326221) (lf 3326221))) (node (node (lf 88859811084653856798556166) (lf 1144027563506122757) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 8265060175009817395246) (lf 13490512069) (lf 13490512069)) (node (lf 16175145161) (lf 124807187431444) (lf 16175145161) (lf 16175145161)) (node (lf 3408193) (lf 999906881227489328) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p36982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46568ca883ea35b22d442451698e2e148c290861122d146ae38a8746a35319e435451a78cde1d1a8d2c39d2347229c45487fea1fb1f8440e485f8e2622cc45b87690ec2229442590fc8ecb1d9442f50b98e4242e28d0c25902e2467e1c09164a33b142c281519b8e420b641c0835ea31b18bc8cc42bf8c9a46343a042bb857e019415d51998e420e0c3a851978c961c928cac89f1171464e218842d00491c9638a8725228e464638a86fb0cd21d0a2e8c59b0ba1463e325872f8dca1cba8c6d1470e55462e1c3874ca3130e343a65187846208ac2df51858b42169410a48798ed221e430e472d8e5a460e30e88a5116a21e28c0c81910c21f5a8bfc76510a145be16c81570e4245ba8bec64b0e2a45ec39290dd914a1da442488b321b945ee20d866f0e2a1ad435d874109b2147a8bcc8a9109545de2198024a2731c8416c9138a2eb10ac2138024a2e71d0426cc4d9109545c61568694a2df0e141b2516d8bbe173a8b5d145117145a63608740a2cf168c2d28024a2cb1c8416c8364a2c71bf43a05161915a205e4468816a2bf151c32d873aa2bb190c24c8415012211228adc495091d456634a9157914e22a444347558eaa1e040525155a14622128a9c66322a31c543a1514f855a1a628a6c59f0dea195c2df514b9f6e3d440c18edaa29302dc12983850535451e89588b2a24f1c548935145913e21ca8a1c24b04fd21ee43d861ca2830f5c2e8513f90ea2234420512784820dec1518749224e09fa89ec61d109e44ee446887ca2730e041ae50b5a16a1d2289bc7170a3e1aec394513589c214023a0c7150e8144c628f844922622122899c8b3226322d4408512f84960aa413f512d909244ae45a88a4a25322343ef51278fbe223445d477191061dc2892c2dd0dbe03f4193430f806a08ac0ed81f6860b0c14368830ea247037c0e947b391461eca07ac0f701ea1b7a890c2d306b9025e33d809d012e195404182550c71447e1688326a23b00cc3798120a237040429a84eaa233076c0fa51178de60c2288ac047075a10941ef511387fe100423251118cfe443e2128638a21b0114117806e823303cc08c510b81e6052c08c5109885218e2883c047080a01ba7e3cfc70d223ef2882c5a10e3a1b7a881c031012d44063b488a50e5943fe38987ef0fee1da43b288a510a243f629085230d7643ee304872ca1f30d2c3648524a1ef07ac3b150f58e36195c37a8736a1e7103c03746078c0e1cb445287690fde224c1a286170d95181e303860b0d960d14877c897113e1fca86cc0f1023d433638f855521991d8e1de86e9012216642d988670ec6432e3e9881521870fe430d844aa183018c28d50bf903218743b2887e992b1384285850085672d046e18c95056542f63438492992b0dd41c58c95187942de0b781730049325633881c70e2a1bf464a8742a13f22d43f75093a1a615ba3f0c8b510ad13663b088b689a7134c03384d88eb7424c29f42b38566366c6e187e10ffa1da43f788b3216e427c3ad8ceaa16f1c540ab817519d60de486147e19b862d041598d9b0fc233ac84fcdc306f22d040e382b31b36415486c8c9591661da442b8c94a13b125c2ba4c958ae6142c6bf4a7b86de40aa3f0c71f02ea1f82159cb411b8643bc3b487fd0566055c0b08ceb0e4229ec3f0c2d906ca094c61e837b0fc129ee1ba8385187a1f865e482a3213d1d6e1c0871505b21c841b28253213a30f2159cdc3168243bc3b488570ffa1e9453d82b319d50fe632790be85671c5453a8a79038e0de42ba8573030a061c1ce839b07f204e40648223009e1dbc3ad87e110523254159867104961d1c85ad0c906913256064871521820244291841b095d29ee6e190ef0ed2229453d90cb1b8129ee6e18b4121de1da43d281c705b229ec1b38185217a3252850c5990dd6192485b4a7b8e2a29ec85a88b70ec2212c85050f1821e13d2877c8b310921c546bf84e30a3e184437e8740a1db0b4c18650eb83720a3c0db50e98a1615ba860c24510a21d943fb884b0ec222dc1bc90c0a1cf167c2de50e58f3222743c250e383c60a8413350e1854209a286fc71f085214f286ec7150cde106c3a086c10a3d436638a85631ab61bf486c50c18e2a43041a250db86f242ea86cc66f0e81200e45f839d0ecf1d9c40150d788121c2286ac2d90dbd434e8518856a16b1c5484e90b4a1a31cac3058344a19f0f1401250cd885e14da865c7150e521b946bf50c58dce193439347f18e2a43143b488a521661fc43b088b70e8a1d1c35a86050e4d42ce1a386bd2165432645b90c791521fc2862c7150fde22cc861c34721831b0c3a250bf812209aa85ec10f1afd42ee1638344a1730b64129835ca16f07ac2d950b586fe30f2859c3490c161c9a858c7151092212c3b48761114a22dc39286050e8142be3c088a1104929ee3908a7b06b942b638a867104821d0c30e88b710f722a443d50ab8e2e138c28f50a9874e0ffc37883cca14f0a8c338837b07321d0c852c7fd214722d44594a7b8e420d7c0ab871714f6428629084e31afd29ee1298c3d04ae18bc390884b0ec222dc84e8a7b1b85427e0e3839c94f729ec3a881a5065a0c9c1178214a13b19c41bd8746a1371d9445e509981223ad284bc091030d425629e909389ce13a401250918b421a0410985daa11f1054846c3d708ed422e03180690585) (ReplayFast.packedGroup 6 0x295c538837b0fbe452c4da52898c9a1c9453247df8ce200dc924824b058e0d143fa87f9111a20143ef88bf232229942f691a7250b49fc0fd82a104fd452e019803112020e048a5527b9e563aec0c08f7c84b71d1c37382e300b6017c90a8645057249fc93d836b250a19142cc803504b644ee0f58fd084b7003c005825b0e26253c493891f128619dc12582c706ee19b431c8345082644ea93dc05b00be0ae432286e724ee49ec942d28303d64a12943c679097e1aba942c0351f3e3f3415183950e4a259a941c6e7123e250c940c37b0e4949fe2f6927d8cea1aaa93dc05b00be0ae401a897124f3253c15181eb1f9949de1c1924ca4eb139429051ef8ce2092c895c727205344ac8f75023a04640a2410c88d104149ce392927186f60de44ab526592e2270c1bb9264a04716a48114f778e261bec33487271d6b229445a88b30e813aae7558eb503023dda755c17d03063aaa932c6450dce1c4c4e1897104960b1c1a29101a2021fba931c8b124bb1d9c1cc523189de48c2927c1fb052d436e0f592628e8f00dc9248a6d24ca19ec3a385ed14fe4854927925f129619242ee85990dd616b4431918924ba22d454982a10fde21bc45987150df619a42e781fb24e20a5c11f825321b626f2938c375232149be2c39122a4db22fc8c8526785d621a6434888d0fcd49764a586490bba1664933925d13321bac2d68867113e1f4c133823f048a26f4935c2d906fe49a61b9835ca4cf19242ee85990da21b8438185ad10c6219c45a889f10de1f4c1338613048a26f48c5837f15260c9437d81fb0b9d499692f8037249229b43a385dd12de493c4a592638dd6166432482a3048216b4133926190ce227c3e9525f93324946379925c93f70a8c4fd50efa1de1b2a927d25124ba266401b9249249e29b292ec033006a0b4492e47db916a1f6a92ec3390615494601b924914da1bcc928525b83d638d23a3c747006a38f43a38037249229b473a92538b523a623d9c7b3009d1d1e01b924914da1d1c3798a1f13324944929428f85120a3c1b252598cf212fc354525784a60dfc14f525580b6017c15c52539e5e244a928c999249f07ac4a5524d8cee1d32797c033006a043c1b98f2ea34f19d42eb4747a42a1d1c5498a578cee0e3c3a649fb848209fa424c1c71f891d1e3a389fb0cf21aa425f870900ba018428d483f909222d442b856e8e8f19bc38a87470cea19ec53f896f0df60dec3a488b9113e20fc38483d724991d1e3a38a570cde1aa424a84c913c210548d38477103e227c41f8709249b142450f86fd2269469e1e985d507ae29fa3a3c4710ad6469c33d87470d51469e4b7856b08e21c54385832f06f6469c45988b50ffa1d1c35982a107311d1e02d80610e8e1352924c59f249921ce439889f103d1d1e52b84b713f619bc24a9249082618b4318874714fe42368ee88bb111a2084846524d8de217d42de524b86720dca3a3c66f0e2a17b42ea85d707a611dc4118861117a1d1c1bd821312dd49263378715242a49248ee874714fe0dec2d085ed0cea175c4b786ab050a18e2924c8b3116a215c2ba81c71225491e4468868a48b15742ca475580721d52921c38b0571490633485cc8edf22743b7804e8f7320b40e687fb0f7120a6414804ea47f1b8c32285990616078c2d68727247b219c44f88aaa477051403752398516085291bd21f243a1c323cac8a10f2948d628c806ea46721d4427521d829e487244ac8a9112a1b2a3dac1cd0f6a1e62918c515022621143c7c8a30f1d14561fa85148f67488c3b647798f661de2917c519245b1344037522b86f20ddc62352298086011419652278dd6225e44f88970d951ec63d8878191421e023dac89d0f69489643a87f4a27f1bfc280913f0b99209e413922391461de2910c1b10651487e0a8921d81be01ba90dc043008a0ca290cc40d0e11485e070806ea42b48547374a2f945e28b403747718a2a013c3b8884690531dbc44e8828a42b1c841b7521380820a7a3dfc89d0f7d48465388a7300dd483e06b806ea41b42941cc520b82a601ba428c6fd09ca148442888610fee22f41a486130e9148261228348827f04c409f8502a1f742ac37290fa8a4f0d249008526a40f0ebc1ef52058c9a1caa901c2e105be45d28c5c71d0d0a462a900c7f9100a214a8ffc71d0cfa1d328fec5750fc31f8442451f18e2e47c28fdc89f107d47e60a9823923ef038c03750f98e32058487c51f5900a1fe243ac88d10e944ee30e913b0fe947ce1518280a3e30de43a351ef91661fbc3a1c7150e861b0c1a251eda13e22928f5c69505420a5a8f4c6230c3e0e3c3a851e789ca147a8f2c0e309ba478e03682c2a3c3190c8a751df9152216240ec8b5103945062cd9140a3bb1bec3348740a3b718c436c853ca3b30f5c2e651d790be45a28eac5df0d29474e04883bd0895474625b848ca39f0a8c1ce51cd884a11928e5c771009d4256390863704ae096484a51c989ca140a8e3c12700dd1da63b487cea38b195435451c390961d028e0c17f04d146fe3318740a37b19ec357487d90fa18728ddc6770e9546e62a187390d9e14da8dbc7130dfa1d128bbc7210dba0b7c17091770a7d1d863b088a6a26f126434c484b8e2e22cc45b87690ec2229442591370c121caa8b7c25322dd46d60ab919aa367094c31c51b1a2ea18e28d7c0b7091d)) (q (ReplayFast.packedGroup 6 0x227c07747e5913e1f92407c89f1065202e44f88668ff71fec405480d8ff620b2404c7fb10191f3642a88768f9721543e547c190aa1f023abc8a30ead1f0e45188088f3f228c3cf475391421d4a3dec8a10f851b2e44d86ca8f772264365478b91261b2a30ec8810c391dd643f861c8847203c21142298f9a08a20ecc7bd03b11dce3dd81d881df1e2c077404f8eea013a3b6c773009d1dae3b6804e8ebb1dac02740098eba00223afc75f00111d663ac80088eaf1d5c00450b586fa19c438a8161049642d23fcc7f9100a22fc8a8516d8cc2166c8b643458e320d121a6c71906990d1e38c834686971c641a5472b8e261caa291c7170a45147e38b851e8a431c5c29045258e2e14922d6c5990b5916c62cc85b08b5f16642d745b38b3216ca87bc64f21ed493638e924ca34f16848d3526d896e49b2934c65524d1259e32a8966a42b1c6c90a5207808e481a8ddc71d23754aae06d9102a30f167c8c351498d0e45228afc71b22bd4aa63379162a2431c84890511984564462885c033221504660198118a54f01fc8814215808a08521f1c04707c50f9e02383e687c3011c1f043df808e0f7a1f2c04707c91d3e38e874e8e9b1c743a6474b8e3a1d2a3a8c71d0ea107d601a81f48a771c7c29d45398e3e14e21b2c72106c914fe38f853e8a6f1c7c29b453d8e3e14f239cc71b0e71026e018809a83c316940f043b38b460eca08fc033023d046e019811a8173010405c45db8b42176a86cc03321b102660188098813b00c404e411d80660472090c033024116fe2cf85be8b87167c2e145d98b4217622ebc5a10bad17562d085d483e700d40f941f9806a07e20fbc03503ed0f2e01b83ca879300dc1e443cf806e0f3a1e6c03707990f4601b83d086bb1c841ae435f8e420d7a1b0c72106c10d8e3908362a18b1c4c86245c18b3e17022e2c59f0b891cf638d873c8e771c6c39d47378e361cda39ac71b0e694a6e389929aa52b1c4c94a52498ca249228edc71f23b546160229184a15300dc85447538ea60022952d2a505520ab45ae52a598860a8c5e752a387c6168c1d786dea53f1b7c081929ea5433ecc81d856d20814a7e319929ea46304e40179230a53f18c40459166a4434884192509b9f6640541cb8ff890470ec421b801909d51d2633485ce88f31c5433784790e92426c411529d8d9a1c223efc5a104261f7a94dc7170e32335a94cc6f10bea1c2294bc64903d6099a94ac7170e2a3692949c66d0df61d22948c415092e11e27f2d021072e3f1213acf0104ea3f927a6c33d1e9916f637890d70b793cfe79f8397251f3e1c0bf8eca9e7f3cfc0be8f8aa5131b3c38652818ce219a461f4f4fa46a165a76bced71e9e060c7da527982a2074a91ac51724693ab60be81831d5949de0a381450e1949ce28c8594a4db19e4212848e9e9b0cec0374f259eba060c7704f238c020cec3854ee79e4a3b9c23a8f229dd33ba47a684751e9549ae2cb81930b1949a633c84b70d5d47be33c84c30d5d477e19e8127064d44ee33c85ff097a1aa2895c7f9100a49b2880c7132201295e12588b386fa22ca453d1df114d22ce33887ef8e2644aa3b4c7690fdd1d1e2cc88630fc616b417585dd065e1c2a393c6e30c8a0dae3898726851716843ef425b94ae00dc924825b24a2262a12dc7470e2619143718727114a22d492888b323de096c89d8a5712ea0dac1bc828b205547be12d8a57242a494433d9189133544ee9288747242a096c52b918b2276094c38980372492262c37186450e4e229445a88b305160b64934428b86ea46444c885a1051544ee928899a9c8b17b43854a5785c6391452b8e5586d639b2722c74705c6096c90a8a5706d619ec01b92492312391472a8a71136a0de48154e55806a39547e8902b03d60de44934f778fce1f5644687d49c8b1b9c01b924906ea0a2c72286e7006a191472a87251fa207ac4a14e55806a44ec4a74e4594e24a2449e428b8cf617b42eb828b24fd2a0e7e88f4905d2405252bc25b04a60b8c90a926a92cf00c401b84c908dd096e3a3803724924854541825b24a247bc93c425b8e8e1b9c541825b0b4200dc92492151c8a258c4b3864524e6295c4b84e4584b62a0c171836b0c52016c019803700be397c6ff8e5505721aac72287070546399427789309ce3106c8554a8384b616843a39215150639c270dc1811c3539c601b924924a249dc4c589551322266c32286e32501395601980351bfe38d41748e5495071d1c373825b0b4200dc924921524ee2a0c738837b12c6259c3228f769ce30e047384a8380a2017c8c286290c6218cc36d85a1002201845418381065a0d940d281a107c6124c500928387ae39ea12dc747242a096c94151efa4e21c4c4c5895512ea191437191eea51b00cc01a86f321d94a0e02d805f24a24a0c4c882b924fd4a0e941925112aa0dec01b924913164a2e37186450e493ace7ba8f1f03023aca941d25124f3295c4cd52658cf212fc248514ba14a0e6a394c7130e5142ee12590ba9e573cac0c08eba8fbf17b48d3425b84b61d1c37380372492016c02f82b924fe1f7c4b1893d14ca0dec32687248fbf191494181eb05c600d41b98fd084b7485412d914b006e4924538921504b61f7c8a5d1bb033e49323efc747242a499402d803500be49dc4b882b924f1096e3a38713006e492490a825b12c6) (q (ReplayFast.packedGroup 6 0x29404a8783a4461e0a16ec2dd00494f1e9e387848e87428c84f8742a7cb1ffc3fe90c721461d0a9f1c6db06514f8638c93dd27bf20cc3fa88bb0e854f7635f86c727b745449ecd0c906894f5e21785630a7d4f5611981f6a2b345641b553d389d61b7a9e8c67118454f3e27284e11add43be8778882a79b1b0c1a253cb81d604929e4c07701494f1e3cc812490571f3441553c58eda1f342f353c389ca13846b853038dce4c0a9e0c24b050143ee1ff90faa77f439c1e390faa77b00dc0188468a03f413c80f839120114eee8d593b9a1a615d29dbc3d30a0d4ed639082d30de60d8c31986dea767062c3d78838a1ab1c8486a53b1829a04829d7cd851a6232746de90f717a14eb68a3872a83cb0b240f282eea7570b649c753a9a28e1ca29d3c50b021e4e9627084f4a747036404e53a18f1e1e5a9cfc0d101394e763389150a7371bdc1b382d30e6e189c1b1537b821e0bb22b8d37b0ae14e6611091caa72f1b94968537585b20e0c9ba9376a72b0d84317874ca727142c2b953558c8e4d523bec77d0f254e4603182c0a71f0dfc1298364a71b105c225538b821e13e29c4c67118654e1e8d687a4a70b0a8c7d2485b90b615ca9c1c6ef0e114e0637e8744a6ff084c196537d8c961caa9bdc80510ad4d9e19c9366a6f332ec24b8caaa6ef0e0c3a653758c5e0d929b9c50926154dc6379935ca6df018c08d536d821e2d229b5c1eb0dd616b29b4c61b06994d9e1689116a6cb1b9439453638dee1cda445c68511154d86377870ca6bf0b6c10a535d86721c329adc2d106720c1a9acc6f90dbd4d5e2718520a6ab0ef42d95353883619cc23d435786ae1b7a9a8cfb706a63df29a7d19523914d368c98638a6970dac8a38744a693185428f53478ce230f29a2c16110a14d0e373836aa3af193413350b18dce42c48eb485f90be1d12893c673224d4d062ee85d6a67f1b9c394533d8f16229299dc76f0f094ce60ab8522a33b13848ce533781b211a299ac6e5256e44b486853338c120daa998c6870c714cbe27084f0a65b1bf4285874521a615ca995c2d30dbd20a6372850b0e52229c2b944af905212ba994d17f117a1d12993c08122054c9627188a2a647053c037524188524902990c4b5263f15042c9531d8dca1bf428593130ae54c6e1d583c8a63319f43a55317a162147c3048611262b3ad41b5530f8dda225a451c6e5114642c428f88b7261d4c4e42c88570ec2428c1b586050e814c46851851f261f18443a0530d8e12175428483d30a014c2e2ee8708a03717741e985d49ed7406c27e8f6aa613451c1b553078d021752982c1df03e54c0e08784f926030dac97fc837115d4bf61d383dea5f7191c28586e909c20ef4278844325f3205c41a52f78a8e4b1a97ac67d080610442ea52f38a2e17c438452f189de3d8a977c10f1e894bb68bf88bd23b94bae1df87fb009d4ba632b86f50e693efe20184050e113d9e7df8fb909fa3d9a973c5fb0b790f1e32c83c721cd4b9644a88b6a593195c96452e3877a4812970c6ef245e1044386472d882a1cb296fc4c10b294b7611e8602a5b714048fd884ca5b308743b752d78296047296ac2c7068d46e632391b8a40b481486852d3916e45e486852d18c9a0daa967c3bd20c1228e8bc876111454b361de850b09c21ba427852cb8eae1e0a964c6f521cd4b1e32d8734a58b189439a52c38b0e1c42960c4b5084a122295fc6ff117622e443a91fb110214042ee85090e214af6342874a8fc31f842b952bb8b5613c495cc83710d54ade325836aa56b196c2a28734a56744b43944893892e224a958c64b252644b41b552af9042213a956c65b0e6d4a4e2729275882e147a920c5410a6d48fe341855b0e951cb6389824b0e5948e611981f8a45f1bbc385521d8476180a904c41b0a3d481627891e7901e21328ecc5dd0b5546e61de85aaa313092c1a6513f8d061d2a40fc81f226347ec2805127848220ca245c62d091543ee1d383e2a1f31d4c3ae50d1882e42aa3a3c6eb0e8d42ee389923e9e5f0b8c79745278e32149a859c71722610afe38982be8c0f1c4c30350a78e264342847c59b227d22d6267922e9153105c87c48518e322142451c71321f5025e01880968eb71c7c3ad48a18e2642ca44fc715214d16f62cf85bc913b1bfc8ec489b8e3e46e244cc671224d1d8e3278762912719ac84747498b361d22446c7152525222e38e9188851f1c8414748838e3242ea440c59b248121fe022923890fb08e490e48778e2a49d2437c7192411219e38b91e690cb1c4c902486181b60b0a1a4c719069116ae2cc85aa822300ac08845cd8b3617320f6c02d03d90f0601783c0877f00bc1df40938052024a04ac0290129049601d8124822b00ac08a40a38072028a052c039014902a601c80a8814f00e405341ff807a07fa0fec03d03f9045e0158116840300f410041138056044a1ecc03f07b11d1638a87448b9f166c2e747d191521f423d3c8a90f4d204e4548812906322a44184855915221923c5c8b50f151dce45a8772907722d44374805916a20ea004c88300111f2644187c88efb220c3be478791061e1a3acc89d0eb11f1e44e87c68f3322743cc4791913a1e42114c80504511f6640287d88f5f20143d7484390c2210a41bc861106d206643088188f5b21843d64833911a21f2416c88d1115076644f81d881df) (ReplayFast.packedGroup 6 0x455c8b8455b956e1a0c2ad9198a91f528c55d948f158a18fc35b836b05ca2b1c27288a5235a14840ab9374a91f528c55d84e50e2e0b9456386890d6e1c847ea8abd0dde525454b82bb055a394472786df058a22543c58897110e1f3c4268ff9069e523c32f874ca9530e0c3a754958dfe5252a53c6ef2569528e1728ac70aca529c31694a2a94f0b948cc8ac6a2ef14fc21a9176a94b139c274817506ca095c12c8024a6134c248a854a382ea14fa172c2e5157a3f5456286b7294318fc1b5949f8cc62294a4ed0a322c5526e98492a89147228c55c5495a92a2b02a4cc41508ed525e2ee8692a92b168486a54938dfa4c52a48d32515710b9637e86630e8222ec41682e5156a12943208699055a2a5a172c6630e8222ec3ea882d116e45e43b0943f158a1bbca4788b90e2a1adc32d873d1572151455d84e30a3e148430a8157112e0b141af83750a160b92a47c367152e2ac4156864322e21a642ee84950942129455b8ab50cb61094a37826704da186c046846b0a8a2aeca46d0ab1571522e37790d4a223168488852f1a0c64bc484054898e862294394548782ea4f5aa40c87529015216197922ea90710bc2445481915a1c9aa3fc38f0e9951f62ef866122e143e611982b889533f5456242e5917a1d9445b90c722f222e44078fd5157a1adc46888cd0ae615bca3e81c9039612a4a3f90f915760cc427191cb0a3e13d429087a30c36108408582e5068a059aa3ecab1117a1d9445c880f1faa2af435b856f094a2ad42a28abb09c613d40829366a1f322f43b288b722f222e440788bb105a198c38a8fd5157a1adc46888cd28fe2aec271947d0ae615bc28f84f50392072c25486090c2a108420f810b0d2a225c15782c921f151fe45e87651faa2af42a28ab5094a15baa3ec8bf0ece22f43b2856f0d220e62a3dc17523353f563778fd4a8f3038c15c5477a2a2184c1a254758abe46eaa39c2ad04cd51c608084eaa2e3190c8b8546f83c607ac2df8abea8db17a433a86a8a8cf21e43e751d9a6ee2b1a7ead2f7156a2ae47ea85431576138c20b946723b20ed41de8abf2492439c2e2851f158617742f581e3109e2b043ea882d0cc2190454b82ad04da110434b51d9a5ee2ad47ea854315762ae427186b723b219043238ac3157e48142849298a3b33f542a18abb15724bdc55a946d1586105c27186b70a3e48144278509248e1adc94c870923b22afaa36d2f7156a3f542a18abb082e2ae427186b728da51bc55f851f240a213c8bf8509102e22f42218499156e1c242f58ac123ba48fc56352df83a24b7aa37c4e30d6e16ac2ee87090a124812a36c41709c6218ca35d1ad0a3d51a6923884ea8cf2ae497b8ab50cae2afc1de8fd50e66435c81754658b56110ca29c81910d5435e1e8840b21ad3f5697b87350cae194c54b8ac31faa0aec1568ab9156a2afc1de833925c20f448004fd595722ad455f83bd15862a5c55881eb1faa145c1e882bb055a4002a26c5570e95512e11b81f89fab1c247ea935d88160f427eac7090e1a08f40fc8fd48d6f514ca2686b7156a4d7455e86e125ed1ade370944b158a195c35b8ac321ea2ae43768ab10bea16fc17c922e8d6f512c562865726ba2af4370864121ea1cd455c85430dda2aec558841706ce2acc54b82450d6e518c56346b7a6ba2af435b865f0cca1d2c2ad8ab68d6f1ae435b86bb0eea45fc28f54638cc60de49f0546186f209149ed545f8bd61c3a9aed35d2899516e9049451a2fe22bc395535da8a22b1c2b5935d0c3e196c3298ab5152e2b0c252874b05760ab4803856709a5512619785090e194d76370873726ba2acc1b39448a6bb0d0ca288ac70dc20da419c935d25c2516aa2ec38f2499516e2b5851b028e0e3c88f54598e3a4fcaa2bc819111d5146a289453957e1ba455c5451a8a25126a248ab0a8a3512c562865728a6514454b54558cc619042528692a8a7512c56286b50dc21cdc1b38ab306f21d12a28c8b7218e512c56286bd0dc21cdc1b38ab306f2513e1228344a89b2b14a25c6e5157151263768ab8a88f091454b51cd896a4732876c2d321da0c1c0a5811a90ab21544435445a1464542a21c65908ca11b487380dd0bfa17ec03754418bbe16aaa1fc63f0e5550f619c911ea87745543a05439829a146aa1bc2b31b5950d6300825b00dd202638086de81fb03d4a1540fb81fa03ec36f478990121e22a19c681052d50c6a14875ca85f187c316846888df11bc3128466a85b118c22b86388f7303343dc84aca857052408d41ff8b9607faa14c7950249509e01480c90eb95096313863708d5508e074817d022550862c286ae89231be42e243bf89de0e8c1df448b89161242a0fc67d0ea11fee2b690808eff0efc3fd877ea83b4e4428d541b80da01a428d539180d24e42002c125000a07f2a0cc2c1047208ec3885417829e074aa0ac40507c9504e0c8874ea823019c0e9540f8c3e18b4235540d8d224222a05c06d00ca136a3aac0770ea903c6078811aa813037c160806903a5501e1c7874ea80b036493c5403a762046c37980f4a2b318fc8ac540187e21dba9ffc0e309b601b416053fd8c7e4d0a9fdc2d106494fe634082130bad4fde228845d0c714fd643a87ba81ff03fc36f53f385a21b7a9f8c1df03ed4fbe079811aa7db0c5436f53eb80fe02629f4c3a721f617ac1e653e780e6)))) (q (q (ReplayFast.packedGroup 6 0x44207fc10101fd555e3cd8124aaab4f1ca8650af82a25482258d0af0961554e296854caaa31c0c36f554f830254f2aa6c40b0799552e20283e2aa9350a43c6554781b20262aa2c0d922054d661689358aa870e9c1ff83c8aa83102428d553f8192110404a553d80ea0252a81c23d00dd4e8609693a12a0554ee03980bd014954e62fa86510d5554de20183de86230c4436f553581e6544aa00c03f280154ce006801500dd54c6005801300dd447688e811a85ff03d408d42f585fe0bd436f552f823a447688e80f4a5d700fc1d192eaaa5b130491a552b8cfe175aa11c135284554a617d910aaa4f02040418638a97708aca5d552588ea02923c9c02b0f25548e0689102aa4300c406c806e8ea31a0c3a8551f86ee220aa8ec379048a1d0aa8dc3ab079d54663289258aa2f158c29b428985120a4c31c426d81d20ba4088426584ca182c13647b5825e03ac3da8124aa2b0f941f38067003a02e2a89c14d0235430603390c0aa2308640eb81eca7434e84089550f89b6135432a846c890f0ffc24392fca1e7038c879550d80ee028a180c301299d542e19c94cea987530c597483f89c620faa84c04100a60a7c1604df3817e37caa83c3391e0d5416096950381ce0492a08c82d109d1e4e8e5879302254f562cf85a527a90c26035941082830c2419380f1828203c23f6d1cb0fda0cd2a80c45b013153fe017802d1c6d53f60a593ee9bc303140668de0a9f7006408d54f99bb6060c6ff54f780fa02e2a7ac40329b11ede8e587b7039953ce0be80e9246153c62c48734a9df06440c68326a9db052409054eb8d9a1c2aa74c0f3023d1de63bc81cc9e0f167c2d28f06a9cf427c3f154e580320262a71c0ad091d53861a5861b0a4907de2cf85a5046e07da95dc647077a4aeaa6fce7509de3a42715ce2909de38aaa6ec4e50a41536e2cf85a307991f362cf85a125ba487473d476d8f9a1db2a6cc5a10b460f8a46cc8d711b201ba467c8cf11a601baa6bce911d0e15b471954d58bbe3a6290dc6db2435534e0e980690286534636d85a10b4a0c9c194838b0429533e0a5812095d32bac2ef8ae8868f22dc8638346a99b167c2d0805900ae180a895c37d2256220aa65cde50306380aa64c195064d531e2cf85a3298b10241e654c39662177c59954bf8bfe1aa290cc6cd081e48627dfc6cd1f7d4a0e0b9816f22cd292e31486310b4201040238a4b09264a0c4f84f07846a07da746c1211c0d39ee7198e59072e394270ace7b1d1a13f470a4f058b3e168403580690c053bde03281d29ddf043c6bd4eed90a647d41a3498d82c24b524bfc6830ace1d42187c03b061e3bb2190c61f0c4e0a6a187c3210de600f4778831b1dee0c8401f8f0721b23bac4bf8f0921521bc43808f05061e2634788497fa1b23bac01e8ef106363bdc190897f09de52fc782497f807a3bc44bf82e91dde1bc418754bf864200fc8548f069bf30e9c1e6498d9dde0ba42d4898c864300f4778803f1e0e37e4a5f840300860c8418d870b0ba64a8aa60c42f091d52fe01e8ef106361c32a5ec5d30e1152ee0ed81f2a9730b7c12b835ca96f171411b90e6a92312942508bf8a897036c0718468a66f038499b46a58d4a1a8431c5363808601040df4e8f82ea0b968bb94b68397512c56381cb05c916f621485410a75072e7ea8ac50dfa072c46788d305b20e04a5b949115750b96a258ac703960b9456186b7119e234c1c082d923be52dc55d9317158a194c377873706ce4d8c91787091d1e16f428d54b782ea523c1b251778dba45daa47c63704ae09643ad547981be49e2a37c3bd28c9512e0e582e5158619dc8cc536395622a5c2fa944b157e46a60f58fde9d1f2ac454b8abf03d63f7c11a81f89caf0a2c93f86b3045a51e2359c6750bda1aa2155c65304530d9c9b141cb85ca2b0c0e58ac703cf0e2492641cb8d661bf43a088b70ec2072c8ec8ac48397072c2708ab88397523c55e8ab90a161bf4a478abd0d661d0445c88bd0eca47ec2b9856f0a02140c0e581c9092a0fb409181e7065e0b641c0832683cf1bf43598741117247ec28186b7116e1d84a5b836715621bbc54b82e51586194c3f2871503ce225c1758e571d1e1c1ca3741e782460b9456186530dfa523c3598741116e1d84a5b836715621bbc39a8a97117e1cfc46888cd0e420b14165812507023c8c3cd832d239607ec8c282ab03ce1b7c11485290bba46a42b454b785ca2b0c8ec8ac5296b194ca59c6ef0e6d4c5e37e84e5262d523e2ac948f157552b6292917f117a4aa2a47cfd511462b12a46c64d262947669b28ab8a12b1394a5746b38d662b1c1c4856723fe2adc3358ac08d6719bc55b856315760b9456186b70cbe1acc2729317158a194c3378ab70cd22b04307860d0c22233c28f884d22fe225c45e82c50e8a0dd437785ed051644ec93f91df0e161aa4071910c8d671bf48ec46b18d66187c35848a389ca1bf4451489d8caa1324354455b8b362272172c2e5158e0e0ca47855b15761b741728ac7119e234c29a87510c5e05d41b245358dba14a429a909506c9156e1728ac7295a156ca5988a5235a106ca4654b3a95a3f54562863f0d6e0daaa56cabd291e137ca568ab70cca128454b8643055a1a6444394b1a2f24822a57c36b225a4822a56c2e5158e52ae3418567233120fe41f9208a9471d849fe5495a5a2) (q (ReplayFast.packedGroup 6 0x598e2ac95e0acc315642de95e1216d597e79996211d3d5976b1893870311596e2928615112d5966a7480f10371595e37f8896a68344a4416827f0d2a07ec9a0565583f60cbc19247c18f821d7ab29c409079159462719634a33310948cc564f855a0e72b25c43d0d311246248964b0b7d59361d5964b88160f22b24c4b52c8f109423556458cce45c28add15b0d31590e3638832a213195488456418122193c134563f80d2018c15c563d882a112a7c1c0db01313b0e79a8f8303023b0ab1dcf431da2060c7d756398c9e20cab1bc23905710ea61d48436ac6b106c29251378cca44da8ccc4b5091d4636a47917706c5433e37c90ce9f0b1a0c8cc4f398abe4662764c383231a0d92230cf391f0a0604764445588aa118431c5633811a57e2b13c6e9077a589cb18c4e32c5958be2ac85bcac5b105c292562baa4e0262b14c8550d29589ea3485b2ac4b109445456238bba0cbc387562181b60272b0fc61f0c5a11928e6c65b239958763338694ac37043c7a0561984a60e141b050cf8cb2439c86785beac2f07bc012560b87023fd285cc37f217120364068fa09f030e14af8480d9d8205fc7c0404f809e20342564fa39f463ce40be8f84abff582caff8bd0ac2b08bc10a561381e20c2ab08c63d0bbe51f442a936aac1f20ec4425433842650cab06c3931f45582e15682a31889478e03391e2ac13138c2925607808601040de560581c60b0ab01c3b109d558068b88bb4a6db4db464e55ff85522d7aafec6430122126485955fba45200928c3d187042957e6321826885cb05d42ac82e4a19f07bc86754b78b8a52dc0f955f790ea17428d7c6550cf2109493684892a4637e423448a98d0e46ba30ec4170c3a20cc8fa884f115156eeadd9162abeb01fc04d55f38bba1a52af8c253224157be056848aabdb094410681e0abd70a8435845ad8c8a1b8c2d655e9885214eaaf3c649238157960bf839ca3830a8c8e091ceaab7199caad55e38a7214ec27484350049578627384330a6d577e32a842924821b6431c55dd8cf2155424755db854657661209296abaf07ac1229472a3d71a049fc82130bba47aaadfc8a50c2656fa942d2850515575684893f92ba710141ef51d585524752ae8c6710552200c8d555cf8c3e1d3244dc73b0c4a226aae6c2a50482519c13455cb84820a9486292970fb222c2916c4cf2459560e9a191ed1105513e163944ea86b17fca1a54438de2510a975c3eb25d50cd60988334aa13015ca8452a3808e4a8a859c41721654cbe372932eaaff18fcac1555b8c7e55faa92c0eb2ab54236337908ca77f19649df53dd8c1a4f72902c4e324094b8e37492e2a42f010c90b426d826e09b29f4c0c32a494f9e05e93e6877f0fbc1df41ff843a07fa96fc55d25bd4c8620593e88b3b155499041d98b3a07623b9c59d0ee556b606d95acaa2f10bca8b53fb86724fea2adc66b0ab551b6328946cab9308cc0fa47498df61d22440c6fb110121fe116887ea2370eac88d55c784722182559c1cb1565548e03e9522a9ef05249f7430f80720c3a6fcc3ff1bf1034606894f6ab8b0e3c4bf52fd87fe4bf288cc0352231563e34380b7053d0b5e16b958e88a7114c6bb86431745570e3fb917f0a4957068fa88b10e5156fe84f8344ab7b058429154898d7a5222adbc5f5249219d49d4d5430ba94d669d49150911b0de40b087f90691114e2298d7b0cee2e8c3278d090c9235cc3268d790dea4ad46b390f51116306444693771985223658b8ba30c9235cc2cf864d1af21c6c304860b068605841bb836906921fdc8bf852509be4d62229c63b1746193c68486491ae619346bc86f525d256f46ba8b17256a359c2cf871b2b6e330c4468c190cf6094c31c8453249156f62f4946d08b2439a446c37b0c9a35e43278d090c9235cc37a92b51ace182444695bb916e56e68bc8866ab6f1824305837902c20d243fb917f0a4556d626c9150ab67181430593daab63116c35755af86f619c41258743114a454445b90c7068a1af4394520b8472482aad6c233058556ae11981f28603052c18055a981ba0272ad3c40108fa0f92180c30105fd569603680670581568e01d81330edd56860368067057219ec161559f8de216faacec6790d5a566e312848eab331a1c246559781b64a9aacac0e103a5564e06e845b27d555860a69561023556461d483c8a1e7038493c4089847643ca043c089010e18e2ac7c2d50049563624080d781ae1352ac5c679084a195431c41778eb605dc01255898c96105c22152178286485a995c7212655561e16a82d72325561620a8442ab070ab49689581a2ae1a62abfc2a90d2955f637792f6a78f10041f0429da79203ac9e34295853a18bc14a557b8cce0a02abccdc5188e36fcabbc5eb27f1119e233846b0cb237e2abac8ad248e16caa20c63d288155ce0a4811b27de03dc29e557181b24a9aa52c6dd294955be881846eaadb0f5c2ef908eaad7428c9544fc983d63f22ab4c5650e9d4e8607393a0a85306440cf853aa22b122c87d9543222a19fc24747eb8ca216fa19ac33528521faaab3c3df2a560f8aab2c0732ac93bde0348ef6aacb02f404a556383ae07f2ab0c015001a0534206806eaabf100c037552580ee5492aadc029019a04bcaad555d8e0a03d23bcc7790129556e01d9430aa030374a805559a8021e149e45549aa92) (ReplayFast.packedGroup 6 0xc4b80950e861b18fc1b540f385a60c3407990ecaf4f043c7a857a58cc619bc6a757a3808601040da55f7ae5a1d0229bc6cf0a6d406e20a8693203611da9a4c8ab114a225c8d69348908357dc42057a1a28e4aa22f4c6510bd15e7e12596aaaf3b53a408f82e106bd5e6e1b391210c4e08a2bccc719048a58e620a9638a5db4bb443b57978ce25e5643b979389b2458abc8c66322c51dd63248774af1f021c0bd573b8e2e1d0445c973b116d46be25b91aeac8709143219642af1b44641945261a4c24a5aaa3c07f2a8d21a60f5936b10d20bbabc5cb7521ee329ab73c679096e5b9cbc4cdf908c95e1e21485450a791cf632d873ca9cf0b1c12281eb0696539c17755eb81220ef43249247102e1f548dc844d2c82177424a95eaa7b70df4338824b27b55e1626c8520af07225cbc0c84d0a3d479e27a91e70a3d5dfe05b86872efb22a431b829aaef7027c14f5779a13e218a2f4c5e90d555aae339841510f147b68f693968fd3106cb5542ed8fd20bb2bbbc0b7037944c689888b8aeeb1b7416e84330a7d5dce1b990b88ba319a42e8560986be53a47a148b3848a19344595333a6665822bb8c8af267d07c637c81f106155dbe163933d26855db6b6888aaaec75d8c62e42dd85b60b72bb5c38b20555da60e081b8aecf0de43f8576581223b2abb1cc8b093231a2bb0d5a92c421ababafd51d0f9d5d6e217975aaebb0ef4597575b8ac614ea8f6d1ed10dd5d66327974e8923585c24842f785ee1b7ababc40709115d5686396cf10f55d4e36484f8aea3428c3e7574f8cde10549f0574d8dee4fca3a8c5610ea15d2e1bd939cae93026cafa8259233d4ea633a93a8a2e745cc86841f183e207bc10a5747871630ca9d4c5e92752439aba2c0b705295be6b7c8bbb054630caba1c64b2b055d067af907f09de4182b9fc0d9282d5cf60ba938e8e7b151439e573b912e45e49a446cb8e2a1b2aafdc65b07020b6421496b302ea151412c82570a7614f42b184e709d2543cafd573982ea5b62b9bc5691ec5225638c90c711294ca69948876ae6b02dc93656e7896e5b9cb81572d8ce25cb2b99c2d906fe5cac9149166ae63198c31f9308abcf0904af35477858a0d12365d3dd0d96225c8fa88b928ed4f7630b93dcae5f5c94671837b17d952c6a5888b6a363011439086550cf64eac129820d02da5ba48d8572d8cde302aae0d5c111054d66338837b26b15cae33d91b2ae53410481784ef1e915c9e3269308ae4b0de41bb8c36ae4708b415c5721ab421ac2b8fc71d0d0a46cab8ec10f1e915c6e33e9708ae330aec7fc57178ac244fab8ac38f2ad15c4e2b292bcae233f0c7af81831dc55c3e37b92b4ae1b220c61a570b8cee5c262b2874aae0f0d6431c4895ad9e2252b82cc7f1ce231a2a87c061006e00c402d950f27795c0e32a84b72c8d5c0625b96ff884a11a2b7ec40707a11f860b087e0adf7571456656f9855a0aa45ab554981ce04b4aa455f186ce57c2b7bc30706020c32b33c0872ccd1f863f09356adeb048c28156f38fb2214ab78c67d0ba95876154961ca17f42fcac2485d905a2172b77c2a90cce1a62b0bc037006a1712248d617092157c61c395f0a5c7138c97156ed86ee5b3c39656eb885211aab32c64d25a20a8c12096651159438e2cd866b083620ca2dfc6510d5a438c2df5651ac4a5942b74c2d90702467c0b8922902da459ab73d52309195b9612082a32c815b8ea93809aadc355dc6de56dfa13e5b3ab6ec6310dbd5b6e1c082e4ac5f05d4b1756d986e6466a8f5c38b23d5590eb21834aacc31504b3056d78a125b0a412c55d10495b5633f85d4ada31b9438996d0ada70e7409d8778ada31384b2b56cf8c2e1b1c1a256cd8bba5b0ab65c42f0a751dde3a98776ad93048cb63c1fb06595b16078943cad871bcc19c870e86c30d941b082d306e53fc67fd8ff0ad8316a41e056bf8de252dab5ec3fb0edd3ade0c08eb6ad7753b47d756b9877a5612b5bc10f13355ad612996b382ea467ab12c157233d209625a96248eab2f1c2ef8bcc895b030c256875510490a0e01e803905055ac6368870ead5f1964acf56ad882a20ca396c64b0ce61cb2b55c67310654cee9e4813b26755aa60b09650abcb0914156886f2bca57e2b39d09f235a138c0b09672ad4f17749fc56a5808a011c2ed47c983fa1f243cd56a391561ca2b50cbb1054630a2b06c3bd09f13feeb068ffa904f209c256569f8c7e1cbab4ec1db04295a6e0ab81868f6305d476441cd8f6207323bcc075018a05fc3bc4fb587220e5c7da569981d20442b4bc02b005e13e2b4ac6590b815a4e2af92bc9d930b64764533b87f64ceab2bc59b2cad5a461c9818481eb03d408f475f8f961d7aaf6c2db2bd91fa641b87e8ad1f1264ac2568d885e22a2b45d2b90b6558a637486412c5246e2345c3bd0dd2166420b8641248e205c41991b90d16110a9adc6f326b55a260b09684ad0f0e2c9bf568586ee092c1a456838aba22a2b40c8750ab559fe1229641012221bc1ca8186a38f06ec0dc80ab238d514ea29938cacfb07ec2e7567986ee092cb3c567b8b3619ac419567982c258c49008348878b008c1e294b6acef0e2ca195675a2f2431cb39c5252ce3186c1a4566f8d0e10bc31c566d879a11bab35c38b065559a69fc8b44a9c346b484f94e0ac630584b18566781fe05eab32c7d504d1))) (q (ReplayFast.packedGroup 6 0x5f2ac3ec1fb228561ee3318671183961e61bc93cca28f451c8d553a58a164e92c3bc37d235561d629f857d0a79097e30d825eb0e7024476e53cda3561d1430993cc890b18dc242829ead935b24283587184961fa2c37c83110b15836271960ca047408c7e7586d8aba122ac35c42f27ae158c0d095dd24da619a9efc7150cde10549ef5453877a514c9aa4841824607ec4208506b0d3177c82b58678aa6545a8b0c63d077a45848c758658dfa4c92c31c663235561862ef855ab0bf128439788a721d141762ef905c995332a495b585d81c6135a8b0d1612d1d616ebed91b8b0b35a9c8dc58578a164022c2ac4e3295d5a06b40884eb0a71584c2758518cf64422c27c42f0a7d6136214853eb0971a8c31c58498ce2092c1be9029a0524d92c23c03f007a1742c22c6772899610e32a972ab07f4544c1ed14726c960e61e981fb0ba1608eba590c92d09607e3378740ab6b56d443b5539883644faa81c3892823157c3a752fb8cca199c60a51f9915a20b4aad476d8de21db28abc5f50d61097e12f844a99df125c20a92fa8edb19dc66345e58eda1792676c4d31f7933ae868946926a933962448cdd88060f8a669c2a9226d331e32885f52a724a6497386a923f21c2a65cc0df058532a68ab96ee97e3103ca814b79a2aa6102424ccc7109233746768b792afa32a25bcc43916f2334c20b8cb917e233941de8ced0dde435c8314bf1882e2fc465cc84919ba157c2ae8cb897e333b432b8417109233745f88ceb0bea46ec92c8cb999de32e489fc66f2b752fc620b8bf119de42ce33195ba97e34af489f8bf119720aa4c049411226d420621797e696f3212466e855919da150caf0843925d233941e792ce95d7193c04890b290932124c1c8cb90ace33bcc0f856319a64a4cc1e84172b762de442787d50c0a184c272867919da194c57580912c82608c859484999da60e465c983d0ca644ec2b58cc715d6142c840851b02a22122c1ed839197233acc1f983d10ad60fec0f8ceb094a43a46635839b03e60e46699293235a215cc1f5841855a44dac1cd81f3072159467792a9117a1d94c1fccc73077125c8745839b03e125c23884390ad6331c285856f10ae428c9548cef2376134c83c581f9952607c8d690a3307633acbc8983919dd60f685197912b8a33bac1ccced294e501c6698cc70ace60e2c1dd81f214646b46768ca9198e1bbc95a8cd31ce2219c65c861122c633bc2b391bab07339c465c583586f65742878c6ed21e1607e66388570a162bac98ec1c70ae533b6676983519ba60e46778cc7303e4c72c1ccced3072517467558398c7e501c2b385651972334ca2dc4e528b560d6c1a8cef306f157ca0358358dfa331cc1a932519a560d6c168ca9198e463c45290a3255232e421788ad105a192c2ac983517e202dc45495dd092a33ac3318699055a2de2c1accc7231e60ce4529831a14660be37e974aa17b02dc45490bd09760f8ac16c5593057150484258298ab24902c13c6530e6960962ee936ab047125415086aeacdf0944b37577d816e1a1c07080df2ef9608635d836ab03f071c575581d816e1232002c7990f8e0012c0dc0730145606636f80ff0a6205eac0bc6ef0e6960568048f3d09de4002c09c4170c9e024422483f3271940661ca9018b023026c04e95f52c424e8c00c8063023a3e8ac07d1b9077a514a865c0910c9e432a12cc09b2bea09641b147a380121e8c0b3580d8caa4e3c36d92032e55602e25b867923894cc61299330b013139490445ad8b5a48f43935807905a1fd2bfbc6552fed5d3620b8832ae571c84b95562f8e365d32afdd62f2bf55b061fb96c0878b19641e2566f8e3e59ba884c71f2211577625f95dca1db1bf4bd9496792ce43b29aac6e926a9174637d85d0ae031954b8056e98c665ba28dcc6e923715a362b1968ca6d719249b55805a20e01bc020848aa4cf19249b581eb24cd600e32a86aa9e4b3c947e057ff8aae150cbff8537300318b4a2657ff8c3e5132bfec40d09a9511e1259446aff71324235846f281e109caa6889caff310a432d85450a6d5fde26486aeafeb12dc24457f3892a11aa37bc6f7258d5f9603597e4afe35c5c26a57ef8dee4bda282c03f00761412bf6c6572c2d5fae0488b9eafd3024476a57e7816e42f285fc415217d5f9603184d6afc719942508692afc30ed42ee92c8afbf46b473857dd84960d1289bc641226d5f6e91e836a87970e9c1e55369a18e45e49b457d98cf21232bebc5532eb55f562508698afa712943208698afa3198c34957cf894234baa4cc49729315f36325864515f54d3633c934c8947128c23b47c1805a1f04a885369a6d21492b56c64b2d595f2e2cc86472f8d5f2621785550a7d5f1e38c8671049620cabe2c6f70e715f0e25084a519f95f062528c56af7f12fc2ae8592a5a74b4c8a854b1a9625eca44dc5590a86226abded1f5117e1fdc8bf84e522a2184429257bb8ca64a1abdcc1612c5958e6b1c87f4acb70584b2d57b786860da2bdac66f18d94b1629c853b0d9e4b12bd9c66f22a15ec633897b0af5b1504bd657b18cde304abd7c4c90d615eb62648592a32b090415296408df346543a244918df21242bd5d5b326115b9e21296e6af53427c441578b95ce5e2c66d45378a6e1cd2880d101068917a633a85e8a1db1954876550f96ea431462750ed806e) (q (ReplayFast.packedGroup 6 0x65431086290d5617fc3668f230e6e38e473d8339067a0da4a98953322064b5c7118a5d14c263aa711c0af0c4218a43558e7b0d9a17742d2859f1e4607d47038e23038e2464b744e239c56388c5d44dfd9bfa37ee0c1817f1bf53a362d08bcd171e2e7c739c3d71ce538e6a0b94d29c6f38e46e984411c6d397e31486210d5d395692d89c49c4b376c72f84411cc537ae318862108d23a1c6f58e751c4a211ea6f8e06832b211c0ca83391ca939de1bb824b0c8a4402712c4411a25388e6e88e2504c2388a423c0af0c42096cb744195832a211c73d4e1b84620852423c8471cd937f670d8dfc908f145442386db0d9a584c1b941958b4216940ca85151cee08b410a8e6d06de06349d54e77832a145436d990e832b02bc2d085a529d639dc11881949cef18a431086aa832b065410a48478d9a1c2c2cf85a505bd2116366870c8f9b498c39347558c521884354921901c63d3228ac6db0b421694193887f27c5129e9b58bbe88175f6c2d543bf8cc219946af40af9e0e167c2d087cd0eaa15ac0578f0525ba1c1c19c950707d2103c202840b29fe3a3471e8e911d0e39f473a803f0242381c09c84ef0a2a31f4422884703d21f0c8e584a7077d39ce73b8e730882377a746c0af0f9a167c2d092dd08160ce43838f050b3e35f47488e7509de3a32c8cd57d17520ef45c740af8f9a1d5436680af0e12646c74c40af867618a431886db0da6167c2d086cd14e229cc6dd8e99253a145c91a92a31cfa172c1eb8e431ab2461426080af0919535616382ea8eab1f342cf85a10eaa4b743839915081e64643e685a10b3e0ce47838dab1b62323cb088bbe8eab3c1c2cf85a10eaa36aca6a8db08eab1f347838e9906761d541568e512b8e0b0c06a8deb01c6037c6fb8e871c66129425081c727cd646ea838e3d0b52531c73a5919a82e535a3e6c6db0d9a1f32c8bce3d1ca209846f559158b3e1684c89c06700ca180ac88c59f0b4655323aac59f0b421d52c87c197064953260cd94c8b21b071c71159098d223942a68c59f0b4a57220cac6290c660e2ca688195053553ae36d990c9e0f2a2c78396e919e53c1e36d86cd1e0e1f36a7599090e1a0c941948411032e1f32c86c3253217065c194525b858e1bac12281eb252e3ddc1754f079e0e0d0c19c83689e0f0ce42cf8dbd1e0e327492d8bd0b213167c2d086cd04621c34c83c4110c0538c620684da9c57167c2d18e310e0e553471556b7ad6e24629b6d36d1b09641606f9636a41f103490745d1a3ba45ac2e84f9f9f3e3aec1308fa4b2070dec1548ffcb20350f41b9507f9f8641fc2b69076b1fb4034c7e9052b1ff0dcc1af58fd872a3f0aacdc61f2b3563ee0198031006a3cc475f81831f3d63e60198035126e28b4504898331ef07acc7ac10f1e6163ce3678708b1e30a8c156896ab1df0dcc2a69044b1db224c439855ab1d717fc300806eb1d33f0c0c1817f1ebe4fbc7cc506da0ea3c2c23a906cb1cf12d424558e5a0f241c423a8f0eb1c745e43b092750d764adac70c05900aa146a8e8c679008e010421291d0b1bf17ac424508d882a4232963c6ef258d5f9e20d95baabc722a4c5d97e68913158c24450b7abc242dcaf155d1838e5742c6ec5ed0ba947ce12091f2b1b719341bd93ad273963660ba92c4a32f286437289dd232e29dac6bc6e526b163562ee91b91b793d4e1de8f52b1a70e54815555f808e557abbdc1fb2ef5634645b98cfa18e63361bc944e8ed3547c3b495dab19709141be98c98ce21fbabdec6fd2f79631e27286fd29616316376937ab187055cbca4f53821e3d4ac60c09101363b82c5fc32503460ca29b4c1fb10ea4502957c41b30124abc23d434d89ca5ef49b4834d116e184c8a8563589ca58d23bac8190ee962f68c8916b0e9162ee20083e2a2030b1c3739100b17317742ad58b78d7a0daa8a0c6ff22815b7638f96dd0a7d62d645d92a8adbf138437e86caace3513c86490eca61f138c987518386f21bf427281610a4a5ef4b3846c7854a44da362c71906d622b445296df30e11afe2cc864523061c9a226c6c50d721afc3638606888b11343048444b00f547cc03961cb167491c9b553d9848a0de43f7c7ef31661af49ec58b3a2a21ad43f75839afce60e4ac758b1a3fe0852c57c64d048a1fdc457816106d61af41a547758b321c641228774b15b45fc45e885323ea61e216fc23703e9095e16f825706c962ae9558edaa88b024475d51a38ce2473c8d187fd0d6a51129c3c417270d62a62139842a70f148c9c39096b14f084cac75169a14646b48b451418cd64502c52c6b906d510ce21983b2b147192c9a1518980fe00923fcc6c90d820df43fc9188af571b2436086bb2b7f0de4ad9d5b32f5656fc1b558a188521514a14589f8de600d4019830ab13b12e4a7156f78de65bdac4dc157069162662ab874eafeb1094bfa51c58cee4712c4bc6c90a490d6e1ad948ea3474b448d191ceb12b19b42e658838b32620abcfc7192f3d624e32a84c92b6310a42a08464810318bc32a8081255656c2c44d8892371624680085a91f99623e6d881c71689623606a828d2e45622e1bc9308a65f0ef48c792ff265d622691e918eaf13195421280b7096e5e24acc588784d6031c1335311a35a4c42c0fce7109b2607ac42d2472371620e3249126b10319bc3388be6abbb10bcaee587f882a) (ReplayFast.packedGroup 6 0xb0c5348663055a1a6475bd00108823b2a53bce0d006a00dc6c986f10b86416c2ee91d28cbb00d401b90c5115a21d44168a771d6e1bc42e286590cb93ade53b90c5114a428c456882d1c1a29a48e985dd1d6d29de86288a52146383401b92490fbe3aea32ec6270c3e1c8c706805b006a00dc02f82c30cba1bc42e185eb0bba474c8cb8a7706ea493c3a451d38cc645c28d4d0c5247a428275fc64f23a5287e70691dd0e8229fc33187df150d28269fc82130e0e0e2c19248ed91da4944706897d143e24c486288ad114a491c85191dd142a55dc9fc9825142123b649891fd24a225f40f58a09139600c401a88ed01223afa504d1fd1e3a2824928897d0dd61664377871b1c1a1c5400680110dfa139427591a914325e4445d88b9105a225c16286df0b422854a3e8930a35355f478e925123fa25f4706873f006200d401b9701126215a48d451fd9b26284282ec2a12291416e01b8a6d24922a1a82cc00f006e189c12996bf13693de62f687089e4f19442e04f21a7f2250a78ec65b006200dc214854508d93c56048810f1d453bb620b95ba8b5b07ac2d64ec584a6629a75dd1dd14c93ade8ee93f914c93a7e2cc92269d3347f49494e8d838e47f4c044e4d8af21d2a706c88b1c19392e77685209c831b9431f98549c2f18fcc2f4e139e4e3adc7bc4e0da4a2383452ec94f14465adc48c8d9314e2266c02e805b006600d40f590f713ca55f452e81d3038e3c72708c16129cd383648c925114462a4c4cd9365114a46b408780331e923d7c1b68f632756055c29693571481382e1de80911d8938261b3928c9bef071c75d4df39d3e3c840bf8f149bd30f5c89a4de3936a364c4de4de180e602f4049981a9bbf1ba495d4dd9821e597a6ead26126d5374e32c86f12c2d373624c905c9b930ef48504d938dea5fb2413c04500861b7419647c5808a010431b862d053d174eab28475104d145611884050ba6180a1e5c3ff079512060b682e1271d0a3e323946e83ff154cc26854c81cb416c23a905880fb1624a0b404b89de4e82024c049018a03946e68de1017e37246ec92131baa37b46f4804b1bbe172c0ff8041017613f46f1840d00f907fe73a859f0b4200d453285a91ba5039602480c5017e37240d78de6809337640248e8d1be5012605f80491bed01f69058514809711fc71d4049809246246ec86db24265192024c041006201f48b38dd9242637b42d2859f2b92012405d86db0096120405c826f051e384c71d812901ca39d431886d90b4238247058e0d1c22385ca8081d7074607fc424853d1b261f1271dc5a10b464f1a709cdd91bda3a62240c07d0096384c0d684809c275404709448180fa010401891670902070409481b89b2739d4017859f0b42075c2d4875702ca364a6f6c40f2439012e6ec807d008200c48b385a50b3e572407295011bb2484c025804d017638ec72081d71bda02e413787c98f9204926f6c4811d25376606580cd1bda3764725807d2a0239323bec0c528461df4a6c51cb87e2472a872d0e52a09536e3b5922329b305fca9e479381d21e4aa69cb1b07ae2c12a63ce1f02fa380a6ecc0cb018a376271fc03f007a38fa0e6c1cd2a1937ce0668df2a8cb069c1964e759cea531c73a9911253948762cf85a10d4e487227cc4e109f14f8e74c99091d0d4ef602a81d2a5af15f40e950f38b1643ca205c6e30c8a102a8c4c04301f24622049c783012505ae3cf816aa4df18843668e010e6d498e22d95a8a4b753ec88152378292565290dc5a10b4662ea8c4c5a50b4600c48c45213845a0a348c2510180ea031c0494f078c8e5192739c0e91ce53a3603e92aa9ce704d40884803900646426f6c0bf019637b25e4c6630cd22f2272fc041008a0a7a714ce29008a18a43198385242638a636d8e289cab05449374e179c1a385c2e58e109c87053c8914e379c6e3a6271cc6450dc655d43934e379c86172c73e4e2993864e3a711c2392c09380617d94ce9bd73a6473a85a91c79270e0b6817122cd267e70394f31c41254e0d583628eab08f42cf85a10d9a4b7491b8e5e832b4dacbbc944e815f16942cf8195015e1b3479181f50c4218a431886db1c461d5490d851525c21c2c386814729b2536c353895331d6512c06d80d5056e1234b0980af032a4b84a6d86cd29b216942cf8f2303ea16844cf8dbb1ab239cc694499f8d9a1c2c2ee85a11d1a267c64c8c631ce631c24cfd0db03d638dc60249538c621b6c2cf86210062627c538894f13364ef40f58e3713c91d5671185a50b3e065405786cd1e4607d431087350c5218c43698339067a254c6f586a9253a48640718585242254c4a9982b9224638043aa9733133624640f5990c8eab0cf405786210c521aa490c859f0d9a3c8c071921112a60ce419782a1133e1d544e1925b1335267e72a899e9c0302bc0ca86210c521aa43668735253a161452e8a610ea937ae7118339299e02bc2ff94db0d4e1b34791833d1bba1c1c6f54ddd81b654c48814953867a0ce405786cd032a3c8c2cf894f12a62f1c3aa86a70bfe1c1c715923729b6535c06d8bbf323204845578ddd1c02060c7144e23815e065431086290d561abc2d2859f0d9a3c8c0fa87351c464bdc2689421013a1c3419e99171c57253c4a998ea9c4702bc0ca86210c521abc36687371c46016c0708e7b06725ba41b44e23815e))))) (q (q (q (ReplayFast.packedGroup 6 0x249c46488b30a865eec49898f91ce224b2459c8c900ba016c01980311272074c0e38f2b26a11f36928805112aa17044b7805d00b6017c030891f119e257c0288d931792258a2d4c5dd0b521c3c28484f68b8301443e686631e623f7c2e0895f24a22554028891f218a22b441687d5248e230402d868900be0af431f8723006600c40138035055a5254abf88b30bba091c121916d12c607ac8508f2f1d7a3cb41dc953f02161dda2e0c5c105b21f347988fdf12ae627c197830d11620dec154925c92af3cc47ef87cd0cc6255c15291590bba260cae58a5722da3d1cc328a2ca2db00d401b969494af255c3e6863f0cc60a947988fdf0b820c34456882d0d321254018803722d9260e3e6863f0cc6255c1528f311fbe170418688ad105a1a6424a8031006e295c4c1916d885211a431396b294af61944be49578f9a248c4ab94a3116d255ebc887cc8b833cc47ef87cd0c7e17044ab8a57124d255e028891f0b831f3431f866300a217044ab824524e21fba459c051006a00dc34a92970bba5a544b145c19e623f7c3e6863f0cc600d401b88b3054a49444ba836b2b9622b44da882d0cb257cc2e04fdf8dc21b94371825f14213d1e4be95cb14213cc6798837b0f9a49447a389791fbe22dcc314fdfa9461f327a3d2511e8e22dc3b0918f314625f27a3d8630f993cc6928805112b23d1c02889550f9a257c31f805d00b6003c01b805f00c23cc427096b3119e189c98196bf077a258a7a3c0511fbe25644ab925112aa49c4028895f231e229484f8f469fbf1f3431f8fd71fbe0dec3e689a5231e416645290a330c53f7e3e6863f13463f5e1be8fd69e631f3433180511dda258253bc64b0b3207ac79890a1218a22b43ea8a7710653cc640588ab218929de21f826a8f9b494453b916d20b219c47ef87cd0c963cc28b6c6e712f9416653b805112bd3f7e53b805106f6257a7edc67531b91f363e68a7712613f5e12598c88f9b29dc7eb86f31396097c50886e300a2257c151837b11661f344d2832f05a6627a7ebc64d14ee01444af897d0ce21b9c1bd8f318dfa4c2253bcf3114ed3d1ea27891e9e6301440188037249249449b288a5214660bc4b189552552256cb8089591c1b23b448f4a7780a225ac50fd83326c9259e1be88829227195449548ed877a46a232ec6f10b8516ae5348dd313b913b64a58d9312790146928805084bf00d401b86590b89014612f89231c1a016c02f80510586251c489892706f20b1cc3188b7218e0d1411f84ed2cee250a276c05f00c2097c02889471c1a244c493837930c622ec9238923058e197431e88ed0dd2169c01985c70df6177c30197b70d9616ac2768f469227017c02d80510586097c491865d0b4e018453b8603143e250a028c25f12ce252c377892300a223b401989130ca622dc39b91792f6e249c9d588c902ae043c9ab8f630a5a24da790d20d23550b9e173889692cf197412f8727114a428c4898e0d00b6017c161894723ba618c4a1837914ee249a489cf211c19014612f88ed0cba1ba470689130c8a01444b3918f114a428c790c7df23ba250a028c65d04be244c7988051128e177c7904f61932a043c4874f318c8a23b43748e0d31120dac456882d12ce00c401b892b128e11bc24a97d092cf23b4018803712565c044b3892d0852615449b40518c8a1c8c47686e91c1a017402d8051006200dc2ee988906d622b4416892b08de1254be889470caa50d275dc6630d29244e12f89231d76097c48988ed0cba1ba402d805f058623b47068a77244e249a75dc25f1286097c4898e0d0cd2097c32e88ed006200dc8ee88bb248e20b44a3863d0bbe46e4349849508de24aa50fce0d00be016c8ee88bb10ea0dfc9d586fb04be19744768033128e0b0c46485df22da043c0fd8f6103520a52489c94b120f194cc0b425f8cba097c0f58a1f1d763cc448987df1c1a431445290a323ba241a798c8ed00ba00cc01a803700c2194cc0b8fd71e623f7c2778fdb0af2146a75dc8ed179300cc01a98f6943f097c32e81eb143e23b40f58033006a63d44874a7784a60dfca194a1f80b600d402f8689055a0b0c7e6425f8cba017402d8031006a017c0308a1f1332097c1618995055a29dc4bc957d130e23640e981c71f3d29de4768037145f0ef4800425f943e266432e864911da1ba402e805b00be018451788bb116e491c40b917914ee25e41de935504be57ac46c4a7791da00c401b8f1d2e02260c738897a943f197447686e925a222948518a1f132a28be70687df23ba264250fc8ed0dd24b44456882d1c1a198ca3e94952d4e264232ec8ed1c1a00d401b865d1316364c92486f10b8626644ca85dd12461b9433194948cbb197449e88ed0dda383401a80371b26492437885c30b8a17ac31d894312962f2437d93148cbb383401a80370cba29dc44290a3145e364c37885c30bd629fc37d8a1e945f383453b8887218e633482c91790cba23b45368a2f232e2752517c65b145d29de32e8e0d14ee29b475d871b23fa27549309059145e45fc45e91dd14ca444495489f2945f0174030805f00b63c7451788ed09c61c6c0188035006e39c428f89f308261a1cb8086390586645a930ce0d11da493e376922786f2487616396dea3fb197453b88ed232f24040198031021e02447534ebb8c76194c32d89d51c1a016c018803700be) (ReplayFast.packedGroup 6 0x2c02880b900be09ec6f892b7115a2294b56979f058226e4779838304e23bfa13dc6bf00ba0034543864b04b61b9c389805b00c2170421c84d70f9a09dc13d87db2d5622941b547db80ba014402d805f058239223e6c05d001a2a1c325805b00c2170421c84d7004e096cac189b90712413235fc05b00c201742e0843909ae126435f47478c8209dc13d91372d56221235fc05d00a2016c02f82c10552401a352c63708d1187615295d88b835714013c02700ba2a2c0068a9300a225c412d93fd115a20b4aad85dd00b6017c1608035006e170432e8a708b83009c0288971001a2a4c9fe88ad105a556c154843f806a00dcc48425b804e266cae2805d132a01444aa800d133218fc4bd825b130e1284b7788870ec25a7c4be425b80b6014402e899512aa0aa402f82c1004e266c2af900e80bb1704006805d13321c4c0288955006e49242f6898b04b6264437186550d4619b44bc892304820a8cb3286bf087e40022e0c05d0b8201444aa925512460a8c80845c180ba01444aa8035006e17742e0898b24aa248c15198908b8300d401b8f2680bb00340138051006e492402e8a9312de29b4926894b0ed20e0c4de405d801a009c2e08a2300ba279432a825a80bb009c02f805d00b6018401b9249242223b44a745c1806e49248dd85c10c3a284499a8565145918762e0805124aa1874706895e8c3b003412d86550c76493433b86e700b6018430e893130b64cd42ee89370d625134bf8461d8ed223b41c189a48b83003412d8655249a00dc9248051122627544ac87690706268a18ed44f03d6427c3a3400d80a2016c02f800d0b820b02006c051063a1704c78800d1ff1170600694b4863b003418e94b5128d0c760068051123e0af61548ff8801b4944006425fa85e152a08bc18302fa3aa2006c369022e1bbc0068d9300ba017c0308389249a47fc301851b0e11045e928802714b9003638d802700a2002c00886ef2afa17042cc800d0ca6605c2a182bd063a02bc4b889e5022e290432387170f9a496450084370ce6187424a90bf047e0904352825e8c3b1acc30e47cd8b8255f4013831d13ca191c0068653302e150c5208919057a017402d85dd301e0244715461d804e014402d800b002200dc03080b914020f8427680e581ca3c0a276c57921a21c2442785dd31090c760068653302e01448dd86770af6495435742bd801a009ca3a8a22801b1704abe86ef1b26009c02d801100be018415e8a2313962864bff923f001a27b426b8a1507c2180c24c85df07ae419a15ec5c12afa009c028805b00be0c744b889e5151624644a782bd054a13b218ec5c12afa1bbc6c9805100be0184bff923f001a180c38485090c3a0c744ac92e312c118764e392e313dd0c7602f8d9300c21bbcbff800d0c06016cabe923f09ae170401b86730c3a274451b8a33077a3732006d23f001a0044030867d23fe13ac1ef9105063a176a30ec4e30b8255f43778d9300be018430187090a124b8c4ee956d13b117066c9802700ba016c02f8061306e48422d4c6f328b113b601880371c1510f638b861c84bf009c3558677129d045e01389e5077a288a019c679097e1554a4140278f9a00cc2d482a900a2016c02f80270582170401a803724a2045c27689230c7a6244c0341178f9a00cc12583430b520aa412f8d930ce2190ca8e94630f9e221420995f92dde10f424a87db022e27523edc031006e196c2344033a4a200cc3e685a905520dec028805b00be009c160825f0b8200dc27689270fb655f44988a2f12551f6e459960a806716a43e682a900a2016c02f802705823fe43e685a90552014402d805f004e0b0412f8d930b8200cc01888c10fb6378c43d890091831f342d482a900a2016c02f8027058200cc018897511ae21ee79e8ecb320606041a98f868fb716a43e682a900a2016c02f8027058200d401b989121b516a6028805b00be009c160825f1b261f3401a803714d216a44dc8e09132a251c86d8791b1e262422d4c25f1b26009c53486ef0f9a19c492889950dd6547c16387f50fe647d41319247101e1f9445f86c1121e28647b0937b05de0cbc2d491b913ba3c748f88a368b8718f41bd867123aa45548c8425f84be009c028805b006a017c2e182c11f99170e2e08027150e0aa43e6425f8b82009c54387cd05521704928899904be252a1ddc1811f0d097e2e08027150e1f34338871500a2016c018803700be090432181eb057a29b48008ecb1c9e1bc41dd825f110e278421f887a877700d401b96170b8618ecaf94263858e4f6a08bc7cd048219c44bc89a3252e0df43a187ce804f1f343ed837b1182090433882a311925d2c45d912904fe0a0c8f988bf0ece014492a80330062009c01a80371f9a3cf48008ecb1c9e227c1ce821f04c602f40398137030642b421f80950ef61e443df876f022e0eeca8848c98fb6170492f86fb0fb601443298e5724a226423edc8c10f9a0a8c1bd86710b82232437d87db0ca6364c0289255006a395c7e681eb14c91f6e3448a7f20b60a2caed81fb0f9e1f6c4fd48c98f9a2304028925505460dec34485c1113e5d2c45d88bf0faa1d9caed839d20b6364c4648900918323042e094b5129523062e088c11295232601981c1072e63ec1748f3c9183494449186531b261f34028925506f6605c72b8943232222dc8bc90c71106)) (q (ReplayFast.packedGroup 6 0xbc37185b29d1f571454047b38dca284a063c0c704361ecc880481f8dfe0f5c335841b09ca207c23b400b8016483a714c00b1c51270e00589c28eab002c3aa4e73801663aa724c00b2abd38ae00590b686b7002c1ad476d80161db2663c00b198d3846005980c9c1b002cc024e0b80164d32704c00b1d1d37c6005918c85bb002c16e4de380165dd26eac00b2361374e00596609b9b002cb6d4d9380165ba2654c00b219d0b9600582e497e3002c8e34bc9801648b2549c00b242d2a2e005958685af002c16b4177801605da543c00b241529fe005952c94ef002ca524a718016523a044c00b011129b600592828a6b002c29a4a698016510a532c00b22ed2976005929e94af002c7a74a4f80163d32523c00b246921f6005887c916b002c45a4a418016464a51bc00b22e928ce00591668eb7002c3ad4a2f80164432516c00b220d0096005802480df002c0374a258ce2272a511ced504c23f4250cd14122d643b250ad2b30a4128460e792729403451c18649f78cde1bf43a090d3307519f6342867d042927ce44598b093df002c20691f693db04c409249e586f657424f0c55d217927763258ca882831bcc0a049718cce25c24ecc717261d27563758e1093a31c4c53b434d8dfa0d32323c6472d71272e37e95b4938f1c5cc3849bd8dca61523e0c03d0f81258631e8960816b00fc05a46d58daa1e422e0c4990b8126e639093308ff319c43fc49b5884a62724d2c6e92c19121634384849347191ca2949598dda25624cdc6472c4d04460968110886305f4739408b8862022a1bfc37f1d89266610c9562932b158c8404991817e54324c5c5a33151261e2a391cc9307198c97d497d817a606a4bdc6f326550c1e379830692f3052c0a6871092eb1c64b21414185a205024b8c6432b991f060eb87c092df1954bfd496b8e2e4d224b1c6552dcd258633091d492bf1bcc85d44a38cca128a4adc7132d5903ce37980f292b30b1c9bd49578dd6539a4aac6e72b811fa638b87e8929f19449d4494b8c8651ca345c7170d15251e7da8ffa92871c7caef493d805e4baa49cc0452a1124de320968e9263002c208823b243d04460738110925b0eacaa6492b88821e4a493cfb307264052491c761218e0b1c9a1860b0689247e37e95be92334dc49cd83672a6a4d9a489c3672171185e30d86170e2e138c9879780921f1bb49d34901a48216f497e92070802100c23795710b1d235e86894692371233ea4f969e86171bcc18548c989ca52c2460c5ef24f922ce0058bf0816b0fc405a487f8052536a0e6c0bf03991dae1f9802f019a04ec3b5487386760c922e6c5cd10e611da43dc00b0e124a2411e932290d30cac9af83268fb7002c04486a721151f3605b868724ad1e4e06294d88f230534a0146bf86721bcc16c911906151976332882d1042126480d45c1882a199423b45ab8c860904152826689f735f40f586eb0c920b1c12284fb26d621a4431886d213e1f641a5826b03022c8227dc2451afa07ac32485dd09f61da461085ab0fce1f5413395d705423614329867b0d5516ae1638d7d0dd6521417544fb9afa19246c38a25268613ce12282c703d61bac32488ad1156229492387d50fca427c8508267310e09aca6a82ef06960fdc1118181026e1e4a26bc1610695065637582451baa499c1c88194887f002c36b920323650f867a481831da90eb600e802102f509ee13d8fb707223ea213dc397203102d601693988117095405a808a84e3129424c8cb484b74034b108ee281cb13ec35d84f280c31fdc8fa917f11621494304872a80bf002c037920b04761c2a02ec00b01c60224905870a80b75acc27540518ca217d4acf4037875a552a01ac32710fe0ca2018c00b008648ea013d6e50faa22b49be40118faa0036456872a80174944006801100c201742e08027001603942ee8031150e27848b68a6d0bbe29fc1ef96f0806303942ee800b006a00dc01880510cba2752028c00b006201744ee805112b20aa4072805b00be0b0421f403181ca1774028805b00be01741608035006e45b40188947123e24f41549890806303942ee916d00a2016c02f805d058200d401b80310f22258a018c0e50bba45b412d82710cce1b9c01385c1006200dc9fe957f114a572c24a909f13e650bca8f84a1136a3ce4523427181ca17748b6805100b6017c02e82c104b6003401a8a6931e20dcc7e440e580ba002c12d80e504e2251c86d85aa84e30394005825b001a09c44f0894b21b6374c5364271a3f24ff2072c05100ba170412d800d12de25ac4ad86e70cca525448f400f9e22415c13e8fee80170174028805b006200dc02f800f00160b0475b400b8b82002c02e89f700a20aa44ad400f8b82002c02e89f700a2256c154805b00ba014402f82c10b82017402d80610872135c803400b8016014402e896b0cca096c006896f0dce1264abf891e8017009c12d805d001a1afc54386e704e2125c527827b06ea003c0058557256228da005c05b00c201742e0843909ae009c0058051017200c40088037283e0f8407284411d35003e1ba80270b820144007801100be018423a827d0abe507c10a83e11fcd09ee35f805d04e2125c527800d150e192c013825b006200dcac189b90abe0e2476c8441209509c602e800d0d7e2a1c325825b0dce1c4c339805b00c2170421c84d7004e) (q (ReplayFast.packedGroup 6 0x1c8c24485b1140e111450b876313d600344e487a98a82624c244802d00560f5c87d8fd91eaa40c41818372801b192c0068ebc8ec700b401789051c72283a222c029005e00ac31f872b115a2294457881721461eb40c481570ab216f44e4844b1d7a111420989eb092a48fc4548a2112ba1bfcba545b1a6ca22ac40786e5005e00ac27c42f18dca3a3c97f93968317192c006880481cb122417880e5031655f4014802d0b62195c494893b13464d5449a88632ffe428c8ee894c8b6355f4377802f1cea00a401698170e6e150c49488c7126a268c223893b124a0d9c49086ed0b6219044a290d524924b9c98d4447805200ac0b08f030f5206220c5c92f01cb111c072818b142e00a401682ad04ca1f4c40587ab141d062e072957d25d2150c0c540e5888e0394abe8029005a00bc3b189db055a099443587d3139e202c2a18a1325d2274a435d57d005200b401782650fa6202c4078a1313a6195c74788df0dda3c0c4bb822913411d8e014802d005e193c3b189a3271a205440d880f0fb23a3c376886b04ca09ac1568245136e0d9c4c9486b805200b487a8a67055a09923b1c6ef005a21ac87a87390a8628ac3b188f290d700a4016886b118a4d543b1886d0fb20994156890c918b2314974957d0052299c4d982ad06ce23fcc088ee2918b00b4017802b0a8623cc4d490cb06ce203c3f289810dda5d4c177486b86861ece9b88368888f0394abe89070a86062c48385432afa00b40178447139e138c94c89d30dd219242d992b92d2d111e4838543005a111c4798763253228aa223c64f005200bc9c68811235a43420c5c029005a00bc01589c911d6281c327938d1022206c85187af0fb2062c13296e5072a25748c8969314410396abe8029005e03944e4864f088e285c4838543140e105c272938d28d62042223d57d1392193c014802d005e0ab44cb8a0f25d2150c503826523024e32072c509005a00bc01584470dd219242d9886b106e0392223d57d088e1424016802f0056274c07288ff0b5f203c86544478a1255f4014802d005e00ac97485430b0a039441a88170faa09941509157055a00a401789db146a193c9c642f1891223141788509143a1bfc2d78a851292111c3d98a6b120a19443b689f915220f5c89a8843117a17d4354974b0cf625b23d9ca1d005a00bc37486490b664ae43d944478dfe28742848029005e125426484bf13be27e420a864f07ae111c51888148b5f14244a48a1d09121bfc2d789f907ae25943e98a31a3f644d24b2c2ad005200b413245af855a00a40168a3112c90bc624485af05e22872518c8bb0faa09924cbc7ab10aa51f23d5c63d0f5516c6014802f271a4be474742f1a47e2a44334802f12ca22ec45c9247105a1f942d88a85142629ac17885dd22e22522178c6f1005a00acb61870f132e0cbc1784a138dd251022d8c02d005e241433c8a6b0dd24d542d889df13af177444e4965a47e477454845af93f212242d7896513ea275a178c6ed05e1275eb6189970dfe2314014802d14d6177c5428711143a0cbc19e833b1792275c50989df134628ecc2292a91521284e44e91c50cf62a44ba5896c93af29ac375802d005622e43f282f0907700a401784150c82126422345af93f21224016802f13ae2a145098a6b0c7a20ec2d74a1392ca27d6378870893af275c94c8a6a93af275c41dc8631076156a4ebc02d005e16c43748a1c931f073c0e8806e92cb17744fc8489306e2a444a0c55b22d64aa2482c5f52a312016014802f27191ece017802b0a12138427b47ab805a00bc2ef85ae891300b43d98a7d12ca28c448284891492150cabe89d725d2298c4a0876314251226509848913ea3c44540802f0056142c072956b105d12264b28a310f56275c2148f11150200bc01586fd1426142c072882f214620148df8c9514ea0f4c33c84b709111eae78e87ab131d3c763d98a7d005200b40179247102e111424a84a5092e29d44fa86530cf21aa450985f526aa298a4c7c905005200ac4c74f11920a259451887b314fa00a4017802b2ffe2924a5389d72e2e27d424b844510361ebc4c7c1c7031525964828029005625943058609131e21240b081890f4a46b484f85251db31b241a5498f92ca250432789d70f6629f43248a630dea4bdc5248ed9131e00a40158a1309c61bb4b4b81c727651ea63d484e3101e5a5a76cc9650c761ecc1148a7c92cb1ecc53e8029005a00ac4b28a131e06212476c86ed0f521f4c4c7818906ce0b4c0ab94b506c629d411f894b12813b664b287b314fa284c35e86b90d6a00bc015880f01ca27644c78ed913ae55f42858a489e071af435d8029005605840c494e10f493b665098029005e00ac20b844b2cba206c0ab81610fb221243d98a7d005a0d9c169894106c608fc1fc4965805200ac4b281890f52203c5098e8f89c65a5a4b2ced913ea3a3c0ab8161109200a401693ab233e259411f867106f6250413586fd2ea2454277fc37b318d3bce1778f7704d53b66c0487b314fa00a4016802f0056213c4299247102e1ebc2d9938d0316298c4eb81c70dea4bdc52447b3928219344828029005a1ecc1b588ad0faa09ac1208965048a212445787ad005645bc0c44ec58c960dac45688171d793aa63228727247a3aa275ec029005e58f2006c81700193ade37284e32d2e203cb514ea9805a) (ReplayFast.packedGroup 6 0xab45a94fe7888622ea4dcce291371110e320882d102e110cbf086929fbf1bb49c54fd98de616849f94fc98b221634459c14f01c222ca21fc6db087d3ed69ab912d272d3e7612287ee85ef1bcc17b4f898c9a632a005c04100153dfe0ee81f28f1318c4314848c87b311d49f4878907b1247e0a8851a8f931c4cbb745c5858e1b9c48f41dfa62222943e4413f827e0e6c097813d0a05007e2cf85c52d7e007c0ef93d29eef0ed4b5f4f619cbe164a7aac5dd1bbd3d3e28590932f213d36343981c9e8f02747534f418aca2f6a79cc6e90dda2b52798c6210e690ba67c48f1905d23dfa797c1b5037202dc2b44e0dabde3832796c0d500dd3cae33197b4837f4d8c0df81b901a601ba793c8570ae53c760488643048a105cb1881610d1b213c42988170faa47d422496410d1a25d2788c045046201ba781cf6302fa3f1276cc2c709c60584a7089209d8b0f2cbab83d09d7b03d4b2f4eb78cc619c45ad431d858e0c72754c7391d1b4ab42a54e5f898212ec0374e398c4a187c020804709252f1e37486ed19252f1626c97b28ff71fec83c4bc3986612646054bc1894a125c5874bb796662be424c8b08975b5e2c6614ba59da63d140c18fb084e309c49bc8cde84e309c465384a119412e5e7c38f950d223e7227dcc7d175213ec6664b898c4e187c72f4b7782c25e525b3c5852ff92d663c58920954f54c4a99817a93ab043c4ea4a81882e29d633495ba946b431c8bc81612b7a148430d8ed8927f182435d851e9137226c5bb8381127d25fe25293b8913724fc1ba897f178e2e9444d8bb714de2a9a44dca352afa25fc5e38343127e2a9c4288bad0a86156444d92c506d20644afa93711dc61464c744a35974a2f1449f897f178e0e2cc248b58927f24fc5bb8aa712fe2f1c51a8bc50e361bbc1bc8ba515022d9c1b4810f1cb603d47a04a35927e2ddc4bf8bc706f224fc3918a7a927f0b644bf8bc7146a0dec5ac893f27565cf445b815714ea2eb249fc97f178e24fc954837b172e2d644a491dd178128d651a96b5175a4eac0ab897f178e2a1637e932894eb45e443b4a35950a2f1451a8bad174a2a9c4bf8bc714ea2edc537c1c7265928d64bf8bc7174a28d45378bc2950b2a9c3918a8116ce0dcc5d2979d2c352a06a1e80f114fb4fec88c8a1485ab0b540fa4a6f8d1225fc5378bc694eb150c8294a6f96b20aecc81497f871e25fa535c6f306721c2a4bfd569175a25fc5534a678dca4cca531c24b06fa0d2251dd62f06d128d651d8bb7296a28d45bb8aa706ce2d9c271890f0dfa2926988882e947728d45bb89070ca61bbcabe854317122eb45d286fd21a245fc45e974b16b2364c240972b2c06435251aca35175a51745e38851154d28d651a970b178d28d64838aa70a862edc0e38ba514630de499648a78aea229c3954a2b85423c8250ec5631c1125fe4bf8375143925fe4bf924d172e2f0c5109411176d28862508e8c943b28745108b7706d20584a03838f287a06947c94a21871e40aa50ed50329560e245db8b97249a3a342508bc2942f1bbc956485182c20de44284a1585a20ce41854195858e0652509c5df26d5216e407885a941f198c12282ad06f2547448693e1110a592a4fcc6ed243927ae11b823d0615277e327914e93b7192ca28929293a7578c1c5863714820834ac749cf8cd21d8a4e4d0a32f2126de1638e9e8e9317740fd87489293084c4a449b388fa15a24d4c37922a2432496a49a38cd2198c9a349a185f207ca4cbc0c92a9d264e20b90b28c1b184430697828eff54fc220877e930303ac0b44977855a0a8c600496d8b3e1bc436f4965865e07ecc5f495db18a043cb4846c18d6a1b0450a47c98e561ca430286b52385086e46b937325c50016427885323ea25d2001c21b000a1e14051800100061f224a6c14d2a81252633f85db07ba02dc1c5829f04aa094416e802502525a1a23fc37d2739035e200847f01ad017637785ed24fe1accb52922f0e1210340a9805c928b0584437493b9fb617b41e987090a12140249ac679096e602c934823b10d60ae2494c8bd27012496a5a854c924320bc3f186ed021e2564a2484f4921b091433182ad2ebe57e2362c3770d89237e0b088de84ff0ddc13f41ef83de461a47fd2690a9523ce115969c91bf43fcb4245d78be6175a261c4c329c517be10585ef234d231611d822d234d230e20784dc8ebf00f43af899887f3192c00883f884ff113412587130c7e199c154872b115a22944589129105a20cc84f87672af609fcb77961d2d0a0e741cc80c308e6087499d486b884a512c06a90fb0919201632885f50d591eae32787d5102e024486144458e2e5d32178c09b013a00649b7418b8c7e4eb4bc840e58bea1aa2006c0e5001a1224222818b05e23aa453342f1831651d417887a98df619a48e142f1805a00bc71c8a6e8317062c17887ab0bea1ea475b88c28f573adc50b47a98eda227432f8eb714421bfc8e142f193920bc449444458c7e00a40168445055a00441324445925e1b942228e8e8ec70de48a888b7218e1d8439486bd214d16c624c89dc8aab14249b8400d81ca122400688eb11e61b942d888e5247e155421789170df619a49b288ad1156229443a880f21465a5cba591512f5623341ba88db04a660e22d8c6e50e4600bc0158ec511be1ea448684f9088b18fc980400d81ca)))) (q (q (ReplayFast.packedGroup 6 0x1b9c63a522d838e2c52913c1bd06a606da90fc7150df64b948ee520f8ca6483a90ec44f0d5d15262a49084a42f0ddcbee517b867e01ba86ed17b21ba1ca2908c37906f62fca907d8030d5e1334739512ba25630d2476caaf15ba2c0c4768b3e863b192418e44f3915a13ccc59520d998e33a2905d4c52c3d47c6905846a8f0755943c1897c9ecb01047b24ef19de247c42508d04a417109cb3642918a9a11aa143c287052218e2903c63f2b0250fa7a8c6d106493bc625291f084eb09d413982771de10f661f683d88c6b3d4476d81811f250eee1dd8f3c8c47188c31a8468a02f405c79e4f3f9e7e49ea901c17506dd44ae6db8ce1191a44ac6d742dd85ba0c9a500c663140103261f680c8a1c71c5c87146a384761a8a261c67909850176329805c941f190450749018a8224028fec63f2fc5468e1bd91a2a2db03648b651f98cf25fd24d0c235134137f61158dfc8f6315943d851f78cce4d025f8c439318121fe1c58bf08b9b19ac2e645d3818a21fa064c0c90ba547c66a984991a4d475642485df19cd3f967f2900ea39b05fc6f251cbaa4e440a8e3d4c323a546ce0a6925a9e631b3479851b18de217f43855187846e0782832c27b230e3ff21abc72106ad2f0e1548bc28d2341943489000930301dc4c051a9a0f2503480742a5977e0a9461b51a787160c82672c5a30b4218c43148ce4863f06ec18f81b6a32f3d0c7d7817d1f193f067cb8f5d02fa3f028c9cee11f2e05fc7e04fbbab2e58ea76fcedf1f753d6637e82629dbf3d640c18edea31b50ec34c4aa99552226a7cccfc31dc605fc7cc516da9ca50aa8b5cfa11f49455636883289e37030c0678ef49dd71034c2e43e187c23eca758d27b1dd63ac478d50bb8c7e1904580505fa18238c2782c58509a503ee07d94069d67222c10a45b99efe16e431c40fb8abe03ea434c1530a350e863668f050e1503ee34480fb21823aca07dc3a101f606ac38381a523fe222ca0d8868a02f060c76543a181f60e847e3c07f2182440a1d0cfc701f606ac3a6888b0aca1a24a1784090a36054c9c8922f07413f1e07d81ab0e9a187c2b2868928364304161854b302e0e82799c3ab09d51a46348905e81f7157c34490c101f63aceae28e30972f05f47c84a33822e3aca382c4252b310fa68b5901081f7405c8b6800728361a2444590c10582451c51985650e3a1e448c6870702a61c1428d8e49078e0fa497a8e13071e03ea1d0c54d22a903ee7998b97036a03ec18d93ed09d60e847e382a9072a2afcc348ac09f8f400c8088fe11dea42ec8034e139e662e5c7e3817d1c254636445901722da001c5198565071e1d340da81470a361024970854d2c3d45b680b838f283647fc3a6942f081245b428d51879f4a0e4c7f94a5d8d9a1b6c36c8a5ca30b3dc414e8f90a2ef0604768517583023b528b3d1ff22cd3ac60c18eb0a2db051c0a99166a2d73f842e59002a02f157c80b47398dde1ce280bc5651116571434490c1229e506c8b5871d0582451c3c89016a2d716040034dcf9b9e3eba8b3c88b10d1455683b900d0d22421a8a7c40d09b9451e34485a10b3e641c9f150178a961a242698f5f220a41da7b2c0d500bd384e79e86911ec937ee6fd8e129f2b3ef47ad817d1f293d7e7af8fc302fa3e627e3cb971e6605f47ad4fa19e7a05f47c34f339f8e3e92146c28d06553c4e7d08f131e652aa62ef8aa89e2f0dbcb1d4f1383063b02352c6270d493ab601184ea9d3b0b4c12c4dcf9da205fc7c641179b9e045c0bf8e9c860b1884318846485ab445c16a830482071b6c36c81029d470e5480b4dfd83b619f26fdcead1e2e05fc7514dd18c7e516a6e7c1171e25372e6fe8dd11bf6372c0be8dce9e5b08ec796510da9ea1e2207fc0ff06a65e3a883d56f013144163448bb717821284579479588060f923c6c7950f1944062cc859b1b750efe33183bea1cf2904246485d90ba1a6285fd3d504664c1436f431383e64fc485f429b86261b7c319829aa1a71a24bb184a12f81433ea05960485370a6c8c24a338ace0342081c1031465432e24790c3891610b41f150bf8b4a1b7a85ec045045a01ba85dc5cb07b13cb60208f2ca0f73e1c765892b20010fc685d907b07e241a285dc3fb07da41ca85bd2a309193f9e7f387848d3b08cc11c830a8d371a74302869aa1670ab41548b5496a30ab41548b50a15b1a04b52501da03a0e5c7de4bc38d1252445e18bfe87ff011c1ff806ea14f098444d4093812654ea850c03f239542063c7876aa0c31bc487347958f2a541282dc6210c6211a2825c0c90eba1dbc3c0877b2a76125c04a4fe7844e5af278fc4991fcd3aae01194b69be73aac6f94eeb82fe05f4753477f825e04b478f4007a18249e2001c2770005000691884ef0002001c3bf46a38d460b0a754d64d0dbd097ec1b825e888341dc771844120c1097e377825f0e6a187c7ab425f9dd63aa412f4f578e96067c3a64ea98dde412c7ab838f2ad2416c75450679dea11d4801505ba6e24dd41b4504b8812247a7abc19328253bae377870d071e1d3c8ff874d0d0a49e40cc806510d1288e77584751ead088e10f82231f9910ce5118ff887770eec765425fae2a505c070973f04be51fa16bcfdb1091095631c825505ad00960bd84330049406e3ef8e56a033139496d98089ff7091432698b70689331e3788cc69fdf) (q (ReplayFast.packedGroup 6 0xb6c003854d2a6a565c79241ffaa6a3dea012c2db20b66384860941b03fe2cdc58b80250a62194ca20852f15ce0de429c8533966e1bf42848b092ffa43b435988b9166247ec6f44531804a07fc58b905b0a1210d4b658553301617d48d74435966e1bf458492a9117247ec89a83d327ed00960ff8b17166e416c38f82db000e055c0ba816f02e6292c57391ed004a2cd20ffd41b2182638482d82db000e14c429981ff086a14e633c984f085e017427395e3057114be532938f057110d682d800705b66384860941b0a6214cc0ff865328825ff437793d90e3e10d429782b9050e46a221ac71f0a7e10d43168de3101114ce29c91db0daa1a420ffc55303fe195421486d90daa14cc35086790cf61a7c8de8a87081211a40688fbb83760c640db4533a21229c41b793271be514c682d871f05b6001c0ba816f02e6292c7dd8025920e14c429980250ca6506c86092e10a36051c15c8287051206f27ddd53505b6001c9d992031f754ece38f8a4b0a62504c0a9905b0aa61954299941b21820b6c00393b3124e40ac14382b8a827416c2a9865528364304c7082db0a3639cc4f795a10d5146a614481baa0b70b6c781d0c128360b0a5e2c92720550b6e003941305b51a468ed905a85b70b6ca0d80070a121a445e28b3716662c8c33186fd0e8222e48fd91c9024606dc7f281530e0e002c8d44bc58d220b6c003942f178a1c1c0038fe4978b50cc32d941b2182001c78180f1129a4ec4ab091b303724e6cb7f837517893c0e7818f9aa85f43042a5942f2366464aa19d41b2182001c2a685491ebe25340a6811b2ac20064ab7542f8a963f02348c2db21826384003942f0dde4f64a198b17166651048a78af91fca054c383851b08121a44964975ca8831514af454338e3e1e44a1782db000e4304bfc809d1d453cfe3838f3ea0b737ec82d853aa7b31b649ec542fb1c250bc59b8b1716662cd433186fd0c7e1b94c458ae71c120dd4984542f85b66384003942f03fe1b6436a9433287738241ad96b2a867154c003836f213637cc383845b1c2636d46bb8db31fda1bf4c6b9747205550be7af8e950daa14e216dc00705b6504e920851b02a63f928f6c37923d94ece0ba871f27650b6e0ab82db166e2ccc33186fd28262b9ca15c1752f2a2c8aa09c37922a622dc863886f15490b6ea9a800721824a9c7bd40258dde1c6ca0d90c131c2054c28d8e493032102416d8024a8235b945dd540da73a43268648a62a8170dbc82254038e0e3f929fbcfdb27e70f5c5985017a02e3e92525ca4b14d94fc64da806e851b02140de40b9804656aa042c08501aa068414680b8a7db35d46d8984918612f1635891a9166636d466f8d4f1b1a1bf45e29182a7b31b6c53696dca7ab13648c153d3a18622a29dccf2300dd082e105952aa7674c8c1b6462d8c4a18b435453ad9b6a36cc6a78d77275360f495451bd8d9e1c2a7fac3d720313b3e7678ff486430c848de53a78c7e4eb29d2cd9102c2338a8e5c09d08c6472a853cb37166660d455e505b8e3e189431684292c55408e05e829c9f9f39d41da905a8a6b14d429e4eab846a07ca00fceab003d1fee3fd8fc49d9f408c7e790a71d9d4e6624985ed25454d7e4138a4ea16f101cac84e1b8cf217b485b448f891e4d7cace448f8cf2123cace85ed218516e62f68e1a87a30f442dc8050a71b455438648c381c61a9c46146ad8c4e18bc3564f839f06006cad5538b8a1631ea88ad8d31ff1024e0398092a227444c88a537b8bd632a29bcc8b721d94dbe59a8b371646619458b535f880a122a972c4e525c94d56bd28740a6a33bb4692534d8be20f6c98346c7977a354469286c718694d2637286fd291900d60118034a68f0374ad4932727ed4d06272933b883652b299ad4bb1efe563a999c65b2dd54cc606e93eaa6573bc475253298a1631f2991c6f327e531de37286e30dce31da476c8ed16410a661078298a61f2eec5d58993170d4c066678ca719be330c97fc6630dfa45ca97dc6632f2614928e3d1c716654be61bc92f910de47d445f9380a5f32eec5b286630dfa26a297ad19d2a924e9244ac2c7112926de38c89b6a5d7198cbca52db894a3d3a95dc2d106725e349ad52b9b0de15ba95bc63f0cc64f62959cef11b694ab63229314a53f4dc4647528d8c9a4f62941c6e5262947b68f68aa4a113114c844517ba5f213e2263c34122f50cfe1a0833f098d13367398708898f1334263806ea4ff06ac93ec1a5287949ce0f18050a4e31b8c98a52678bda5b0a930d2a31c19452e8b488a49f4f548c04d95a90106123a7bdcf631dca060c7e246238c4650bcb334f299f363b940c08f629e330dec8a5974a9d73349c0488bbe9d473a8c7948eb903023dea757cc5d170e513c6534ea59a62125c6b14ea39d463c640bf8ea49d47060c0be8eae928f251c7518fa6a4bf1964a5b50899fae30627f8d70d19193fb666f83791b69172e83890890b963fb2751c9471d463fc292ed0550722408292bc6690cde5cb48488d4ca4ab1d1445b90c70ec2494492a89231ff62d9292acc8d289e2ef2928d50f19c1102e6db840b1b55124e33c8492a483104420686b0a47f081c19551e78082011c245435589c6479a170c2e106aa382a91ec97b06e548ee1c282ba856b0ad415b806ea46b547c9008e70914f192c24b88a6927f1cac49f8728a463) (ReplayFast.packedGroup 6 0x109425b958b2396017415c8f4d21f61a9212ac0af0a5258ba08bcbbf19c609146bd941b2182001c6da82c3055a07fc2b4854b1b224e9432d93571eea378c42781170faa58ca0ffcdb52182158c2a2905f1d7202747788ec6823702641768025000e14240ff8d7b1b6e1b942a6871f0a52046c9688bbe8237138405788ab101e13d40879323191d02661768025000e026412a811b120e194c155901b27626384860941b0766152c04e85630a56372c5b3972b05723cfc35843b38ca6151470889350ad1046e12a809905da001c860941b076614f46fd814d0a36046c24082b9248114f629e825489670fec2f3882b09650ece01280070a9a154c29585290caa14f41d9941b21822534ab084688a7b43048d09102876737cc6e5923c84ab02641768025000e09542b483b30e36241c329913b0a96146c9348425096e051cb1f8f4d1e5e53d414343b384aa0bb4003854d06de465c7348e670f210cfea638e2c85ab38b48e68e1e84ab02641768025000e1c7c2b198e121820b5437794b5120e194c95a852b0a522d9c359879506d2027419f867b0d5217d49ae8e73076605346e5825510110cfe329941b21820ae435786292c5d0b56a0d90c131c20264176800705aa476c1b79197029a558436a8e730c5a14f216ad41b2182638404c82ed004a001c295855306de18d416a86550e0e131c19f97210d5118d6012856305da18d2348cf49172e3eca16ac2d5129a117c6f942d58caa492416a814d2ac2496c234463586de430400393b11be6440c00e95370dfa495492b8741116e1d841bc92508133026431a82ed000e009434880f7283643042b482c322925be48b546918a9a07fe86081fe8c6b18d401280990ad20bb40038a3b0cb6378c34892c69bc7506c860894d029a558492d96fe8d2318d400382ed0132009451d865b28364304161871b0ad21a4434380b71bc628cc93d8531055a0e545ba93451755378e22d9103221a549a51dd0c10a9602747cc4a1f82c2272a348d41b21820b042988691055245aa31ac09921820bb4003854d03ff3d7c8d98f98813302646f195fb1bc60264012856320be506c86082ed000e142451d85290c6a0b4cb9e81ff1c5e35dc50f8db29c5f0b0c8a3897a8c6b5e9431a8d771b664d245dd46358c6a1bf49aa4de381320bb400394a721820dbc7d98f91172e05fc7a491b31da928ee8ed90df0daa3d7a31ac8b70ec222e4407943f1af2323427090f08133506c86082ed000e28ec04c809d058618d407bc14d2762046c1b380f7276918d6519927b2df20e541c286349477001c17690c1004a026404e8f990a5228ec0a693b10a3610445354a3b9b9628ec1f04a6da51e3e9204cc5531f323d7c04c814d29f526a637e8de28d4357948c18baa8d232fb44288c2285b722dc425876105b50d36331938883ff07fc61942ed804a0bb459b88fd0d420d34573872102ea270c2b48b23162e619459a94b5120e0d64ac5854a869b1a841768b37004a06940d581570d222c5c8f68379166a0d34483852d16451a4616386908d430bb459b81571666198ca1582ed15ce2cdc33186fd004a06940d5815713521a46a1e8ad285db00940d281ab02ae0bb42b48a6d0cf21a440578d7b1b224d5c42688530fca1ebc8fa8e2f19c61c845df8fb51dbe36da348c007004a06acc7090c105da15a453686792a6a0694348872113864a9c3508edfa96a241c329854b06b2443a350d553320258ea348c02505da15a4536867903520eb4348890700ba152c66e8425096e5f62348c2ed02ae1a443504a6d85da54d4a0d90c1004a06940d58157000e14245368db51af636449e19357109a214c8bf880f0fca1ebc8fa88af1c5e338c76f8db7177e4a9c16182ad1e260d9c8788c8e9dbf4e5c5df4e2fa87a323c702c2c712ba4b52536c0252a6a06ac0038a6d2e22565cc7e4a6d804a0bb42b490c131c206acaa9854b0cb629b44e192a7291610940d586dd223611a420691df0a3529b60d281570a62198c5369795199d29b6a1e92f885db54d486098e1004a06940d481ab02ae001c38f852d0ac605d40b98a6d05da241c76f8e2f19c65c9470290249dbf025c78b4e2f9c5e3b5e6618ce1143e2fb2717d76706f235442978c3485db54d4860850920be38bc6da8d7b1aa6338c2708ed7076a4bf4176943d191d0bb616386ed021e3ba477384f707260bb276bd1072ade3bc476f4e2fa0be54d48608e2f1dae440c999434786f20d1c8d54ed7a7d63b5c76f8f2586f209c2717d0451c0b50f41b641ff83fe30d26f3ceb92bea3b426f1cd151756308c525d74b2ea25b924f7c6fd238645a430288a50e551a865ba8ccf19c221dc89688648d235d9c1bc8d8f177a14e6bde89448a5f432487642db8e4e36220ffcc3718165e84a1f4025a80e001c28482db004a07fc59b88fd16461bf4272852f2182506c58b9865166a14e4483854b05723844b9a8ae716120de4a584539966e1bf459982c10cc643ac8b18123269d14be0ff8b370dfa009459182db0a12055c860941b162e14bcc328b35120e152c15c97350cf62c2402e93f3203114be59b92eb166507fe16d80070a5e6384860941b03fe0b0c32982b90cf643ac0a3851b13de52fa0ffc2db000e565c0ff45319b6a363466f8fed2689060e7178e050306379a297c025000e14bc860854d232646cc7e0452f804a))) (q (ReplayFast.packedGroup 6 0x1ecca5a43b38766057400386ef0e921514214873d06d216de1c582d12d8650f48ef922901e2285453e85b714d11d261d980070e920de41c596c327f617740fd8213317a36b45dc8a0f1a411d263bf924f18ba322c5078b648cbb190432e472d89c207fa1d9c6fd2e5e0d340ae872d22a222ec45b88bf0faa431c3b387490dfa0d34b979151117e1d9c45b90c7117644a41258a6328ee055ca20972f07660ce4b7c987d24410eceb9783b3055244bc1cc81fb065e48823bfcd771a12283c5d1472d8dfa5cbc1a6800722a222ec45b88bf0faa431c3b3872d0e9330ccaf28b568e5b1bf41a6972f22a25be49b8824b116e431c45d87d51d5e220cb208b648d4b5ea449046358bba25022dcc94913a5071667186fd0cc61d0445f8767116e45e445c91fb117620b489484e5135a26bc5f6972f055260d409f8f21038a147c30d86090836108414096ef2c3a3f9c052453982c214e226bc1612f7a263221ac1612c69108e27297b888170da439c415d886a057467189b119c2102c661986526ca333c452871f21464aa465a80b7085e158c4ca968d24da12f4c3385530d9e1b742738e2b27324a8c10795668817057476b8ce282bb10d4003815d1b6e35e427086fd08160e2c3ef8daf0cd20de48a888bb116e21d40ff8c8d2d861d249fd440b8dfa30d41be939d117622dc9238875218e3fc4b6185dd0bea17b46d48daf268a46e44a098951b1e34946a883d30ac647e20aec719086a001c26b8a5b14be16e41ba8d7b26ca113445688a510ea427cb39838b186e5a14125921712aa05740ac82cd191e5b0c2ee85f50bda102c6d58db1077a0ee4322866d0ab61d6421188328b73135c21a80070b7236c42cd86ff1af614cc16282c7191e50f4b61833901e217742fa895f1b55179e0fd91408b73135c21a80070fbe17b461b972f2d86255464744d78b72135c37e838b139e4fb226bc5b9086a001c1ba93dd071642242f696c309ad16e60039371086a16e43ef86fd06f2149c2f3860b0c0a40a422945e7ab664c241638669191116e62f38435000e18d4a1e93fb2d8616e40ed80f1142918d69f690890b36135a2f3c435000e17b4b9796c327ba422426bc6fd309214cc1638bdc886b001c21a84d719c60e2c6da8db70c7e0dd461b9583253d135e21a837509ae337c67086630dfa454445b8761061a1b9466144d7886a0dd426b8db30dfa454c45b90c7000e0e2c1ba93711fe1135e26b84350716001c9b883b289af10d41ba84a7a0b250fa21ac007086a338c2538db10dfe135c6478db50cc236dc3bf88710ec24d946bd44d79b6236d41638634894f001c9b88435000e129c37886a4894f36d46db8c8f27fa22b49238dab09ae4fe42ee84a689af338c6db8c8f27fa229484f8c372e5e220a21ac007086a1bf426b8cdf19c221243319791117622dc43a876127fa1dfc62744d7886a1bf42f384d71b6650dc33491c31b1a158c9d644d7886a1bf400386630e8222ec43a872d1b5e135c3bfc6f30e124fec2ee967c89af10d42f3872d1b5e1bf433187411176491c0038c8d22560b1c3bf8da90de24c2c3a088b7218e22ec43a89410b9e35440fd85632b1e363c11f84d68eff284c5de472d8dfa198c3a088b70ec222ec43a800727fa4d9463a86632d864fec2ee81fb0b9e35d2352c5eb0e1110d6003843519be3384bc888b70ec24ff49b88c4e886b001c21a8db30dfa1a94b6193fb0bd6084c6d3834d0c8a49c2352c6fd14a6322c1d986e72aee25246d397a5255910d600393710cc610d464686fd0e8263445de44358cc618fc7eb86a52aee10d41bc8a008d4b2f7437394928c6b36dc6bd96d111565a7a301c4e127e9179e003937108a914f637387c88a671c4c37284e1267a4d92295d9130c0628b4207848a8a4f1b94918445586da411a21ac6e70dc6321a1d9cdb519be30cc7ac8c8a85db1bc4a2f4083813a440c9a3942d08aa1954041846481ef113439640259c1608343e640078a12009400380fb0ace1594a2e888b1666353c6c68c330836139407b838923fe36b408dc6ff1fe903de66f8161049602661bb8526800f0094176809911fa046c00389070ca603dc80d83b30a9614a412acd93291503de0128099166e046c86080070ca6241ca5a941b0dde1c6c573836906f20b4407b85690a9644ecc05842524d212dc70d80b7057103de08d80070ca6241c04c8b17218200942b185450a65001e04c8b1709c2506c860811b166e1bf41768025000e142459986630e8222e48fd8503154a0b0c12a8ae701ee10d48cf8627302d10d659982ad0efe2b9c59b86630dfa1d0445d882d0c861a648b883fb086a15a45918471229245cc3dc90a6886b158c2a28bb684ab0ab437e86630e8222fc3b388b7218e22e48fd824506f2283c4868349027e1de41ce41ff8dda225208dc099004a142459a8b17022e2cdcc3284350ac62c8a08bcb35162e1b9459b94a1166502661768007013202bc08d871b2182506c5df8117120e36d416182ad0f223e8a08bc099023635ec8608a6105da009408b80f703fe194c1558c8f2036043c1d98eb91e8d07fe176811b022e03dc04c8bbf28364304377871b004a001c6da82c3055a28cc0ff809d22064c9c22f845b0ad2196c00d91111c264e6c92f9906822f0264a0d90c102361c6c05782ed004a045ca5a836904aa15a42a5867924d2) (q (ReplayFast.packedGroup 6 0x7941b3873c83cb057401282d32e7a071407986fd03ca1d0445b8761089e0d7c61a93651831113e5de936517450796337972d0ac607921afc89903f60e049fd41e582ea10a429f86d907660dd439081e506a229c43e089f083cb4424ac5865f1aa260fc69b41c581e6009437e815d05a6113c0e283671f0226a423084e50f4a1f3c0f2815706c60d7c11f83750e8a22dc8bc9275135e2ffa0f2c8772f2a45fc3098671117a2d5c5ff8745212e0e54b2041c582ba03cc012844f0dfa0b4c0e2938f02ae18140f286130cd219bc34d916913de1f3c69289551aa11a6e6a0837f1b1518165de89ef175507164d48461038a229430286710e5630d2227c6fd05a65cf415581752fae57dc45d88b70faa1d8422788650d35113e5de937d170d0d36bd0937c804b03cc0ae8721000e0d34012877f0d5a38a412983851316610cac584130f8a38440ab844f0c6b1394292917f117a4aa48ee95d51a99113e6a086ef120e3de4227862d0c6a362a356c0f3069a00943bf80070d5a25344afc6531cae24d24a6c4392e5a2534b9686fd09ca56ec23091632f2a186c304841b0f9e1ff445c8c0b23f60dec151813f073a1de4134494dafce2e52356cc7f18462eac37e894d113e0cbc2fa8710804b03cc1a6865302ba1c844af86ad1c5219ecb7189ad0ca638a4b9584132b7619a433789b1070a194c714972b0f8a12041298721004a15a467d80911dc926c65ca837f177126b632983851c525cac3e2848104a61c845d58d1501223b9401285688d5b26a44d6823f135e2d5c5ee8bff09ca11843278091082e2bac3e7826904d656ec24a82a103d619a43568c2f0bd630c24d7c67106f646ac45d88b7117e1f548bc876710ee1394add92750c1247045c349ad93521bf423087cf135a22dc8bc962510ed26b6ba587410e8a2d5c5ff8613233e59040ab8395270d257e0ae86c70699201e1c083b2869b03cc0ae8373100e0d347148481070a610ca5c87c5146d0d360ae9739069a0dcc8da83c09243219423088a4900f0574b9c83730a9e41123e0c1750ac647446f8469b9a4a5b9461a45b78a4e1ca2298c123276d118637e90a30e8219c461184e526210f061e088a510ca30d4bcb8d8e87831bf4851916927a21d021a6cbbd175614c45b241e58dfa1d040e288b71b1e057e3b0886482b738a4129985081e7057434d81e501e61bf41b38f8118660d341718741117622dc45f87d5225245e43b3837b078236346bb93572b76057c0ad861b0c12107c5dd96f913f6579c3e0826687830d9c7c08c330de61cf4a088d2281e7057434d81e507820d9c7c0834d1f02466c37e815701e65e542db81e3184616acba8974a87830d9ca3d43a5ac2a0cb20f2c69b02ba1bf4490846114a229346458d8d09ca2eec4af84390cb626b43a088bb117222dc3ea880f0fca45e46bb86ed021e3f7c73881e509ea4d5cadd83f5074a353c0af815b082626e43a98c33100e576c1e049adaf4a0d344c6c4251371257e6c684e50dfa348c98884170f9e56ec30997a5069a255682e964088c3248437e869b02ba198c2308c7516ca31fc3a09173055a22ecbca95bb18ba1f5430d84130836196cafc8c6902fe26e4c1a8bdc88c3255433186fd08c226342729163117622e43ea882d101e257c321865b0cc64eac8cf96f9047e18dc75d86992bf24a5c13385dd092a02340f18469229a0ed47ef8d7292bf2e8c376810f2e760b141c093ab23be0aecb7c895f16ad26366b38bab021e0ab41c082d92756477c15d8c2312bf04841bd8f3488c3152c98782ad30220e0416c93ab23be0aec090846092ab198c0ab89552f2a31fa4aac66302ae16dca74816d0dfa25549758a2913861bbca4584eb075e0f144a68d89212258446c5495582ae152c98795f52f2a359c78a8d14929b2eac6118d892e965d44aed492182ba1b1c34d482b82ea1c842a298a123b603d47d146c78702364ca4586a1904e29da34dc00726e21bf40ae869b14a636cc6bb8bbb0a4e1934c32934b262a36341ba8a1d2f491a6e0ae800731de1bf434d8c8d1af20e0427086ed14b21bf438a8a1d26aa22ec45c87d5105a1f94350973d058a631474f9657065e36a46d785eb2d611a865de8c350d8e16acb22861d03c61774b578da88d37198c293863f262916debca8baa8a631b9c98b43b382ea4d8c70441c5a3864d420aec00702ba1d241d9815d19c6337c2989301199e338c33195bb083632d420986090c361bf43a088bb105a1f5432d81c516ea0ab48e9894b2bf21a642ee81e3011a12548a684691bf23d32298c3b302ba337c003937119862dd415686ef0e36313c1b4810f0e7a329c5d680910b3e3af21d9c5310766057400393711af636443778ed9191d14c61d9815d000e14c41bc86ef1ef21bf49a28d671b16166c9b884e10e321a6c63f453187660de4298986306f222ec45b88bf0faa45e486387670d410ece0ae8007076635ec37784e10b6e3de46d8859b0dfe4a7c38c869b858e1bb45ac45b78766057437780071b6a1a6c2a284290e7a2efc1b485b70c865cbc61b87d72d9a58723ebc8871122431c3e887672bc91a6e6da86ef0e36349c3208bbf1d72091415682690fae1f6440c889122ba354c41596c30bba1a6cb0e84952d1a30da415ceb91af602bc647836901ea37623d9c6e9051d1dfe2a2890687670ecc003815d0e93) (ReplayFast.packedGroup 6 0x1d34314874f0f624dd416c948b02da06941968ead0cf9113e01295c5004a009c1e09715000e222c227445390ea47ec165444f889e114c4248cb50836139437787090a3e1774b404453889e058427286ef0e121774290884f10a621d48fa96891862156c605444f999e362c6a08c230dde1c249b885dd18fe156c912951e88570aa41cc43c1804a0e3c8ff802483cb5c0487d91f8822f48ccc044027804e5174012407989ca07949044027804a009c3d894ab00f236cc6c68d771a9e39c48bf88af078101e601280270f6252ac215811714aa363c6bc93cf1aa236bc3328e7108361bfc1eb884f109a4064957882110ea47ec2868477094645042ad85070d1e0874ad190e30f0a01e413c80a2822f009c21580250f620e2438e800705b2364c8ef911d022e1bccb6193fb06724c8c50a86bf224a580c2da971f03e1045e01282d90c7e1ec4a5583890a4e63fc1b58157114a46b4a6e85270c7e0dac45291ad022e15346b3810f06e65822215c025078b0e248ff43c190ca2eea165d6c92281009e0128027071e0ce40a0c36f02810a961c782d127f650f419c970901e237f4185425bac1e1a4a013c025004e096c6708c8d1af2363c0b082c709ca57142278e4b109a214c3f287af12b9096e01280270b6e22948d695c504b6333c6618e711969096e01280270b6e22948d695c5071e1534152836d04b64092152c6090c7e114c8558d8c84b716dc45291ad022e22ac3f2825b021e25647a183932d75096e6b3945b1a6d045eb828c74804f15941c795c5257a47a4a0f8027022e337c6458d771b5a0b1cbb69364804f0e3ca0f92bd004e33846468c351af236bc16384e10dda595c3f9951e822f18fc293836b115a21d408b8c4f198632d442484e10ab6618498185dd19b60ed483041178a4e18fc1b588a5213e22ac08b8989130a09fc5ee4117858e547c60c96d11861009e389871919c100960128027022e096c15282ab15a50a9612d81170686009c01288fb11f22cdc00386c71646139458b86ef0dda3de4598859b0cd2487cadd979505920b2c210841f0f45096e08b8027004a2cdc37e80071666198c12d83671f022af43a088bb154a20b4b66964484b700940138b33166e198c08b86fd000e1b1c5918741117622dc4169179154a45c46c985dd162e1bbca45870f21a20cbc57c889f157a12049fc84eb078a471a08bc117000e4dc208bc027022e05761b494b4822f00945738025166e1bf4599837922a622fc3b388b7218e2a94156890d141e21bcb698398804f00949b78117004e05741698025166a2cdc37e973d157a2a94338974b06f60a8c120864d11764c243ea86e304ce49cc5974117804a045a0aec025166a2a943268ae711fa2cdc1bc8f9d1f1219a43378abd16622524584402782ba5b64013415d804a2cd45698b3702ae009c0ba8b23154a452c8624027804a2cd45698b370b8a2b9a012c15d004a096c013865b04510096012815d04b6009c53082a5078210ac708895f0ad20202215c02502ba009c12d82a50782323c32d8db51af61bbc087842b084a26e415d86ef177e0ab4057872101ea3cf2215cc8f1af6043c5df8db5055a02bc390856927560aec07a8f3a8783298421494410a8a14d43778907070a48ecaff882a854b00940ae825b191e009c057872102ea0a946bd94e9296a043c1ac958b2e6d0a96012815d004e096c5df8db5055a05d4647865b1af653a408782a5084a26e415d8f3c854b043cb9b425b804e00940ae8007177e096c169842b08c24e3c61b8241054a0a8c6db83c1272e35ea1e0cd911b6e193445688a50faa46b41349809011a354c2a69702854b2efc169938f186e09046db864d1b6a0a94a1f88ad0faa20b413491d7011a078c1e04461804a057412d842b1b2236dc5df81571f6a35ea219c8a5235a1482215c0af14c21c841c08a7726450f065df8c37054636dc6da82bb2ab610cc1dd85dd05f61c4212dc02502ba323cb9c96d91b2236dc5df864d268622948d684e502ae14820f2d17f2ee1009e12d81e5004e0d7e2a5890684b705743638027804a349c0ae8db7177e0d7c6c884e504b60b4c1e0938f004e30da1e0cdb71a4e055cb16917f115e4df212dc35f0a9e349c1b98de704b50d7e6db8bbf1a4e192c38981752fae354c20a825b05a65cf461b82412dca19cc3e787d510f222b4c52425b977e36dc6478373314658644568c370faa5b920f2c02502ba36d40f28d9109ca096c5df8eb9055a0d7c64783c103ca364438b8d27082e3ae49d58db5177e0ab461b82bb1c9e25c21e0c1e502ae0f021afc2d306ce3e0412c835e87833ae46938d912c5a214c3d78eef0311096e012815d03ca36d42a78bbf1d720ab412d41e58d8e07921afc2bb1d810b6ec20945722b907960ba8db51a4e36dcbeb8d53177e457440b88ad287d0716714838530861f147084081920e1bbc155872107020b646c9919f23be4d8c317808101ea483c8918ea281e7106c89e9808804b03cc0ae80250556079407981c5004a1bf40ae82d30e420d7c714825309020e144c59843271e562c209842b0f8a055c16d86351b1d0b6e4f78d4125520b6c2fa8ca886bf0d7c4908d8f186a1394120837b05465d2c45d88b7117e1f548bc8767073a147c304826902fe0f02227cd8f2c6a35421afcbbd17562d5c33891c283cb071401286f302ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf0414b81411b8a35945488cf51b8e127c12d8da4893f0f5c33586ff0b36139420d8435109e2134410887523f611ec23b84a30ab61404283868f093e178cad189c721c61e1412780a284b70a5c0a083c104b6001a299c71f0865096e6c384e119ea1c646b28dc507ae19ac37f859b1b8e19f4c168d330c82126429987bb0dc216dc2ee825b0ab514ce38f8cf5015e0b1c64f843386de1fc20a0c00707820a5c0a08d631b860f5c33586ff15122a342198da309ca106cc0492af2032213c426917f104221d48fd88af08ee156c8a085070e4e0fec061821d02664f12219c71f1b861bfc2cd8cf31ac602bc6c293650a6622b41638875193a156c19c93230bba46f20a0c141197e21241eb863f199a1b941b588ad10ea61842ad869b19d105060a0863f0866516c6cf859b0dfe4f0c6b8853d26ca3214456887509b362e45354141828213641eb86ff0b3618fc3e484e126ca14f4456887530c2156c2ee85b714d61bc464947c987ae113c43898610ab635f434dc5dd0de216de535870906da1e5481a44d99b024d94c1688ad1a5a20b4c208bcc8283357c37f859b1406003431f8d3f0dca13843e4827f18e2305419c838b02810a5e1e085b7052e33c46b08dc107ae4aa44a088b90bba47ec1bc86fd1b0644d44fc85092d86326a14bc5b7078213640034085841a0a5c042829e89b30efc26c8cbd0d361ab6bf38cd68d3732f442483d7138215648ee8941117617748ea88210b8232b4c148dd30b7a13a400d8ca90d5913661df84d90dfa1d0445d88b7117e1f543b390c722f20de48c1869a8fe34dc43c8936689b3136495488bb116e22fc3ea8821218e1d9c3f883d70b8215641b7903312022e341bc95e48fe3136495488bf0ece22dc86388bb0faa0de4af28bca8b6f0f043f888490cd21bf42db863f10f20f5c9548941262a22e42ee86bb0dca1b9c8fd8c4b2dae140243cc63f109219a437e928319611fc61e087f090833514608837d26891fc629386fd06f21fc4415c66f0ec51fc669e8d5b0cd260fa3e0c5bd19ed19761eb84608a4f1bf41bc852688e708fc8f543c1800e0f042398d6519ea371c332865d1b4a058420d8435109e214c8fa897517a519762398dc71b0e2a5467a87c10cba1904699465d952a35942e387c11a66197440a881110161cac62398592af11cae84f83772d9e5e7a33ecd65305a34cc40b865da2ba2f4a239c473197e33cc31f945b19b2333437289c5197e1f04657849922c22774674957717ed11ce239865d0cfa368c0b0980921fe45fcb4488af188a1c9cb70467d8c7e1994a2d8a3f148635c4b4f827f115a30b441693f90bba580232ec4731ac610ce6a4863f09ca0584219872a88e71564239865d151e361437287c11a62192c1b588ad114a491c84f867c8f831564c1485410b7a24046e986dd04221764c5f87071f9119f637296ed188a4fe4abb98d48cbb1564332865d305619f232ec6650c7e4df424c88ad240e205c41682a9126e1a4c1da85dd0cba187c34090611842458461d467d9a26279c4f1969f04fe22b4602882d27f217748b88b8e88e734fc6b18a0313fe09fc60a93f92aee42442ee8d591202622468243c1800e0f0437e8473138232f46788ccb0cde1d0445d88b7105a45e47388cd70ab219f465698290a82374c2de890109d2139c00d87f117ea2704356937b0f811fc6340820f0bb51f06c1a81c119ce18f4b77961d092a17742c7920b0ba91ab6665836d18a653a4977467d905a190424c865d2dde1a045fa447388e60de433e90ed117622dc45f87d522f2431c3b384351b421a6eaf28bb28cfb4d146a344738ab20de42398d61255222ec45b90c70cfa34bcc1485bd09ce055cb4295d5188519f633793dd2f322f3a239c3790ab21bf48a988bb116e22fc3ea90c70ece579426c8473171a16f448081572d0a42445ae44738dfa0de48a988bf0ece22e48fd88bb105a208440b93dd082a190424c883b0cba170489b974f08e65f4423c8681055e0ac412780a3183e1e14270813f2801136637e837922a622ec3ea88bf0ece22dc86395e51739129e26c843488e70de4416912904960aa4b7797c708e655ea1e0c3c1094d18d63b0872a894f129c2dbccbb27523322253c4a70cc618fc37e837b262a1b94012957717d10f0600383c10dfa0de42db86350cfa35b46a2866f307d19f631f866326123e743728ba08c6b156437e85270c6a4aa43f888b702ae1d842de936526fa343a31ac71f0b4234f4c2493231822139caea460584264fea2dbc6fd02c2217a1e0c60506f20f0437e85b7255222dc3b089230c274d94639460586da156437e860506ea16dc87687f1116e055c3b089230b7a4d949be8c588c0b0de481345b78b6a56cc1638f2b307e31922dac6e50dce319229fc559263d14d664182631855149e9d39152889f1d84a1f43c5914a46b4455871309ca596a1e0c6fd02c22ddc8588f2a804b1b943718cc4800f0094ae28027004a0f0400381e716120e2422783c50a6a2cc2227cb090f622c8c59a844f16650f06012945d004e2c24012800707822cc41c785270a6b1bbcab487091646177408bc1170ab5149e0138b3307822b9c0138b350c7e2cc437f859b16122c5c37284e1061a1f244568ad326d24fea230c6ff27f62104a1e444f8c7e26f458b4027804a009c22780070dde1c24386823d0712) (ReplayFast.packedGroup 6 0x1846b841418dfa268c3b140f7a15a2522030c4e502c201841a44025800e0504a3a8141000e009407b83c5089a35946d28cf5086a2134272852e8a634244298937e8a5f2a5433d87df02aa37146638c9f0dfe26dc6df444d889a14bca9c8cbc853f0f5c2cd84e524124abc079884f013e08fc43a85e7053d14be428844c88ff62b4c4b8346889b16dc66b43d1871629ea1e2c67b004a0f141e88cd9197e6024427917f102e22bc3938ce90ca217d4924889d0d520ed465784952b110f461e887df0f5221221e8ccb3135619ec95488b70ec21c9c6638cd0878b11342db80af078a60248bf88af315e1c9c33d921502aa226c32886f10bea49249738f23113a56441e843c5940a19ec3ef81551abe331c63886ff1ab21b9c16383c50e4d11362db80251a92291433d87df02aa367c6638c850cd636645da8245032a27442ee889d1a3d05561c5943d14d603c42fa8a7c81ef001c0a0802501ee055467a8cbd19ae3bfc5fa42798dfa0deca58415581ee001c0a0802502aa311c6b28da5086a214c8fa968882ab05040aa86fd04f210ce21a917f117a0f061bc90ec84f342d4609415598561bf429a8d470dfa11fc45b90c7117247ec45d88750de60df4bee86c914d624ec2ee855b1b3903de0038141004a1a2407b815517ee336465f867308366024427917f104221d4457872719d2492497e8fdb1092166c1eb855b22824d4c23b821d04f202844ad84b282ab03dcc40802502aa5f9c37e8beb06f660fc660415599662f9c1bd884b236d03de01283c10a5e03dc0b0843521fe45fcc57968916bd03de0579215148a30b41bb93c31ae21b9407b844d1a3e19540aa8d9f0dfe0c842198c848a5f352460a968902c21fdc8fa917f1162299c69f43c1804a1bf41e0866f06f217148a890dd307e22dc639876114d61c9c2fa8d6887831bf4ad7852e867b1bf467c90b517f10096012833d078233d465e85e3195a19bc66584e1138219ec1c587df1092331c1eb8ce708c2314c87b8b7c87830cf42f18025078234cc6b28d87082a2a5433d87df1b8a331c3358dbf17a61dd475f43c187820cf22dac4951e0d0f062ac838b06f20dbc813433d804a0cf467a8bf50dfa16d4656834d94962df219ec025067a311c1bb85b51b0e34cc270834d193e29ac9b885dd0bea14246ef8dbe869b220c35287f30de2203c6df83bd1fbd0cf62ac85b5067a0d34bd883c10dfa307c270837921da22ec45c88b710ea47ec3968be10de629ac49d85dd0ab630fa1e0c6fd082a092c1be847f04c622ec45b912910ea5f2c86396cf27be18ec94283c114d617742ad85f51b710f0664b836d19220f5c92492fd20650d366018d110dfa138423f8263117622e4630887523f61bcc535893b0bba156c695433d8b6a156438f89fd1826340c5ce836f2dca1f3c84f951f0dbe31ba190c719058e1bb487741558bde17b43598bc9116a0cf409381cf12f20552012c3c1069a178c0128cbf199a32bc27084150d1d02ae145820925e63de428c8a47116a0ad405583208d1f271433d87c9241900962f1867b0fbe2124347864b0cd21bec94189a7198e009498a468f8cd21bec65186e51d6a1ca2303c3b5077a492465b434d87820d345fb8ccd0c0e60b465746078dca192c1b588ad0faa5b945bf434d8dfa0d342ac86550852150448084c908d6034437e906d0d1d0d361a686068dbf1bcc168937126ce4f6436a86de869b1bf41a6868f97ce635c658460797ca635c65145b787160de453d43c18782178c2db867b0fbe181c325868f0dca13841b588ad11561f0420a87c910f2492494c8cc7002e594a43cd1011b7619acbcc889a8f93192c372836b115a205c1de98891d7e4c0c2ee8a6b16d51f062708a051abe331c37f8d59136e622433e8c708d1f19ec69f8a271b02331c2cd866b1afa1c9c45697991751181e6828d1313d234b42708cc70dfe34a439388ad115621d44db855b0cfa318a2dbc5b70781178e33d85590caa10a42a084c9128611ac128932700a6374a2dbc5b50bc616dc32586fd0c0e1b941bc85c50e4a5b7c162867b0fbe0e2c9148c6b198e29ac6aa85dd311119f62ee8a6a8c0f1d8c33487df1a75178e37e882b0dfa33dc1bc983f0cd21f7c67f45b58ab2178a1e0c3c10ab216d460a89731842181c60298290a821324bd686cf0b1a07447918a468c0f1384372864b06d622b445588750c0e3104b68855b058e17745358be28c0f192c4b986750bda331c5358c3b17c60ef498145b5878216dc297c6fd180e0de42e2983f17ae19a453585ed181d128e1be852e878315642da83c10bc6128c303864b082a1a3c372867c8d1f092c389868f1b021af4b3d87bb8fea485a303cd131a5a1b9427086ff06ee181c1638c6314d617742fa855b290234a234dc3d7257d0f062ac83c10bc760a4214854109925eb436786dd0b1a0744a148f232452291a1e0c3c11a0a34fc1bb864b2b0631c453585dd0bea62246ac45b58ab219d47ed85ed2d4a240466385b514d631dc2f1867d1a5239dc631468f9a2619f61bb80f68bc731dc2f145b58ab23f6c48085ed14d616d46828c7106ee5d0a2dac5b50bc71bf49ac45b78dfa20aa251c67304961bf41be948927b50f0612585590dfa19c41be98491fae4e743a1864b116e229486388a102ae1f0214bc1232ed1050600398370281096ec4d85bc8283)) (q (ReplayFast.packedGroup 6 0x1a94633937114d614242ee85f51bbe350a233c37d0dfa4d146838a4b1741118eabe84630ab2150c03092c502e6241c6008bf116b5118e03084630ab2092c2a18719120e4ba49628d311ac636f40ab96850ce61664b1c8bd088c715642a18907258a055c53187f50faa128c68096e517350186abe8060889b465418fd18122b901861a6898300c20c7c60a8c05185a12649e18aeb16bd0c7e04c8641055210f424c872b110a1a5c2ee872b1022092cac283b525920c7cb3c86471b310c7e6b8831f1af910f66a496791a7d01864c1806106f210b421e8a0f082a56ec5aa443d96ee2ff2216d345181101864c1824b06fa0aa49f28743073a22140e0842d087a44dc030442d85521a2438d82bb1ca24dc41688791085a45aa21ed3dd00c2190421e8d3513f2319a216c15705520ddcb4287f5213e44a43fe912f12ca0e621a6c5590a86421218fc599087902661258d051a3e0584272841b0131080eaf28b848337092c1be93e080c30cf495488b722f2431c21a8bfd12ce316a012c0252b8a0182056c48b080a18b2030c061015a00940038cf5033603dc42486691996209465686fd040645cc66b4203863e5a320cdc061015a33d4003802517ea0d340cd853519e1066e0568007004a01840cd884908720dec33886fd08e20aa42e1974b19ce22ec894882d0406335c51295bb0c361824140961d2dde178425642038cb212d42ae85412b62080c1edd0fb2a46639a0cdc4b5084a0dec66584e10ce21bf42ae867f136a4664960809f07b6066c66b9151117622dc89491790a3e186c29a8281055233c21a6ccf517ea32b437e834c878f1bf496940ad804a571405642999f663b540bf8f9084a3094414c42dd8de61132104c687269a08244c740ad804a02b400382dd104a03dc2ae831f0aa203e42c59371078b0db4822431f8976130425f80f7071610bc4ca89e1008e598c52785850e1a1c4436886f10a2a0c9216ec007004a02b407b8825016e1574454968d091610b42a88cdd0b19080ea07846f21f64b020cdc5410b7a4a9c23340ad800e009405684b50a56001c01280ad09761304217819b0b1243cca8b942926be4a220cdc007004a02b4030819a834f130428c84bb1e221614a8b86dd0aba38ac8c38a7e833712ec25a84c1097e15740cd937106da069c9eb9289149e01047dd41a7a8324dc499894e9254a3c4a0cdc4b50b0a1464bad951727de4cc436c963b0a660db2056c007004a01840cd80ad03a215748f383c5006a069c2c6855104060b7452785fb091d0b7638686f1091d080e101848e834f02b401a81d10aba479c1e28517148e293c8d8848e815b15748f383c5006a28442c985950aa2145c0d382dd0e0202b452385fd091d0b762a88a6b06da04846f9846308be418424741a78a2e15748f383ad19ba639caf780b3034e068452782dc815b26d405695ef0c560c7c95142038de2479c38793bf078e57bc527419b804a001c030859d2456073c0e8842f0aba479c1e2803504061634a0c85410bae4dc4a76819b145a552c19d8231003a008c9c6818d0eb5066ec36819b031e4e7c9528ec28baf15748f382030b1a15040e88a6b06da1c4438486cf0da21bc4be48191031a063c9f5832d091658540ed90fb1d9d080e0e8842f0aba161c28b8a472a2e50a49af82028b3b00940038061078a157401a859519ca14cc1b6859d00ca0cec2eb823b2135175e2ae85950a2e284438591bd0da25f24c5f90bd213516762ae85950b3a479c2eb8a4684075d6ca8b8e2b0dba080cc5f45d780ce018caf7812107c6007495282bb01363c4a2dbc67f2d4a082c4c7853d87b617c4b6a42058cfe5a942ae858514fe38ac2f982052a55082e2f9820a837b42f4ac740f9871602dcb0381bb01f206f2104c2090bad123e2478c47187e30ac9ea91dc891f123c29e8dc52d1236fc6e387f5105a258229ec24b25021bf4446448f9b4a365c6d085c31b39018601295c500c106e609381cf03710186012800700c2017c01ac5350069017e25f855d016e566c8f38a11091e44ec15a4035806a1544bdf81cf03a2157425f858d23ce39cc28b92590d62293c02f959b0da2532201ad5dd015a00cc2ae84bf23ce284473986b12c6e0ae4b91870b237a01b446295670da261ac01a45358cf215744da8655097e479c5089435301514be92c818f2b351136263870c87a319fc8fb41df948e1c22030c025000e01842ae844d015e33cc666863f26ca22b4416852f07a22fdcaad96ef0bba12545358a1118aa0db40ef452f999a33cc07b806f17ee31541b682a9021e3fe47a49391024111360c58cc90dca619437e935919aa2fcc07b89952d1a486c1e841df82425c720a0c6fd09ca077a07cc3ad01f2274a030c025000e11340a080af00c20f4641283d10a571544a0543d1871610bc4ca968d0a66278402384c108020db4b318a4f205616244934061828202bc00683d114d614cc0308c4511be368a030c5dd00c2308462086e50cc257fc8ac445593d6641a030c0610552199c372915887a30db473583d1188a370c6c28c9d06ee1bfc270832087a318fc1e88c2118822f8c27086ff0a790f4631f83772b06267413f414186f20f440a0444d800e00941e2c55d08aa01be33f96a50aba1bcc535937125e617cc28c806f131e29fc4da80ad0b2653042a843498bf614aa030c24b06ee) (q (ReplayFast.packedGroup 6 0x15740d384bf0ca65eec92c91e70865083e5088e72834f118c10781730aba0de44fc8c81034e346c5d8809104a230a43438fa701f23b8a231c20f02e6150c86686cf304e118c97b92e91a62546c9678dbc88c7150c86686cf304e10bc2ae957d302e081430f8e391f4e07fcb8892112852414a107c173041e35b4506843d8ca65eec92c8433847600de92c84bf0aba017c89d8e57142239cc706803709850946338975f2dc9083e2ae8543085e4334bad95e10d9e1b640ab98271b0a286c71586fd3046307405b8687132a5a344f0966f08021304128820f0d46559a0d3c65b084a151c25a89872c92548c88998e682e755f40b9855d0e36069c21980b70d1210f4c0b959b098212ec04c443daafa05cc38d81a7086603e62ae937101ee161c07c443b875a51c2219c68921660aec8068e5126e24c8c2c386d522d657d480b41a78a865d6c866855d2afa605c974951b2bea189c71c81ff034d0f3e25d858b10f5069e34482bb034e0826aff900c840b1b64ab986d50b21069e37e81a683ff1574af0842f0409069ebad81573046198c1bc9151117622dc45f87d5218e1d9caf28b4f26e229ac0d38440833743dc6cc417382e60564270855d0dde55f40cd8d1f190a07fc61686871f4e0da4bf48bb483ff0ddc352419b881655f4377855d0e360da40cd94b31cda02dc34380f52b363e9c2c483e083371bf4331837913f2454462d8bdb117622e445f8641055250349ed882d101e1d9c0cd86bd2dde0e7421d817d09f105ce1e797ef03fe15742a1842f2eb65784c0b81572bea38e40b98205ad1a578c10282090b2105ce34482bb02e657fc6899765175105ce37e982302e50f3eabe840b0a8607fe6b88d07141e2e820dec0f701f105ce5fd8a0f16a5026605b8627234e0e2c84581bc80c3001cc1b8061004a001c04c8173197e33cc666816f19b2106c738884f102e55f465781ff19d2492402883b503c61eac5bf41ff9d7e2dfa0b7cccd0a861564af097f9258a609c97483cf195e05bc3798ce9023e3d4c62a417381320184012800702e655f40ff913f09ca1bf46588cbb1942181c93a884d22fe203c45e8fdf2e9631240aa8be682e705cc2198cd4886b29ac1b44433aafa3294a5a86fd06d22dcc525815517d505ceabe86ef0a861564962982702e632ac5f88b7a8407150c483409980c2009404c800683ff106c20b8ca0813355f404c8cbf195e333424c81ff19b239c44278817104224dc32385c1076a080c67441ff999a55f465785430ab2578496292e9079e05cc674809b077a61cc5bf4099813207fa101c3d731be4b2204cc6632fce198cabe92a91176205c04c8435194a45745b94099902e150c6608ca5082a126404c864719a107fe331957d194207fc7768cb283ff55f46508cb10a861564af092e9079e4b3c65b4061800e60dc03040a3a8ce5b92030c025000e028c1a681ff00c255f41018433087a118c0b096a9109e214c3ea87af23ea11bcb3f81551a6111be0aa8bd088c705546d1443d82aa3612219c1551ac5080e38d82030cca0cf421981612d52106c2238005087910ce5da8d1f048a0ab418f433d9ae22ea468984e52bf9080e6a48d3f1a0a3c745cf40a3869a07fc03080a304060cf433786fd09c210cc0b096a9139621341ba91fb08874dc4a1e85092de910ce270866f2afa1bcc171837921da22ec45b90c72d9e11bcbcc815517610cf6abe837921da129c5d08d071ada0de4122864f0cf601749ef859b1ad5080e0aa846281470d34030957d0cc609bc1bc833d086643b405188bb116e22fc3ea90c70ece080a19ec663143e0cf221ac55921090c7e18f9640849f2e445078cf683ff093c0ac81fe849b1bf41bc824d21d907fe0ff843502ba327221ac1ff0dde10d476c815d1b4510d60ae8d8483ff07fc1bc934502ba32021a3c85118cd07fe1a384e10dfa10d41bc81ff26f110d60ae8442868f0d1c4288c72868f0d1c1bc93452ce22e821a3c8511a69093e12781592afa0d1c21a8c8518c63c745b544358dde10d408786ed1db2347c24c84671b3211e61b490f488cf0ef48bd8646886b352476c8c70868f35c469f8161083610d433280051751093e030815904de55f412783790dfa4aa40519345116e316c3968d06849f0de437e934522a634d4633824d8e5a22da0acc5430815028e32083792e9e09341278499082a198c37e92a908f222ec01c88171076028c0ac82cf068d118e6a28b9b06f214e2221cd4518da0de426b443d893e0f545e6443382c2106c23f442da8c61a6404684132fe50f5684895d5075e3f6219eccf9141e2e4a051d2a9117620b441086fd0932170489b847907aa0ac496580a281331264221406188c6018404c8c15185a3084b548161109e213442987d50fca1ebc8fa8e0517c65fbc5af967f1809026604c833d085a62b4738442d86f210b219ecc0906f21bf433790ed117622dc863872d2d9e2f6cbf78bfd2f322d5204ccc070866305a030c46300c255f419e843d013259e42518bb4887b10f4682433d9a7e35c421a885323ea5a246b84061aafa01842318467091e0cf2251d6e50c9e1cac3e7448f86fa1bf427090ed268a098c45b90c72d9e0df487688bb0ce21bbc237987f2f322ec4a5a8369113617d4535446f917247ec37e8d1b18b624ec19c869b1a310cf6233837d067a138442093450dde) (ReplayFast.packedGroup 6 0x94a8180250e42029c03c808f070a04dc54a977317a605540b780851a6505be33d8d650c9e07b20aacdc71aca1994272872107aa19746e24137811e00940538079026e0b4c9c7815709ca4cec169938f02ae1c840b94137811e5dcc01240a185b214c2047c079014e001c0478d65026e60243448d65188e19cc20d84e50e2e028209bc08f1aca371c62386730e2e0aa45e982bb0c86090472780f2811f5ec4bf3808e8143213c410887517a606f4c418d331b7e1324a3680a11b8902ae8bf88bd2e95023e0b78b9c80f3029c012800700f205540a082d3271e05c40ab86f31c52023cc04917f115e1c9c09b867b070a38a428e81c3113629cc32680ab03c236ea0e1c67b0ca217d4924972b113a0ea209bd43f10ca2f42047c9ff14062e7c0478d63026e45fc45793971a7d04de27285232c5a104cc218d04811f193427282ad10ca22b445288af11621f5441691ad0f5a1d9c291962d0c3618444a5826922e21a64110808f07f6013c0e18185026e0e7a0aac0252ee601e6053802500f20504102980922fe22bc0aa886516bd0556102980922fe22bc05781550e4e226c1698721070229ac19c937127f617ac3c881f0840b2e7c43288ad182a2e7c12082a304a1055620d87170c9a4b440aa86bb109e482203cc0a7040a0f3c03c8be318e26024427917f0faa22bc3938c9300a2078c5b5864d04cf0a8c120826680f301e421940a188360f5c2ad914126a611dc10e80a1096510ce60a8b9f0c9a43141518241115a1f5413395db0847078c0288d58879f029c10283cf18e2374464e43cf80f230546b182a906e65c621e3c6f1003d08160a080a682ab4b4435c9126814f00943908007014e04246a38a3d02aa0b4c1e38e2904a612041c2938f02e22ecc10280850de6369437e8a3d1b424aa445d88b910ea20b48fd91d30bba32a46cb98611b3a1a0498684df12f508165d98da51a8e347420a83cf0cf6351c33783d51b3a0814c5a43cf9b4a36845bc92a8878f04246d286fd18565d2c45f876706f60e048d08bb3054622640fd889f20aa0e747fe832f25560cac76d81a502fe3e4a0aac1091a8e05546d286fd255222ec45c887523f64eac16c83851c52320c39091df2a5e35bc9e7810f0a623d8c6ce81a52d8e45020aac1090e420e046c982d91b4a30ac1bd8c8323be54bcbd38d6e814f009400380a702aa04241e38bb51ae24e5c45688751a921c841ea84d91b3d0f1e0848bb5185a0a8c1208d71272e22b4128c7d523ae0e040f18219ad8a2852104c4c90caa11aa102c3d7104221d423d977b228105560038025014e04240aa97a126ca2e8437e92a925a2636c45c86bb182e47ec1c2844282ab042469a93650dca1bf44569359172620b4604843302aa3512053c0a7004a001c084838105b263fc0b68c851ae2047c08783731e91029e01280a7000d03e61eb88ad08a622aa053c0a702124aa445b87610c2603e495440a786e651ec05341ff8ab20eca0f6c1e107aa37120f0c7170cd60a7a0dec46324e9069e1bd91ce82e75e5433483d51ab905be27297b11826458c1bd8241054622ec45b88bf0faa45e43b3839d0a3e1824134817f2f29021633d82d3271e3e041c2848104a638a4c218dd5146e078417c80848213156440340f9916e1d8499f40a797261bf4c6d90b9181102660ba8df080bf33e40488b92804b0184ae28005800a0184012800704a2017c04c8b7f195e024401b855d19b21c5c6578417014e1a1c7d38ccd01f24ba4c0b8ce90c4a0ef47628edc81f3157466c8717195e105c05386871f4e3b5407c8368814f2dfc67982ad17ee0aec4b8859b1bae212433f8fa6813327142a1816f02e60aec104405f800e0094030800504a2069c0de805f00c2001c012800504a215740d381bd0d0e3e9c05b826f08e207b404c8cc916f63354270809121a22bac74d884f0186205c0539813096102662ae8251034e06f405b868703da3e9c3318109055a024476a8ecb06d21bcc04c41ed8dfa32946558b6d09ca198c1568643262256ec442841322b506f62ae8037057606f40f68bf31992484466a8671078d07b63318109055a403a0dec2bb16da25dc80741a784a215742a1842f219a5d6c97485372a3657d43298e3902e6069c2ae8543085e14dc71c90cd040a1b3c220971109820f3a0d3c2bb16da25dc80641738a8607fa077c10f1d4d026604c80f701de06f2084c6fd16e645cc5b840ef915203bc861400580c257140308025000e00dc0d38007004a01840b981610a3a157421180052cf258c4427884d10a61f543f287af23ea3814b3f8b6b16be03dc0de838b0de602dc04c88a921865dfc077c06d197100160b9825109ca058428e8471171e11bc69889e705c603bc60281090a4a0014330843c82131bcc2ae84131152026625d84c10aba06f404c94f081df0ab4122844709ca058438c866706ee5a14b3996750fe61fdc3e7882f0fba45fc2d595f92af6450c29181d700e654ec10c8615083e1e143df875903da0b3c08480ef0dd2225c27f84f488df318c3778ed88847069c003802500c2361412881731752108c6894463ade65b92211c643048a0584211841701221a3221ec0f71a5910ce33e91d2806f194c01b97ba84a35fbc1b4915e834f001c012806110a205ca01bd2590476157425f91e7006d05ce0b98463034e291421e8da2834f)))) (q (q (ReplayFast.packedGroup 6 0x3a92102c4a11e9d017633a805c8103055c04041cf8a16073a0ffcd0113b635120f8c66f0d59077e2b581df03db125cbe741df89a6153c83a41cfa572243a0dec5671f0a00920dcd80b0c0212dc32a86b30cf249a4435842513720ae20cdc2bb254a3fe2072c65101c90626615826319ad05c6122816106964804a6e4137826e2ed2077c70d25c2146a076cbf7188e30b45f18c45287e058427286c1058e1b9c4b540a38082011c249405f8822146a02dc4e525f5007e03c801f004a001c01b8f3125d205bc39086ef2afa241c07a805b00be54e40ef405f81de017a02dc19b031235646388d05173e43dc69f401f80f21cc439980070a8e00940b7803700b6406c006801f004a01e4003816f0a8e028ca9c80ed02e206f462b810f039e06e45fc41cf98ae1bb437e974b2f2e22ec45c81570faa203c1c095db09f2095c7bb8cfc837b193c048841721a2213c40b8ebf08960ed49248a751aa905c66328cf70dfa13945258aeb24ea301c24a884f1c525cac31692470bba17d49b58d3881db2e045408b9881471c8405181bd039e03b462d8d19021e0f5c1c08d9305b2522c8ef8823223a5cac0b88bfc81db028c0de81cf0dfa292c07681b917b503b637e8a4b09c243dc07681b91849073e68386fd149606e460b41bd8e422d8c5d08baf021e0f5c1c08d9305b2522c8ef8823223a5cac5aa817186f63d2c1d783e6814733e46338b931a6a43dc27080ed1a85007e344872102e21c5c0e7841b03da07fc27080a3003e34b4c048d290cd6213c324988303e23012051c41b0e2e193c0de8c990cd6028c0f88be2837b0244087965d02ae43dc32780910836602442781bd102e112c1da9249275630ea0ffc41b0e2e344c6c0864f0cd6028c61081f1870a19ec14f41ed88362dac4a88ba9171e2f34376810f30120f5c335884f109a0d544108875101e143428784770ab645044d2849b043a4f120e7c717015e31c46828b9f1a7e357c87b84170146356460a92490bea5cac85b862c82e32ed46428d1f1ae2066c9e180eda49201441da81e30b5e3f7a02dc7310e66151c0b7872102e203b402d9539039e07b469e84e518da34040de810f012230448b7965c83db198c15681ed25fe315cbca810f1ec6055c79e857d2c423ac20efc1cf03be34f46368d0121ee355a0efc663055a07b497f8c5703be33f20f6ceed19ed073e5cd8b8125fe2e4202dc54702de017c077859f03da073c0f88c811a36043c37e8091149630a412984812aee366c1eb91a12916026c02d83af1d4107c60b7854701de07b40e7859f055a0b6c62d810f1ec63cf42bd857d2c420aeca458f5b1d62094c240805b075e06a451141ed8cde2ec45c284151e3e4aa2077c0ef039e07b46ca8c8121ee346a0f6c2ad05b6345c62d81dfb1ee043c91c8f3c839f35b4683915d22664aa2077cbb116c62e1444d8ba109321bb4087846680bf319c5c98d4500be34d408782ad1e7a588475340ed8e4205c407680ef0312073c0ef84e1003e02440f6936d2cba06f40ab93ab1889007e2708c6330122134407801f1fbd07b6156915d063e204411f91ad2ca1077e19e8d84839f2e3c5e89809109e205c49b801f876a007a0c4d3af067a13840c49809109e57f492387d51a52318c509861d26d634b4b538c0483132f1c5b58b8f1136043c24c846681df31c46828b9f1a7e0244ba480ee81db2ed46a48c851b4628fc68f8d7103360ab404886ed021e11348ae93c3063e30b440a881b0c32090c1239577101e45143d787d91b3e3f7c0c482652282595c1db80ed0ebd02868fd80a0837338a4b958823291505c609094cf074203d20b7c55902dd00de03c8025123200da047d1390c4e52ca01bc007004a01e42ae8381006e023c01b81b9039e06e401b82bb0e4215740b891a101360e04832910b1ef506e6390855d02e2468404d83810372048479441cf831e073c0e882d91b260e042ae86ef29de522c2db833b104e4d7c1a481de83372ed46428d1f033635c20e1d25d201d05ce4bb8b8a82e305c432d8547096a261c1ed964682e319fc32d8547096a46648889523284905be2a198d880f301bcae280788147193c2cd82410cda028a047c25322921a1c49c82bb09021f34103820d2c0a023a037c035000e01e40378024826f024468f408f948222a2037c38105a61c848ef93fb24521bcc2ae8a6b26e201bc11884111cbe498201ac08f000e01e4012813702de0e0416c81ff31fe5dcc0ab803502e105be003802500f2023c344816e826f157454a81731b8e04dc0e14173aee61a240aa417198865e5c6d0416faee615741b982bb254a3fda053c517150d023e0038079004a05cc0b88007004a05bc0479773014d023e0129773011d05be003807902de00920f0c38503fd05be33f96a51b9a05ba0e1c55d097e19e429a91e71422154409097bf06e63e9c0e88f4322ee083c2978f8c82e3001c012807902e205ce2ae84bf0cf214d4508812106e63e9c7a491751f2241140ba855082e35dcc0aa416f8cfe5a9429e855d07020b648ef820b27e219fcb52855d07020b642db91df041615447b0415586e60aecaff8ff8826f05d41b98df0814f05044d1838105b248a46e686fd18520decc1f8d6c811f009437e86630702001c0ff863f0282023c5ed86e72629023e331837b2e6260fc3738c72810b540c0124079800e) (q (ReplayFast.packedGroup 6 0x71c1108d868103007c01a8081011e071c0678141105231ca067c6fd003e00d4040808f19061394988885727164c72047c01f2e72007c01a808106da023c04bc563208d023e37e81c7011e20a4625882b18c9023e6298a3118f5020600f8035038e15ac1b9808f0102153c09b8faf08e24e8c76881c71f5e399c7349043033a064c0cc8ef91f1a3db48bb90231e8604ac0988133023a404caae903c811f007c1b98035038e15ac040808f012e4cfc45787650f5a15d424a808da33644e40ab86270c6e061c0468290812f007c01a81c704420dcc040808f233642e40ab8d6f2f2e307a048c54d026d023e047933f114a428c84f91dd30f2212437386fd262e062c9ac8cd50fbe2faa047c1c7011e1a2421c86fd012211c421284b7019e3d341c580f707a643ecb80808d012e0de466b8b7d1092139433485d1262256ec0fd87cf0c365d1430490e0812f195472e8fab1cb64cdc04b40918ad615a4083838b204e0de4048408f838e15ac8238fb3011e066c0cf819d0332064c238826f20563bf47b88f910dfa0de403b80eb19ae2df467880a909ca0ab43c293110f321ff44f6839e8103007c1b98080826f15a482140cf8dfa071c0c4885109ca26fc5fa89bb262219c41bd8f190ffa215c9dd839d06660cc498e80cf0a2212ba083c6fd03122144048c1f11979023e2b49046810300d40e38fb30a3a15aca768f49020e41147d990472aa606640cf819d1f223dc48158efd2a0a0de403b816b0f2d007e040801f011e0012040c1370102090c2b581710122241c2a5805d19321bfc64281b918e24ca47fa42438d8e05c20c2c0532779043e2b5854a810302440b886c70ad6241c2a58091026e05c4363805d0dde071c2b581b90ad2090c087890f10721ebc040818484874f0c0578d711a7e360420d851f07024354103c1cf1099056ec1d90fd112504de0b88091040e05c40ad8091038e04dcafd895f0dfa090c1bd8bd917b6607c5eb42438dfa4cb463988c918c9056e048817102b6081e2b586c706bd028e2b1842f290e19e41d980a30db20d6c31c415b826e071c0b880910ad61bbc483805d12be15142b48fc529da3d8c08783811d2e41541bd8c071836435495481cf117104de0e381710122194c2b58e293086056c1c2867b04ca15a43e2843f026e3f148ef912282e3057404841378ca648744834091838e024409b8c9d05b632140b8820f18c628846388265040e2f8a09bc091026e0c7a103c2a92342081a107c4a51d3104de09b809102e2071c8d095ff040f0aec8078fa5032653b4aa283ba826f024416d8171038e081c09b82212756055ca6e91ad10ae0a7c2ba41379a3e12940e3857510b21e9c9d581372d35081e04882db02e20994121409185b6024437e8207190213949888857263a142c63c420785b602440b882512f2222f43b2820f263a142c28492eb02ae071c45f8767117620b4c1a8206841f071c5ed837b041d094616d809104a205c2132c65b13190946bc888bb105a198c9d5815725d62d8c15686432fa61a6462d84a10cb62634633420b855a190c12840a1894a0942048c2db02e2071c37e822104160d1c132815701220284bca979718024e1c75b40a19852346c5258bb08123055c37e838501221394bca88770cd2213405082b28123055c0e3856b1472346cafa8bb10122425c77287a50ad2428c4a491dd056509960e382210dfa0cf4132434785b605c432d834702ae35b4bca866f30f6263469e41a786f6069c852939c868f1bf416d8171038e35b419ec4e526221ff49d58c1d034e2e9a105c1c704420b6c4f2833d0416055c9758264841705c40e3820b27562fea19ed791117a1d944f281c704420b6c0b8865b067a055c97585750942305c4c68d34867b5e4445f8767117a1d9445d882d13ca071c11081710ae61424103d3ab0dde081c5a9431f838e08846c242db8d8e05c2165c6ff1bd10a7e2528d1284cb35b41058d0684a321742ba424f82c228d4a6e885910a615d43d78495030e0234b234243838e08846b88d85144234fa0e7c6dd09be0f5c37f91fb228a0b2a0b8c1c702e2073c1218c55190a31f499487e08487071c37e8243189a312c27282478a164c447934243838e21441bc820fa65a31ca0b8c6ef038e073c1078171046308846664171838e0b1c1108d7102e22ea2110c90f0a16216a107c6fd041e08846648cd5121e13845244221838e5e4445d88b9117a22fc416880f0eca1d9c487857316e21424103420f90a20de4107986313f222dcc678ba0841f1bf44288379176263443a2420b92fe5e42103c2ad23a6588c1cf41cf839e11c41b486ef0e7a158c0e38fb1274653b47698f4503023e3c0c7818d1df63dbc872953a839f071c0e7820b041e081c9548c9d14423212103c8bd040e1d949c9420f98920d1c638420b86d21bbc39e820b189231b46388b61141e315a105c1c7041632745b582db18c5082e2b592a9117a1d942ba909d21a6317a0e7c369038e15ac0e785691f6253b47a2810f041634d469f88511961082e0e38207255235c4510936c840f22dc45e91790eca60242ba84a11ad9073e1b486ef0e7a081c2b5820b1a7e358c77881ce8417071c2b5820b039e3c94996420b9a7a093c65842078416081c0e78d1317520b6c6c2420b838e4aa445c88bd101e1d94487909d0aea128468742078942) (ReplayFast.packedGroup 6 0xf5c20a85cc823b240c47883bd11c5000636680010e19012673a83b50c621884234859f1c4a38d457d8acb03d62a72000c1b9023a15ac024814b00fe39d47328e631bb600046ff411da53a18a42cf86210b4206248c495970d5e047496e41898ad638cc73a899f1d21060e18b829a82f300fc01c8dee829739d41f983f51cfd02be369804524260c6c52e40498d9a1c34024926f029501269b880af0ad6534403f8e75005e0ed42cf8e91108e38cc71e8e0707ea04e456788ef163201240f48770815f4dc4366870d299e18a431086af015d05de6c98368815f1b3438481f7322a01fc057819b025739d41da8847322e2a82057ce75076a18a42cf85a106da4ddc05788471c66394458d8b19163e0e54945411d9f7e3a4473e84fd1c3101fe08e807f025648dc0bb412b8256047487981188257047408c807f28f218a436d859f0c42168436686af003e04ac22a870a823b046408e814d02ee10340bc411d82ee060c08e80dd254e0cfa0c1c189030606246e581ab034a50f400f4189a4c605de00f8a6b023205dc0a6841102f301fc28d417782321c1c31486db0b3e18842d0801f13d60c2cc8394d10d5d052e17d837282570ce400f4119a6e2007a076c6310b4a168c0bc817680ff15ac310807f003e08a401240d9a43237b411e92dd250e134471d80311c2902362b5806e80ff01fc2b586290e9601ba03fc0d900fe02342bc80ed05a90236366870d011a052c0959371023104ae366870d03120236366807f0302036473a83b50db21884095811d1b9614b42bd808d0aa208a400f4189830218cc36d8e0106c501fe03f85791d2901fe31486210d9a1c2403f957d03365d84c8a407f80fe06240c041df8ab215420c4c6330db60d8c9b8837280ff03640c4807f2a021b3438481810c521884acb86af299a270a0dcd371299d066eabe809c831318a42cf85a10d9a1c242cb870d081e37b499897f725b906062b5802481db0474366953529fa1c3206cce75076a18c436c86cd0afa16042c1929d0e1a0c1411e814f01da060406c916d2a8e4e7c51698750f12387c7418e8b1c0639e46fa84ef08ea34d40b08cb083031604366870d0afa160c0c08e6681db15f473a83b50b060c142c086330db64e8c07681819c0249ac70f8de50302380a0c3cdeb322e226a0b8d04d0ada413a0b5c69f309504de07881b481eb1c8407a412ba9f2389a08ed4cb1c59043e8a692c903e6008c1e440c1843a4282001c0c10005041e33d82b5284104067d48f8b02fe3b32076c95306b9033e13a8ffd1fc209f477a408f8e425c1a046cfcf06ae188a040c5eb20c101e699592b2806b100426d401f803e5c5400f8081003e501c00f945d003e159c0e38079006a222c046808f05764e12046cbdf17b628845eb4079803e097c03c856b011a071c2a68fc2811b007ca03808d06da007c0c99374811b007ca038079006a007c2b38193033e49349ca808d20563e441bb816111163d0204bd03f09fa3dba047cb6916c228845b1408d98a231245108c4c806b007ca03801f111600d438e855f004e071c0478677249a3d5c1c481ab011a0db471380972a5e052c0a6897921361a9c95040978cee195438e91971be6115c22f95272a024714357860128960ae2047c01f0abe222c38e838f28fe18a4047825f032650249ba836d20563fe47c88391202a505c0a780d92a5e45d47a4408f803e157c01381c7011a0dcc7d9408d803e51fc314838f23fe222c01a8a1706d21bbc1c7856521aa4dd416c810109d6069401183a5064d00d600f8035010302140134035803e5c5401a801f021e102cc0b83892b9d00d600f80350f620db403c856b0aa615948214035806a01e42b5808109a6071c2a7808d011e0db481b81ed012d023e03c81c7006a020404680cf0ad6153c04740cf83be025e6a38d61041e340a046c0790ad6153c01a808109a6071c99f88a5115e46b43b2808d06da40dc7d79043032606740cc8573012e3e3477c8f6d0a261284255829c811b01e42b5854f0119025e0ff88a73012346a046c01f00f25b64a5481c703263f0a040c01f0cee5c2403c856b0a9e0f140f3801e806b571400fc01f006a071c040808d193e20a463e40918702477c9dc408d803e00d404b81c7011a15ac048854f0a92023e0678fc2811b007c01a81c7012e023c99f88af0eca15d424a87ad012215ac046801f06e5033e0c996d88123007c1b680350102025c0e3856b019e4cfc45787650ae615d4289809108e203b42a790431f5e06740c981991df23e347b680c3053903b600f80350102025c1b681c70442033c99f8091114a427c083811d06da071c2b580ed1f66547ca0482bd19e5041e00f80350102025c1b681c7019e4cfc4578765012215d40838572823b19542b5854d0462093c6b84107884a125445480b708e2144c1b68fb31dfa064c0cc80c3230902462b58090819f369467a81611f66411c0c98f90812f007cb9c801f06da025c00f8035011e4cfc4578765038e15d4455880f121e229484f88ad0faa0204067801f006a020499f81c71156203c4878107114e344a083c01f006a020499f88af0eca071c2ba856b1de23a94455880f121e34145018cbf173e09141fc84f30845033e24a80af1a7e3334250951f1b0a3084c28867b09f62ea411f85f5249201442dd864d0b7d023e040801f006a))) (q (ReplayFast.packedGroup 6 0x2cfc27683bd0b6a16520c3c71b0cae0f1a0bfc2a91fdd05e637a894e82d760dc0b54097812e40ca0b5c16b02f20234595817f16222c7c5a593711b9a2b6c1268aee82ff02340bc816b165615045a58049097e2d1c26084bb2176198c5808b1f092a293c38687110de2177459e869310aa46e20bcc04902fe133c268817926e2293c6e6871106da1a9c84d4179809205e40bfc16b009215ac0bf8541096a01bc5948b15165a2c1c31f86e5293505fe024808d037215440bf8aff163a1bf40c388ad114a21d4851974b2552066c5618b0f0bba2654c4483d3167622042f58b4082ff087424a937102fe22b441697d10bba1c4438494cf0de25bf46e6822f06da5ca2127cb2706fe2aea0dcc08d0e2605ac024857b092a2c0c5968b4916421b9414889dd11562b1c0dc838b15e22c8427082212cae4dc45a2965906da55dcb7e972883730e14172416b809214740bc824f02d62d2c0248b470cc614740dc9539096a2c420b5c51d009205ac0bcc4c90aa105ae127851d0092154425a835d02f25f9c0b5435d96422d247208b1282d761945824001800205aa07ac00101e9023e000808e81070004041435780021fc21aac0012aa10d260009346868f000499142e180020b82143c001050d0cfe000835681ff000407f433d8002599a17bc00105ed0cce0008ea8866300043c8432780025bda18fc0012e550c5e000962e810f0004043431380024422188c0012b150c1e000897a860b0004a93428980020a2217fc00105fd0bd600082f48603000418842f98002447207ec00101f90b6e00085a885ab0004a1642bd8002202214dc001224909d6000863884a318fcbe8424f8092093c26284cb05ba007a127c51d0aa10126024854104a209d4595824f0a822c54596829b15ca4d94452829fa146427cc3c429ba6ca2294851982f039620949548b0684eb093c1288275053507a619c81e8853716545a5855d2a722c4213ac25104ea619486e9245160909d612882750b290a461868b4884eb2c842ae8b13137a1934557426d937a2c4a128c08d049f157c2ca42438caa1aca118c37b06f22aca117cb1d0a4e2b8a110c2c726e22b7210ec63f0c962bfa107d3ab0395061e9be818683ff189c31786a883ef156c61341f18c9a192c54e41ed8e4e0dac3738ad483d30b4419441df890a22a2042c56b010a01ba0dccb2b1dda2c020cdd6c315b217146e68aec831300041804187a87e2bfa0c1c00121a905fe18693fd0dca2b3a0bcc6630cde2c3a0bbc6d10e1905365598ab10b8a2b120a5c27f15c1028e39080a2817b05fc9f34093817a024a095c0392095047632a8934818f00a406340ed897221aa06cc60f0c1902c637f88c8815f342c9458d0c80ff14b4553407d81c61034543404983be1652000c0af000201242c5807c809302c473a83b5060a012402080af221a01fc0a588fd11d2238c24b8e82816302c400090f3015d02c6057804900ae000403f86290c4239543579147122102be02480470086000403f8e75076a385403e857d0b060c14057407d809206140004049823a000403e90f3009101f642280010092038403e4049823a02c406c80010b0e03b403f86db0b3e1694a028ef703ea0c1c02440ed8002390c38386290c421aa49f1800100fe167c2d28ef703ea03b206cc6cd0e1a036408ec0b11ccd036606c86cd0e120004184875481b300042be8e968163000405890f3023902c6366812b0e1604ac08e80d9029a00040a5940528f202c20a6c0d90002161c72a9405016104ae08e80010c52167c31085a112621abcc83812b1d29052e00085811d2504ae00085871ded04769b8817681db39d41da859f1bd62cea000c0011cd902be73a859f0239000674a80010d9a02bc0a68e0102f2146c208870a815f1b3405780ed030637b438540ed81da1b34057870a81db000405786db030e0c2c09581831cea0ed431886212b2e11a40bc836931c2052c076854a830f18a42cf86210b42534411b86af320d04ae03f80af0002060c2d085a319ba04ac73a8e331d0e38f47038e211cb2087c840826c830739ec057c00102a602bc2c2840d0a3502c673a83b50b3e061a057c0af00021c1c06c807f1cea0ed431486310b3e18842d085a50b461aa40bc80b119ba060c59c8b3b1c6e4f8cb0a92132b2e566423497c31d0d060e73a92531c7905e600085791d2d02be00080af0b0a040e206886881631c1c06c807f020502be2d085a30002337438386290c421aa406c807f1cea0ed42cf80b12b8e02bc71b8deb1671040e73a83b50b3e37ac59740b180021c1c31486210d5201fc36c86d30b42169436693e31682244471b831b045e58540c180b1020504ae0bc92131c7d0006422950b0001036636c86d30b3e1b3411a82f90625000674a80d900021b3438485a50b3e564c6f682df00fe04aa000ce950c421b34000873701b2498c03f85a50d9a26843848ded02550006000855308720364931924b1cea389c7328dff1c3a376c277877c829714b473a83b50c6218842a58fcf28964a9a06cd4d7000201fc73a83b5108e2c5a000c845000203642cf86210b421b3438492190296605c6f692dd028a0d041b992871c76398473284fd1c1d03662cf86210b421b342bd80d90e11052e24a807f0b3e18842d086cd0e1248642ee8ded047a4b7494384c91792242c47488e30dfe) (q (ReplayFast.packedGroup 6 0x48541ea8597025616542a080178e0601540298015002e17fc30084eb0602060c03f97a287ab0f1c8e88045002e010c05385f50bba1324121957d0e0e53141949893058a0b6494d8085079f2454485890311e223a43718070878f029cabe84c9041218041e280490e02036cbfb85f5242a1c1c1e3961f125a0d1c0c1836921350f1e053957d0992082430083c501b65fdc33b867b24d2150405c808504f101260248596878b55f452b8a470091082605385ff0c02263c00995448257010c022938c814f1324bd7862d025608241e384c90c5a04ac10497af078a036c32a86a90cf6029c36882b92c6e5c8cc858872879b036c87c40a78e12029c38543c780aa015c02c8ddc878b5ebc264862d025608242cb85190a2e0f1402b8ddc878b5ebc264812b0b2e145c31682090caa119406d8a470466567c1e6801d25550efe48e88f130ca23da095c3bf099204aa1dfc5870af2602c26482430f2a4714abe856b077e02e4022806f0b96242a1dfd80b099247142a0957d0ad61954354867b00de09e60048b4b16222cac9e7827882575ebc32a86a90cf604acabe80488257641496140738d0a1d3201cc07300720314014812b0f6d0eee23e93c6876f009c58b43b385a65cf21d5c331222d0ea6507821e874b29ac9b393710bfe50e21d0c24b0d8a1ae435e87e90f750e7e1b3801e843f198c3218245121a0ab4437894b07321a641ce821f07f604ec2e9437fa66a52ec119974486d74b9c98d83c686c70b8c00f429fa49225b494c83ab2ca5072e07a858e829b15a482a413f9c9a03d206ec3811439017e168937114d6477c02f40718b361bfc301855a801300245628071114a4762038cab306ae0a7c563400986ba2aec5598357158e0de40a68abd0d6e234446681cb05c61bf43a288b9116e22fc40791fb218e1d9c1b18ab50a8a10a432d9447068a1b2416682cf027e2ae48ce8c950a16552409284f70f360ed41d1846508da002406e807122050d8e1ab8ac70dfa2acc1bc87451172203c54b9447141e193c561974f156e19e40a68abd11a6331c55c92cd157d072e1ae8abb06ae2b1c0e58ab30dde2a5c1b4873d296a2ad45078ac286bb2acc1ab8ac706f2053455e8929108620dc35b84e50dfa1d1445b889525ea2ae21abd71528ba053455e8ab915762b0c28595c5156e096e250883e829b12a47ea8ab30d6e60dc56386fd029a5eac1bc97310de61b2c56183571576156412d8ac10672391212dc4a915660de435b87252322182c32588b7156a431c12d435789520d5c4518ac686af1b0c16286c909521adc2af838f2b8a507c9268ab715822b0c07c830c866718fc84a42e5838e0e743ff87fd218e428c9e6417397865be40b9849717360a8c608424d833e0932117c22f0523067c00f824d833250f2117c2912bea08bc1789196845f0934a5a822f0a9d0a46148822f05c90a4612694b5003e153c14842e5803e0a4693f8dce849b007c2af818105560232117c71f0a520d1c00f42218dfa458c272913083f34ec47bd41ed8af203d20c3d4c1091619fc66e415581ee02dc9e940b98e4602e407a8085306e15e40c3943b0702154406481ed0396199c15481f116421b948ac85dd14d605520f8c37b20a907b616c8723010a60dc9d588251412055c3ca83bf287e41c445294d3235a428c9ab91631659061e07a85790e460dbc82340c996922c74c328b28817303242f68675113a02e2064d2150e4615ac07a85790b0a145c28c808504420ad40c3819b0f2a02e421c82f903da46841c092ab0192086447993fa81931c8c1b98efb1da640e4064903283db0dbc77d90391f6240cc7a283ed08ea04d43dc40b981ea15e439181f901ea145c11085190af21c8c04291bb0171061e06a8f65311a061c0d68a4f22a902e615a92150e460dbc1ab81ed2492014405c965283db07c439181ed11da2294c18814c844303d42bc8585043b500c35841f9a87615420dcd3fb11e64d6a0cdc6792195061e06a8f65311a293c7a8416b965a2c4c7fa8b448233126449b94570d2d03d6c1b80f3815605ac2a3854301ea04645968b15030e2b940798b0726e20934568418781e60aac5518ad1160e2c5457b86ef00ba3c8c94c8b270e12435c0fc8b2507ae50541de81eb1fa504660b580f50ad6007c155800481eb02ac0b5854302322cb458a80f515ca4dc49278ad081eb150c59482d90a862a8c3318b150a8e2bdc38d86ef0e124dc42ee8333055a58a40c38b2481b342ccb5040abb06e05ac055874901b103ce25f924481b303cc055811902d6151c9b8819b01b22b7c9278aca81b303d437692ff15da1bf41bc82c701b1066e58e899315e903ce0b5854702322c0c5a48641164202ac57886ef04424dc456e819b0e121c342f585fb168a293c33092df1626166c38b86ff0c2e03ca07ad2ff15b102ae08c816b0a8e150c07a81b907020b6415586530dde4a6412a91df0dfa137c38484cd0bba4b7c411831f1faa02ac5658a9d21b62bea055c0ab24e906e6155854716061bbc94c819a81b3138c06c92d281eb04640b585470a861bbc48c825509be03d438485dd2c9a061c0dc8afb16062a74565936b0dfa4c4443141b982d6150c0c386ef0e12177408c819b043a49d4427882d25e206e210ed275109e20b40dc84ed1676474c44d41b9963a474c550419b882e1c242ee8b21178e) (ReplayFast.packedGroup 6 0x2f6201851a815301a477a81af201d01a605480691f0e00e40d080691f0e02f480680a9053e403c296810301d23f1c765410380d23e1c0d5900d0a5a048c05e809f006a0a7c238856923fe1e5483390070206459a05ec0691f0e403c0d580391f4a44540348f870072403405e9007201e06ac0d28f690a5a02a414f90652a523cf49d0981508b2152a074c30127cd02f601c8fa520120a7c2b68006815300e47d2829f014b071c013407781761e82034c0a500ee01a40548ff280d3029417180691ed203ac01c8077065e426c18182230669029614f80391f4a02940348f6902ae027c0db801f025e02fc1c7804d053a1e5c238879f0ad214744c040a580ee055c04f8039026d01de03b8f6900d301a405280391ffa419413e831b1fc102960d8900e80ef3cf407480391f4a04d40ab916b00d201dc05f80bd0f0a1e84052816702d204c43cb878f284648d4b4c4131807201347d240bd80723e9405dc799009901a601c8fa513221e143cc8069009a3da2054c2fb1ff101a6034803901520c6c83240a9864601a604f806907160a52034cfe100723e944c887850f8e26647e6800902ae00e47d2801f1f420c0c7fc404d825e4f2a01cc3bf1ed2403c0c9819d033e3e1c77a8ffd01d600e47f0829504fa01343c287990f8e27b4a8289991fe63cf47e682fd00cb007c004404d877e3da4807819d03263e1c0cf8ffd00723f84026900902a23bd413e829500ee00d414f950d12fa02a405d8f1b1d9611c472490072006103426d83d7215e0a2c4b4404d9dea09f409984fd2796400c3ce879b0f961e1ca86804d1e36080480385c72b4d00e603480390262402201cc06900720efc7b4900f03263e1c075819d026613f48018213024a0f943cd878700c901a601c826f077e3da480781931f0e03ac0ce8ef500d2402409984fd200610048038f1b2aa901a6033829f24f100e6807819d1dea064c7c380350072402405e82150b8e04c42068409080601a2098c29f123d02f601c9009077e3da480781931f0e03ac0ce8ef500760a7c01181d503b63f34016821119ba400c48f8077081a1024803900127d20e8c9654069a006401c80083a307b100e680781931f0e0efc7b480eb0266555c1df8f6909fa400c099900f03263e1c0ce8ef5006a0a7c729878700ca0c24075819f007208544f981250f2e1e7c1ef8569075e14747ec801f1301019677a847108fa4f2478d90068073008c10883e2806b0a7c032806903a608dc01a8f870356403a01ac131006a00e405e845b201902f614f81fc806b0f541978035078a4194027c1b3201d00d60988ef5061e3b2c01c8439009e0f5410b806500da0a7c09d80bd0ef2174c238849d200e00d432a88c107c900e602783d500ca01b414f81ad1dea0f1401c84d508fa403a01ccfa50276055c10b8065200e09e404e8fa51d9629b401c427987e60c7a0d6c06900ca0a7c0d681d31f4906b6027829f01ae401c9cf8ecb042e403c0d78f6904f25492027c04f02630f147d2404f82623e1c027900307aa0cbc10b806900ca015c03681c1078e3b2c94783db1dea0fa480383ed2a4a06b47b443e980da015c0328069042e0f54801804f02623e1c1e38ecb251e0f6c77a829f2b1a403a1edc0c5005204ec14f83e9200e13541ed84712ab240421f4c3ed00710f6e14f8e7309b90f1e806829f24c607f680380070ada07f2098c3c702623e921e3d00f0356070411bc3d5065e41920d6c1ad20c9013e806804f1f4a0efc7b49003053e13f40fed41b201104c60c9900e809f013c7658439200600fc1ea821700d20a7c09d80c50262401c22c900107d624f42e98f8727de506cc0a4131a00600fc1f685d3284e3e1c3c081312a76075e1e38ef482630f1c833404f8872400c01f83d5042e116c22f900720020fcc01781311f4a04ec06681d7009e1d747e6847120ce1ef411b822b01a23f841f4826f040104c680183d5077e3da409883db009e07f478d43dba0ce07f60ce900e83af400c1d1802f07e600fc1ea821700d20194036813b019a1dac3ae87c30f7a5b048088f111fc2075c027847120ce034413781fc809f00fc1f9802f042e24f4034806d053e013c28d985683fb085c0fe43d59fe6019402b806d149d0f3e7c383c78352403a1e2c29f1ded0efe0cc900e860310e42a5429f853e4032113c22721410a7e14f83bf2011068e012806f2f36007a0d0cf6903460684832429f86023da40218509053e03d2180c301201240341dfc579201d0c06180900d0a1203d402382428243052409086f301f90c7eaa190008603403414fc57d201d068618c831b03423ff47f08ef5052a09f4004427987da0fcc80184872001090e27e9002815b12f405642098ca60c7a0f2c37914dd04ae37e88992caa227a053c67b17920ad4357406380a21bc400b9215053e3c8c98240498caa19e493483052555005e05385ff0c0217d426482430caa55f409580170412263c1e280490a7e018c042896f017215e408381e504f1082609580a70bfe17d426486552afa46ec10480490afa47c2104c6770256029c2fa8e4d12dd005e09580a70bfe17d42648655002e47c4abe85410afa46ec04283bf1229005e05384c92afa485429f9475010a4a5410487070b2e005c2ca4209a3a2011402180a70bea177426482432afa0ca416283ce82570f1c10480a70992))))) (q (q (q (ReplayFast.packedGroup 6 0x6b4008836e82a300440a881d30ad6001458a41d3876e05446b8801119822c540e3801f1742074c683854b141e241c6b641d3974205446b8801119820de40e98d6d00ba35ac37d8803034e0a8460b867b07160b448ef822283a7054419a8d7082a3222c0a841ad835a35bc11f8738835b004466081ad03a62e84a3a8d711f120d6c94641d39ada00446608a0714162e8495b8d7103a609fc60b41d3ad2606b61828d6d03a606b46b841d383a622dc0088cc10e460de41898fd72322305c3ef8d6a83a7004466090c70ec21c9c6b481d31ae20de47fd8ba0860b0c142278886860b0edc1828011198218fc1bc83271ae10c165058a070022330413f976b182d08fe0088cc1064635c411f83051ade151c6838ba1141e0e62182c0b90b0e4dc4182423f864635c44928d6d076e004466083792ed6305c1548663002233041bc922d073a200c40093e51ad620b411f860b049647ac60b43358cc600446608379048a0ab49f2922d07390c8e19181ac864f2e8415681d5066906b61db81ad1ade0c9c0e98d690e4e2e840e98d690022330450584f3074a31ca193c0111982281c5058d6d04fe222c60b41ada96a285c6b68d0717420ab425281ad1ff2388c81d4323ad260546a2e832280232c540a88c17070e0044a5a81031ad900460a88c1717420a8c6b78ba10c9a054460b8241003e0b4c1c38721064e078c00891d6873352d46b64387962a007c1c38d7102a2305c1b38d6f1742468c0e3806e870f05440f38322866b571469a430f81b203a20a8c30f1ae20e1c58a83352b8a34d45d0924d010a35b41db81c702a10c3e58a801f1f020d9c5d08d6f061e1bf415f435b861e305a19ad5f106090c8e6b68103182d0c7e35e86b528c10c4e6b7864d17410c3e334866f1ad603dc69a4305803e2c52180d3f900110bf6338987682770d9c87a4013802604ea0f6c01303d9072e00981ca814f004c05340dd80260372083c013020d02ae00980aa81e7004c079413f802604fa05cc013017103d600980f480fb004c03e42dd80260b72170c01311650ad600990e68123004c04840998026026214fc013131d09e600984cc84c7004c263424380260b8211bc0130569088e009920e842f004c50e420b8026331a101c0130b7107f600987da83d3004c73941d7802638aa0e9c0130ed907060098490830b004c43f417b80262f22046c013151502260098a8680ff004ca9040618026022202cc01314c9015e0098a4e80ab004c43e405380260d6c189404d8a2607242b940478abe023200ac38900c1004e0098015003d0116331918c8087424c3a04041aa3a22148e9401380260e2c004838f123a010446e805500a6011c022804300ae016402689111fb6242c37d817b06520b4403f417b80260e3c48e8047009a24447ed890b0df60e2c004804111ba0154029805700b20ce403fc26311b1013602088dd00260e2c004824b071e24743388375008a010c15493e507320cbc19482c50dfa4f6a020c38100250056022804303d1004e00a8013030a0154029805700b201fc96b97a2802b010448a8185008650f42054013830a010448a805500a60054009960703a64d8c0bd854303822444c0b804d1712234a0e0c041122a0154029960703a600540c2801326c6080c0bd4185808224543778827030501060c289110082013400440418082055c0e088dd02ea23dc0c289110c7e01143e688e9137a23c20e0c1fd2ece2472020c1fd123a061448886630c7e01140208043038223741bc8fd711a60e2cb358295065e28aa0e0c1fd123a0e049d597a300120704111418583ae06140fe891d042e0104021820b036e581c485815706ea1bec334885f22a223dc45b8175218e1d8445088dc8447468c46541d7808e010410b926511d2011402181d711ba0e0416c832c83af07f448e81d71195085e0fe891d042e15742ac88e911ee005c8be88e2842f088c10b88e8844707f448e820b1216477445b91d10ac6238cc7188f6842f23f40fe891d0416242c8ee88b923f61bec1eb8c9511e1082e02380450cea176a0fec1fd122251d402a805303a6085c105838f2f45085e0fe91bb1221082e0fe8911035649320fec04d1116234a026c68900a6015c13782a90099075e337928c83ab1994bea41ad81f64d820d4c2bb2bfe002a0d0c2a31555067e154800882e3177c3d94169838e4694a1f41538aae600429d41518942199410540a18c82199c15480a0827715f42bc80f2826f1fd445d93cc8267198c32182ad048a54744868885085904c60b88fb681170c140454103855203a615d800a81af07ec44c40bb8ca617d494c92e710d248ba054c66306f20ea48b84069871a1812027d2a500150136160800a807300f496c403581761dea005c0691dea0f3c0348ef5009e401c01c8fa5006a3b2c0269223001640240548f69053e1e4c21c80d70485013e01a804d2446002c80480a91ed201a477a80391f4a013c83d84fd201e121c801404f80d2075a026c79700723e940548f6900d23bd402683ce801700e47d280a91ed204bc0348ef5201e06a47c380eb00161e5c092400b9ca60cc43cf878f244602a47b480691dea00e47d2800b200e403c0d48f8701d6142479e916b284610c437680351d9601d44cb892b240a05a201ac0692a463bd2005c03900d23bd401a800b02a64194034804f1de9) (ReplayFast.packedGroup 6 0x145c19d810e8447198cbca8b2a84135e4445d88b70faa21d441690c701d2083c10385dd27f2088c10480a8844717745778ae9086a43d2107c663293a1ff2103c643055a0c7475d4201b05e00220f5cfd927f2424407b83af2ba5076699395c72c6e19ec041410b967e042c59641d58d12040c004419591160d5a0b2c379048a5d6208ec0f7001103ce2c480f2821b04741b4410b803e04340b2810b114a05743938b4a821705945788add03aa042c086801709c6169c28e91ad213e4824a8f8b1300125e240ae854c82cb007c0b28b4b0c8a075456e810d0b4e2f1c08581d90c5e2abc0ca89d70b5907665a5872109c60c44a578b12832b059428e854d003e05945a58645021a075408585a712c609b20b2c01f021a0754085805d168a04745898e7104aa0e04103411d84ca0472086c1a9021a0c0400f8b49168a5844557410d8216065432d810d131a094c38d868104ea109caea410d82ca04320cac1652ee604320b2c01f15ba2d245578769032a584400485dd2cd1043600f8af082170c8c18086eb0b4e166438b820f09f6138c19389e713c62e3c657864903d60b1c12289d50446059494b988704d6089408582dd012a04343bd82ef12ae1f1c3f387e302c6491c84f878b0b66513c1dc87590ee609cc1004165858e07ac2ee86eb0fa61f543f288ad05d60cbc862922f1a65042e4ea8245058e07ac32484e30dd61dbc3ae877b0f7a0cd4085834104d61f4c3e7880b136e427c1a581650ed208042d981d907721d4a100c5c904010d064ea82dd01290cd612282c703d6192437589571de6059404a422389c60ff41fb822285bb01d421082dc864f169c10784fb06020c9c00f8aae864f07ac675420f8602007c5908b03155e07ac6e4899b10da055c3ec95db041d0c8e0ea88d7003e2c0a180c01f15b90b762718245058e570c1a54209b08e24220d6c2a3155d0546058939b035a0b7410480b106ce3e0460e837b02a2055c51242dd855602c2104c0b106ce52d405881ad060236120e2c3110a9502c60d682dd0162005c057805d0646054400f8aa11636193c2cd866909ca49d4427844504823f5410484812c060952058c90700ba0c8c0a8854b003e2c6c8ee88b722f207141ae895f06f602c458241c5841207142099338864707540d681e705bb007c58e41ad80b6462c182405b80b61a249d581ac80b7054402d813b8cc6630a02dc1d50276016c16e8d7c86030e24bcd405b8d12016c8c581ac80b7016c5d4830101d10c4e07893668603016c48981d5803e2c8202dc05b0626177cbc888bd0eca22ec3ea85dd0c7a0c8c0ea836715422b3c58d95db0601075685c81d506f62ae20eac82d02fe07540048aa116362c1412083d08647177400f96d726390c4e31e8313063b272444243138cc6515434a97e3015e196c0bf82ad131a2e4202dc3b702a255f40578417060a4eac0ab805a860b1a240d642dd8cc60544bcd939b06ea055c4e542d7838e2bb2147c57d03d901ae16e806b04f1092e0e3964e800b0a3c5fb800517da0b5c5f99791117a1d9400481c704950b5e0028bed00120b5c5fa81c7051e2fdc02e884923ba22f43b2824b849615ca16bc28f17ee00145f6818b17e60c1416b8be8860b21945a642d78dfa22ac45291fb214632548ee83d305ad03a634482ad01d10016147856b000a0022147c28f2b8a2f9a147c30517da51d45f4828f114a46b4b8a8e7117d50a3e5f9828f17aa03ec9b8428f860a2fb45f980fb2e2a2fac20d86ed27fa2fd4abe825f27062f9407a85dd09324ba41478bee860b5c545f58be91ce246b442b945d17e612842ba81c706ad092e2858be884930e54005423f8d1620d44d242238dd25a2c278421fa3f60b2a0e9cde1252101ee03d824b04921e8a0d6c17f01d105a655088ef01522b8a057c17903a602bc68880411946244c0d6404182f2087c0208d12815f06b457a821f1a2602bc651872302f2050400883b317f60aa41bd816900dd087e445817903a71a240818bfa82f3343ca2e817903a62fec689821f1a1a19b437d837b1a22454445b876110ca2e0a10fcd0f03a62fec689837b296a087c62c836719462e0c57a82a305ca001210fc2e30359074e0d682231946074c68880af043d074e0e98d0f0716241c2a1805e84470ecc0e9c22303a6088c0088d0f0556050468842238022328c4458d1306f24d1457a421f9116344a0e9d18b1a2505e668781791a2651d402e8d111fb6550c9248d0b03a6328c10f8c590c8a27349a184f31705087e7ed85ed0de63de4385941b21820d0472441d382f2079c68941798fbe2fec14581fb0dfa22645c140af86f2074c45b91911a1a02bc68781790446342a057c37903a622dc8c88d0d110e02bc331863f2ab61fbc2398bfa83a70de4863876103a501060578b830cc60102057c379139a08fc68686fb015e343c8a988bb116e22fc3ea882d218e1d9c10f40af970605e468580af0bba0de4535831d18b108fe2ee823f1eb229ac62c421f843e2e0a11fd3f917f502be37781791a160de468880af044719147eb87df17f505e60bc88b706f24644adb8d0c82f30de4863876102f234440e9cffb170505e60bc8d0d06f2464445b90c715ea0de44e681d31a1e198c5c182450fae474ca8e93e50f9e087a0e9c37903a600444a28b8283a7241c2a180ba835b007c57a401182a2)) (q (ReplayFast.packedGroup 6 0x861049041208e00bc7b88e6f000e4a8427e903508fa10041ef81890e1a0084379811e808f411ca7e81ab1789009e823802729d203440f697c5008d034601394e90de6411c82280c5aaa614b4746402784120a648229263208a03d4950802680c30334030903a817f4bf487d90a9264252f4a9540bd818a074c76a4061818a02fc0308ed51dfa12d49cf40619cde032c06280bf1ff23b5477e939f01a2114422e82888073498c8ba402fa08e06647d98207039a15ac05e90412542411409f81b1034a0c647c8902b035e051409e8efd072a3fe40718061205e4124017820f2a1a1e1401c814a817b06bc0d28f911f66081c77e80bd206a08247a4802b026a06c418c902b072a3fe403e903b07da4fa43c287070636412401c8fe2817b051c0e6856b017907367d981e10362069418c8f91205606bc77e81cd026a3d2419c90d8839b0734107c27d029508267378330840f02fc0d78efc836306c45e241e181e20694348413f87ea0ff41f7813f205e412481a904708b20f2c23e83bb118617a426941d781d600ec066943083a702fca918efc833b08cc7c195ad1efe19ec16a4171833a3bf20a9d53b1df9052e18d8fe2827f0fbc1fa9035074e40ba063c1dd05bd00f601e8261018d038e11c840701c600c208cc69d058503a61548d4e8157071c1bc93ba80b70bf43fc9784802703a408c9791027e028402d88b722f21d848c780131ce22caa009c8bd0eca22dc3b088bb105a208409f80e90142016c20a86650156190421c86890d26463c2ee908d307611dc5a1800707a6004c2ac85d90422075a09fc0a100b62c7cbc888bb105a04fc669800882330284055811900b504fe02d84150cca02ac45d88b7104220b43b0847704a2463c1e985dd027d04663328b4b16421b94abf8aae8027052c00940e9887202840a98553051e4af4004874b0c3e03a42c480fb0156016c0e993190e3a10540f08b43055204640b88b3c8233199432086f125ce1c2438680fd0bba015479b811909de40120f0c4390142054c2a9828f257a002402d81d30dca16c20e9d2bd0609054e0508153163e1c7402d80ab01f6199432084390d1241dcbf282f92e820ed4b7e95850de22064384888f292d054e02d8665015619040a9918f115a205c41689370d260ed42ee871d01f61c440c4974082a7074c07d81e1162a155cc4c8153032216420f0c1d300b61904a81969315c60e8400441d380b602ac21c868909a6074c0f08dd10021078647788eb2e261ec4004827f15c5074e38984150cca19048c786e51d0222b44528817105a20cc8d684490d3209747388aa30b625c4c1ab4195808a2a82087d3f915ad028605086ef021e1cd209fd30729a5028605584390d1204fc0a580a10027004c83c40a1800e04fc087805b082a199405586410142065402297911176205c41081d30891065633281951032223c4ef8aae832b1904ac281e1032a2cfa0f0c6412b0a0ed400392c901021774c768b44814304fc02d80ab0c82334c44388851026428cac29791076a065459f80a1259106561de8b208143016c09f8cd3110a428cbc8800701421a2421c814b01560784744819483c316642cd8b3f0bd6623a0cac13f00b6334c44290a32f221904b558241155d04fe02d86650156190421c868904be03a4269800701f64e0c9b08e891d0a177419797e3110a2244445881d0ece002494887470855043e30f80ab08721a240878733032a097c09f84d3207506560878733015610e4344903b0297134c78280f2821f052c08786890872078432b861f00b610540558641040e15fc77596fd032a01141568b3f16420ef47ff42078296078437786570c3e016c20a8665015619040ca8045055a2cfc38485dd0d2e222440591b9164106563328aaf2f2222ec410882d08ee5f441e9819483c3187c2af874a832b17742ea8aa882d32cfc9718b2082bf2a8c0228b2c829710e434484d3021f02ac83b40e981f603d202dc68900b609bc081405b80b60654589405982ea0162055c49901d22c4c05588e711ca10e488296932a06052c00440ab893210e48828495162202ac02d8b1281575ffc12f80fb160e02ac2cb40e98932016a054c3791535016e54f8045808a22dcbc8404582be083c08781e100b6001c37e979111761f5441688b7218e22e48fd880f0cc601140b48379063e513c97a404591b6001c32182ad0dfa0114252979111761f5441688b7218e02a42508209084a139445e876522f222e48fd84ab040e0fec24a8169192a46744338521009a0f4c07584211e9a059c00487a100722262054cadf11c202a202dc0e903c2190c15686fd008a125410385dd0cc60e14129805b0446630c1b042238dde244c34491490f9a08b416180670d0e02dc24083850e420dfcaf682d927f24a8c15a405b870a078428e810f000e5e4445e8765116e45e445c91fb0c860ab437e804509421cfc588856909ca1474290805b02ae142c8ce82970ae5078608780072f2222dc86388bb105a44a43ea8643055a1bf402284a50942125410781e10012088c1c282652d1a05d435091052f0e2c42132cb2b15ee0994583422384125a3457288f50151082647380a915c1078600384a50942190c156866306f609048f993e704d1043e0748209040e17740f093f92756055c111891325d61774593957d0dde177c384922f164a) (q (ReplayFast.packedGroup 6 0x162401e81e931e61ac4316823900aa016c2a89875031a05d419c836d1e8a40fc7b7809700960ffc816405b8dde09e202ac56b010a01d4a5a403d83a2015a001c05703a2005c04e800300ae053c483808503d2542c02d81990b1a133c0bd8055145e08d47ae907d2016420c7708f971fd23f7409c83fd0079016e0018057029e07a4483805b047205ec0ff8a6b233e024202dc057029e07a448386b1099e098c517828b07ca01ea001c057029e542c0c8819324d606340c784cf00aa28bc7ae8f7320fa3c2c828900b1fd204e4001405780ae016a03dc373207a3db427e903080af1344267805680ef64143584075873e0092000c5790b0a161c000821c801b13ac18b400180ea01dc02e800d0a32145c32981070a8652d43778579237616142c380170ad602e400086a90cbe01ec3f58233011608a421a407bac4201ec21a8353034607c4004407b8dfa1bbc284843502a20d9c27093b124723a8c00480331e72021c1ba9151117622e4894880f23f613c427a91350a06039c1d18123244e0a841ba8283013e0354140808900f60ba2043cf6503750006b1086fd2376142490a869f1e5a0be406180090ce2021c0dd837522a222e400091fb06d206dc1a3812309be140a000c34f06a20af44118000810f021c19e808f067e0ec421b40b980ee017432985850af2145c28c80cc80eb01dc2a18579237616142c38509002e01d410e80b9018903360cd8f2d24b103165968169160502e603b8543296a194c37785792376161c28c9215002e15acb1080b90d3e0be4061cea301fe068a05cc0172c42161c2bc8a6b03f101d628b8077296a1bbc2c29215002e49240289157263601d203bc587017215e42c285170a32142400b808523762d2c58f8aad16021bf42708077046e002444c86712e960dec0fd88bb11720a2c89491fb168647cc165809f03362c4203bd1570d623d5459e405b81ea165a024c0492e05010e5948045154500ce021803315a22b3420d80f3227e2b72021c03315a203cc56e80430186001c37e84e52622215c02d8ac9159e15342a5850b0cb615cc4c680090ce20decbcb95bb12521084421919d01d601dc0b3405b818a2b2c21280f315ba00cc56880c3000e139437e931110ae11c446a8acf0a1615bc2b98495019a03441e983ed1e9a0024338805b06fa0bf449488bb108644a48ce812f03ae0a7415393c081a3142c37e8c95044220f430895b8818b00cc56880f315ba105cadd86710cd2038a061c0f3008600e40198ad1018a2b6433c80c315b6194c2a386a9159e2b2c2ee88d701a1030e06280c315b103464828ad48087010c56c80c581e6043c56e40c380662b4400b8905159631dc958404381e62b7402191dd15ae4e0407980c515b9010e07c890715b500ce0798add0066010c0898ada808703cc56e810d0e4603440618ace806704340798add00862b6c08880e5021a00cc00b828f120a2b3c6fc8acb15aa0ef4831411180862b645678adb01e6233c56e404381e62b742a18043022104360868adb022a2b2c0098ad9120e150c0214115821a2b6c2a280f315ba044e483811195b2043e0228a98821b03cc56e8acd255203e6c1e8ace81e75bec0799837000d03cea2e8ad909420e3cb8a91ff15a22b5c40f850b159d039633c8007159e1b9428593170dfa2b44989871f085e43a424a80f315964cbc56a865101ca09d2079c71f0cf20c440728ad50c8a03449a540e580a220140ee95aa8087017456b94b5159e001c28586ff28ba2b743348741008622e424a880f23f60b2c5668679021a039456592cd15a903461ba821701a1038e08e8ad681871bf456d86e501865cc456c40c395b6030c0718ad681873f6c1e980c281c71bf437286692e4e2a62068c379159103162e385ed021e08c2061cadb0dca1bf40618007002e2414be6934a81871bf437c8c94809f0aec02740c1af22011445d889b1542491c33e91b8817f222c05a40bd817a0b4437987350ca61bdc974871b067229ac9b8833113d6641c50a81f52232006c194809b1412065cb8880b5857602d400540bda5d21c6c04a40b58012067c0d04095a6e20cc453e409186e20082045c1f32472008c1e4924880d71bcc03540838dae090a03ac2f7217d00560de801480c3021c0454047851e554a01cc58501e500d611d81e9058500be37f80f880570b640484027a64e020a010c027007200bc7b880211e92039c0968035005500e6820802f1ee213f481a8021017e5ca2013c027208a0a3c8234035805e3dc4010878d1e9100ae08983630229009e013802f1ee200847a480350806104481a90452a0a412481d802f1ee200847a4812d00561e5c3cd878f208e011c85080c1016a089c1128fe31fa240547fc81db1c86018401c869080c304441718eaa808f033406181711f6500d648f803480730314379801e806b00d47c89047208a03143779552806b41147d980211e92009c81d802f1ee200e476a8007208e21a480a8393006a439481589970366125c0a940399f6600847a4817d005e3dc473788692a92426c1718a83033a0f32013c02721e63eca013c027007202f47c8802f1ee241149318ed500ea430401a80950872154ca5a914e80733e440108f4900724112013d047081a064c0d5902b10d2249a010c0211cde0482010c02f1ee23ecc01380471f2200842b580610f69) (ReplayFast.packedGroup 6 0x6c020803d00262c3c0f28d3c8027006c37e8039007a000433191bf117622fc416876700ae004c32d85450852005402c8ae1003e2dbc8f09171049612542ee837508ca0b44b6191df2a81016600a86ef00261cf400d803d06ce02e400f8a9e802b004cafd80390942006c37e91bf117620b404b8057040a2dc2009c0130116015c00d80390dfa46fc45e8765008200f400081c7002a09c42ba40158116007c020803d02ea244c1b3808d1d3a0aec5a880588027006c01c8041007a12840098f4f0029004e01e801b00721bf48df88bd0eca004c25081c70aee142c05740138026071c84e40598522203202bc057003600e4020803d00f2081402c40798036015c01c8041007a01e402c408b808200f40458af280f34b6c0f28af280b3198c0578015094a02aa02bc05700b200e400d803d153e07945c840598dde1cf41a1836900b2006c02b83790072128437e91bf117e1d9c45e876505c62a84499892f038e0b941cd857705620abc28985110fd9016600d82050071015e2a2865b0266006a020c03d003600e402c805d0082015c1bc80010dfa1d1445c880f00f24cb496681c701762c2a03cc01b007201641bc86fd0e8a22f43b2803d00ba010402b8b05003e155498e405786f219bc24b813701562084a4c89f729a50106483854500ba016400d8379007200f4020932d0dfa142c0e380570e8a2bf410f88b880b31b1c3bf80590072006c01e8ae115be27dc57140598efe00e40e3803d00b201e445e8765011e15cc2858cb0811f016403c88bd0eca00e40e38689213a15cc285817880f31c6c01e801b003e458c334808f3101016600f8367045e023200dc001000e006cb8a803d00b22c0c0098b4916422c4c0008cef01762cfa02cd5fb00365c5401e8b130efe2d24250865b0a8a1cec48d89170e362bc4557836900b2025c1ba837711120d1c00481cf03d62d12025c14901e253dc0df401b8036097cb8594a7009600f4000888b057605cc005404b838e00f4000970b294e33b200dc1c7003e1bcc01e800100361cf4a5a84d300f23eb400f86f300361cf4000803d296a01e426982912071006e00f970f003e071c01e80010132012c178962101360274ad4801b21821fec05080791f79028638d890722ae1ac429480a105be0d54185404b8132007c01e8001014601e402e8df70096125c0578d2d09c2142c33583d70cfa423a051c1c701460174053944517522e7c0ad8bcc814f34140578d2d0a1615c416540a3838e000467640a185e605da04cc0010612007c48f9370811b0d9c04c407596260f5c5a24059848a1c6433284a1055a478432188871122431c3e897550ece21bc1a295f9082a106420e839d059e0b343bb8792807b016403a803d0de6158c2a2842f00021c6c1a382d1067213a4273820300f60214399937125c243048a783310a36061c50a927701660ca40e09118810b0ce416886f30e364d6c18983ab25760ca432b82ed03dd01ee38d86530cf2082c13a8a6b26e2031c1988a1480eb016405e803c80b30b8c00f8059016a0b8c32980a302b90166171856300060164b9e4057800233ec0e38af2807300040034015963a004c0574001b06e0002001c3690041000600080392afa030c0018afe800300e400a80570a3a000403a810b0dde015c00090d122fe22f410d800300f501d600a800100ae00e459080030a3a02c438b803315c62c6404282c70b321bac37e92e48073007c00ac003007202f49b88587051e5fbc2b5802500ea068c00a8e9d2a262e9201cc08d26e2142401c97ef00ae000404f8b3b25c62bfa046c039011a028405a804512262a6a050c0bd26e2161cbf7818106ce4e6c74e953507c10236bf7856b0686023401280c2811b00e400080a7018100e605e8039051e5fbc02b8001015a2cfc5578b0316421ba41de84e3000602d45a480a1055a02dc454800b2b3602341148af1048a1a2c11f8835020a13c408c850925bd02b602a856b004a02f4bf7979b06ce4e6c74e8385032203d415d95ff2a6a3c4a053c56b06860092050c0130185027e0ca8b1c80af0d3402b856b013e0094596405780ae05bc04fc09f003e000c0af8b28813f05bc05e97ef2f360d9c9cd8e9d05560a3c01c838502da06440e580b505760364a898f1280af15ac04f80bd0a86015c0128aa280af027c05e85432fde015c2b580030142009457b40a1817a150c2b58a0f004a2ca204fc05702b2007c1bc8ad113f2004202bc05702b2007c57240578ad602f42a1802515c9000600080570cae08a40c04001a5d2027c00080b4813f4ba402b80a10cae08a401c828f0a8e0e2c04f80b711520554bbf806700da02b4161409f8716027c33d86a90bf21abc2fb829f014e061419b81270519027e576809f15fd02869748039051e151c0ea80c3014202dcc369543259210140aa40c39606011454e405788f24ba42a185470dea195c38d836b030500062fa800100ad02e61b3801f0089027e5a48aab02ca2c3a04bc66523c1024660e82a3174d005600f8025002a05b49cd806e811f07ac424408b81422c3a044cb9b0ac62ec2001c9070dde0004001870c810f0e048904085af222c7203dd791167501de1b7802080b7436c59f405780061c42025d7eb1a0900f600f80328007015c00181d1097e053c0f4862d2d0601da001c057029e542c00b8003051e)))) (q (q (ReplayFast.packedGroup 6 0xaa013c027006200540168eb0804f00c4013908b00561bcc38d82fe8063002c00a8001014a00c400a8027006a004c7be816101b2222c01380131b460de401c4035800200c40138b7b0546001400a8cdf038e00d401cc38b1f6d00d6000803b0062009c5bd82a3000a005466f81c72a460dd41c88295036a0c6c7d440318062005401c81c71ef900c601d80310056498c05e40318076548c015801500623e5480e82fb004100c615682a9000200c401a800516ea12842528b6f16da57143828b7f07a603445b84031855a00540098161006212845c995c5176a0794008403b80760054015802700263ac414c82fb20ca04041cb8f7d02c20e2c187403b804e0054000803b055a337c0e382990056005475883031f3d00ee0158027002a2dec15480051d620a6417d838b04f500d6013801316e60ab466a4031804e004c0008bab055a3632016c0270e36422c06d803503b200fc38840278e360054018802d0cee009c12f802b00d652d419880130de6194c92680ff1d6100b601580310026000401d802d0ad200f493c924104c63f9201ed371005500ee01580310de63c8c921803a806300ac00090c126e100b64838013000223fa015c01f002900a641e91fb22f222e4433861122c500560148375002600040158041006202d4005802d229215a40218014805b00b4156803c8087000405a826f000e070cb9f94171dca0384bbe80d320f23c3c5e087828063194c020802b00520dd4009800100160e5402180090cf61abc355804d081e419400a8707047a15a48f7847d00610136005839106ea004c00083091dee2a4c87982e1203e070c4d98f6a80870dec0d64041a8ba02fa018c0311ecd00f65a4837915d900b60548aae805700a41ba802b005a1d340158001057600a41ba871b007a0104b0291e503fa08cc32d898d229a0254001404180560aec01e8029005a01041ba80b7091a18dcac7820d056a04a4240943d0005010601e804105760dd4241805907ba010c0268057034a4eac0014059a3c60aec07b83e280af1c6c1d78346809b00f400082bb01ee43ec845912300261c6c91f832b1e5e0b0c430828500ce09d41f1865b075a015c85c87330881010e00980012116448c15d82390586019c1f183af00863cbc12a83ac80871c6c0d28315271e0d1c00140418002422c89182bb06ea3f141c99777016e4084711831b03be122a01ec0130002422c89180070ad2433c01f87fa805b00048459123057600a41ba80130d0a1a0434395a1052615a486783e531ca06ec5838b1302762c3a015c02900260004015867b0cea19e433b95a1001215a41f2837b00ea41c2015c65300561aa4377870900fa48ba015c5dd00520dd492685ff0bea00b4bcd8033007a002415b802a807b0dec02d8aae805b0dd401e402b8dde00aa014c001000e004c01680290a160042014c02d002601045968043000200a482a85690cf2194c827804d0d5e002c35590f30e0e09ea026c0290002004c0168041165a413c02190550ad2194c026963f2276146a026c013008200040168b2d005241542b48043016e3c0402c835e808300b40098041005201cc18740418052493201fc0011e0500b60168001000e00fc020850b013e2c82020c029005a00fc00080b50026001c82a8569016e3c040268041155e0ab4005805901864794252904c80b31a1c238871b0872196c9f38061315501060268029005a00fc00080b5002641542b480b71e021a1c238871b1252198c022917f0442024c94983d31db60104061404d805200b401f8001016a004c82a8569016e3c04343847109ca1c6c5a486fd125245fc42192930a024f9c57f83d31db601061a48704807f02fc016c02d068600a401ed4b506d200ee38d8a6b0bea0252016c4e5005200b401d803300ba49344248af10df624a4421844280770b8c0ae402d920e00a4a5a802d20aa0d640f3800100261c6c0e28568805b52d40148257005a0d94129905503ce0004009856912be152a016c65300260004041924d029900a601e86fd0e8a22ec3ea804109ca24a4421802d22fe147c30d860900520132016c03f0076141a014c02d005209ac463404d8002001c01e80590686000c0208a8502c624a48bf84e50a3e108420f861b0eca013437e8745116e431c4218345059a1d5c3cb81250aaa472202cc041007a24a48bf84e50a3e108420f86150826602454286fd0e8a22e49498843106e1c6c02c8a9b15be2b84022865b15da602c934867900ba08ec14380ed057101660ab84e50002001c009939b02a200cc285919d0dda276428280eb1d1e0b243d1405781862bfa020c03d0dfa0e2c00986ef00022a8c00482a3113e002c197963f01dd00f61c7838b035201745a286ff070206a4483805d296a004c000836926e214240b5854b084a01ea00dc0130e3610ec1a34015a0aa09247e24013808200e400d873f00021c6c37e8013002a1b1c01e8aab15da0de4954967111722b6419c82d123f62c7428582cb233a50dc09181eb0652035c004403d802a004c00d803900824aa445e8765038e4e4c5d3803900360054363804100261c6c95488bd0eca071c9c98cc9038e1bf40d392a91172007c39f81e5183a07ac1c58347039e0aca00ac0130dde010401c803d0a3a2c3c00f81c7002a32ec1b382d3011a1cf412c80890522426468040158072) (q (ReplayFast.packedGroup 6 0x20a200dc019001e001c2b586e52e261ca445290a32d6a33cc8ee943701ee4aa465d40198032003c3728729114a46b4a6e4019801e001c59481c71051001e003800f306e000406481090025003e00c800f2b8a00ea007c061001e00e40118024801f003c00d81750069006e27280192b8a0e0401d80610dfa007c01484428033003c0ab803f003200ec00d93410069006e00d8175001d006600d80190f6200d200cc03f306e01e403081c7301246b442b8018803700fc00781570072006c01a841b0a462134429917f23ea22f41e0803b004e016ca8f888b0079009e1c7800f05b6073c018927d283d006e01c8061004a007c15280230075003e007803b003660dc03c401b805600c4016805b003600fc01383d70dfe142c89a883d1062243c030401b805a016c01580310dfe166c00d8035001e00ec3a885611f0a614c1ba838d0072137c01e8321004d00b6015800f0076571416d84df006200fc33583d7071e1182015c01b006a003cb8d803a8037003c01d856b0a3a006c01c80612b8a00fc1c7801f30120b6c4268853039e47d4018968900d200f200dc00f00760e3c16c93ab1d920184042829106720aec02e8946801f018437e800f00361d1445e8765038e00669c98026801f003c01b8060801f00fc00c8039001e01e4030802383ca009a007c73f001d006633786fd0036454445c80190e2a0e0416c93ab04ae0aec0418e4727f60c94196805b004e3aac86c84e10dda3f2c1738f3480371cfc1bc809c803307ec37e8a190062084c01e88990055003e2b5800100c1002e9268073008e040c016800f0a1600643a68683249a002c1eb8d3c8017003c285801b008e1d343418073249a60dc0118091001602349ff8fb90ada41a2011d1ff2a2a0f9c1f2802300da569475980ce805b006c00c80470e9a1a0c039874f249a47fc827802d005e0f5c835951507ca3c2403382772832002a017c5651a8900b600d937100321d34341924d0236007c587401b80321d34341874f249a142407d956900364dd40d2943d003e022c587401b803660dc02f801c803701cc8ff81b9000500663a6868323fe493400c80fb001e01ccc1b802d006229e43ca84892182506c6bf8e31058220a41f8800b01960e540e4801b20ad00b6926801900e660dc3838411005a247c832402d8822507200cc00f008e1d34341874f00e649348ff9837005a002c04693ff026241fc1bb884900324dd2016c2a9006235fc016850b209d00b61ca8828801f60dc8ff800f00ae49346d6863f0e9a1a0c6a6874f076e26f42b28d8a801f011c3a68683249a60dc0178079009a03ec1eb800f009617742ad914511125914016404ba0e627d42ef807e801f4934c1b807901f61d34341861f00e647fca8a83e707ca5054011809b0e22585403f85df001d00be023874d0d06197c039924d23fe60dc01790530096177403783d720de54541f387951e1a008c388827d2c2a3faa025c6ff210e505483783d71a9e03ec31f804b0b9e09cc9b891590dce31a2025c63510e100be3a686830e9e4934c1b83b709c2012c2ee806f00e200bc284811b0aca3632017d24d306e27d43848da70da200bc3934071b06e49343a68683076e012c03785dd0dca138407d830d0e121b44017406f8bba353c07d85df13ea352a025c6e5008e1d34341865f0e9e4934c1b871d0096353c074915880971b94389855b022e21c43b0872700e20c341628d8d1b4e14a44b640478e9a1a0c03991ff306e022407d8047009630c4605863f00de156c43887610e5e0eda037c5dd0bbe27d46174047811203ec3a686830cbe01cc8ff956900de12840238c09181e18fc0548097110e1a543a6868300e62d4204bc097008d01beab4808901f61d34341865f00e647fc037863f0132302460780a90d26025c44340a98bba177c4fa8c0c8133385c04c85dd0e121b841998010813318fc8fe8889110e451404c81f680df011c03d806f00b102263a6868300e61d3c92691ff187a30442b28c29011230e408d81170de24dca04ec09d275600e2053c72104160252052c4e30dfa091a051c0910015027601d837b0079015602a809c814315ac000405580aa004c0a0810915450276a3a8055155d026e2fd83c320c102668bc876130424822031c05d1cd1005e3788017242a492402885f525321024385806326360bd204bd1790ec224fa048c17f0121024e86293651541023e00a8020811b037ca0c408b82362ca2044c03d18521b8c322909480df142c12d4001800201ba043c0012fad021600098fe81070004952407f800236a203ec00106dd01ee0008c2a80f300046d9407780022caa03ac001155901ae0008b4280c300045a3405d8002153202dc001193501660008c1e80af00046d7404f80022d2a026c0011aa1012e0008c34808f000460940438002311a01fc0011ac100f60008c42807700046e34039800233c201ac0011b4100c60008dc0805b00045de402b80022f3a013c0011b050076000836c803708942f240198002011a00ac00106e5004e0008076801b013c000c001001a094c015836701090036015800106ce021a000c00100363bdc1848027001a004c0a1818d00fe012c00a4013801a50f4015400d803600ac379871b01fa006c0c880152a8a006400e8013001a00aa00ac0271e520052013c01b049a00aa00dc0270036) (ReplayFast.packedGroup 4 0xa00ec0490005006e0f38002801f0144001400b8fbe000a003c67b0005000600381e700160004004400b800e079c007800b0012071c4148c20801b05d433c82170ac60032007c00b00360504007401b80ca006639083810d420d1a007c007001601945aa8865001222bc37e81c7057e1d942b986690a12499c613400d80a6021a005c0070e4201941c0924d0012010c00081c7068e1a8403d80a500b1001e002800b000e06a2005c00500860034003c18b000500161c1800a8007001c00280030282003a002c0051b09000e00180050021000e00280031b0a001e002888b000d000e0028019000e0e2c02f96b500050066002873f0142027a003c2bb0145001600283430025001600380230009001e002800f0dca001c66a95c50e5232ecbef88a4800f00640ab93ab000a1c7400c81570712095c16c919f010a189c37983070672447c9fd8219053603c411582150d7e3ccc04040058032055c00280072756003c37281a9262e0c3a003c00f0dca335498b8cf2800b003c00386e50ad61ca445290a3004200640ab871f003633cc00291dd286e07ac00e401b801e1b9439488a521464eac06e80268033003c37280190036009439488a5214600140ba8f9b0ac6009e0d4982f25523042002c005305e33ca012c0190047003c00387b105ae))) (q (ReplayFast.packedGroup 3 0xca008c00d02822c1a007c00d21ba4aa445b876126ca0042003c007000a008a003c01310ca023c45290a3070200341008013000a001c010400d8026001400d8013000a003c0068721155e19344328019114a2cb402e91ad2526516c581801d1625003e0028013001a1c841c08017012900360098005003600540198aaf0c9a004c0028093115a1f540068b3f001e078c1338000801b22b43ea80132bb60002002c01307020034009800503aa094c8b2815702ea057c0128aaf1f6a2c82012c6fd008a4c94550400d80260014006804e800342e4000400d808a01d2001c00d0005008e02a80028043029c0014017802e) (q (ReplayFast.packedGroup 2 0x13c0008007001100060018041009e00041698721271e055c0f592ed00d5000600a800100060104027800780ea0b641c0812a800b05d400c80152335000e001800f0022003437e801302822a8c15f86710cd2093a001c007001a004c0028003002e229485191dd255260bc586800b0011005e00980930032) (ReplayFast.packedGroup 1 0x800500060e0402f801e800701f400f936700060016c1b80a08007000c38f80628007007c19893708003004c0018001000a01da000c0030082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36982 : (runProg 6 (evenMask 217) (s36982,get4 s36982 0) p36982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h43 h46 h47 h64 h78 h79 h86 h91 h96 h106 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u107 := (R u43 Z2189 43)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36982 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R (R Z7666 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z942 u27 27),Z4550,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1851 68),Z5254,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2710 124),Z6138,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3809,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1153,Z4705,Z1153,Z1153⟩,⟨Z2012,Z5393,Z2012,Z2012⟩,⟨(R u117 Z2845 117),(R Z6657 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4026 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1330,(R Z4847 u78 78),Z1330,Z1330⟩,⟨(R (R u43 Z2210 43) u47 47),Z5659,(R (R u43 Z2210 43) u47 47),(R (R u43 Z2210 43) u47 47)⟩,⟨(R u124 Z3092 124),(R (R Z7008 u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z657,Z4281,Z657,Z657⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5127 u86 86),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2487,(R Z5782 u106 106),Z2487,Z2487⟩,⟨Z3382,(R Z7333 u30 30),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R Z4585 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1891 53),(R Z5276 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2738 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z291,Z3866,Z291,Z291⟩,⟨Z1182,(R (R (R Z4758 u78 78) u86 86) u106 106),Z1182,Z1182⟩,⟨Z2038,Z5521,Z2038,Z2038⟩,⟨Z2895,Z6741,Z2895,Z2895⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4125 u86 86),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1381 91),(R (R Z4867 u78 78) u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2318 u46 46) u47 47),Z5688,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7072 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4373,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,(R (R Z5149 u86 86) u106 106),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5833,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3445,(R Z7424 u30 30),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3721,(R (R (R Z7762 u30 30) u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),Z4646,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1937,Z5306,Z1937,Z1937⟩,⟨(R u53 Z2756 53),(R Z6434 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3907,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1233 u96 96),(R Z4779 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2065,(R Z5543 u106 106),Z2065,Z2065⟩,⟨(R u57 Z2921 57),(R Z6819 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4169 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u124 Z1436 124),(R Z4894 u78 78),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2376,Z5725,Z2376,Z2376⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7128 u30 30),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z758,Z4416,Z758,Z758⟩,⟨Z1735,(R Z5178 u86 86),Z1735,Z1735⟩,⟨Z2609,Z5864,Z2609,Z2609⟩,⟨Z3495,(R (R Z7483 u46 46) u47 47),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3763,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1088,Z4672,Z1088,Z1088⟩,⟨Z1969,Z5361,Z1969,Z1969⟩,⟨(R u53 Z2807 53),(R Z6542 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4003 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R Z4815 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5570,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z2946,(R (R Z6878 u46 46) u47 47),Z2946,Z2946⟩⟩,⟨⟨Z609,Z4222,Z609,Z609⟩,⟨Z1497,(R Z5077 u86 86),Z1497,Z1497⟩,⟨Z2441,Z5748,Z2441,Z2441⟩,⟨Z3331,(R Z7170 u47 47),Z3331,Z3331⟩⟩,⟨⟨Z859,Z4506,Z859,Z859⟩,⟨Z1814,Z5206,Z1814,Z1814⟩,⟨Z2672,Z6006,Z2672,Z2672⟩,⟨Z3547,(R (R Z7577 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R (R Z7681 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z950,(R Z4558 u106 106),Z950,Z950⟩,⟨(R u68 Z1859 68),Z5260,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),Z6170,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3828,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1158,Z4717,Z1158,Z1158⟩,⟨Z2024,Z5398,Z2024,Z2024⟩,⟨Z2859,(R (R Z6671 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z447,(R Z4031 u78 78),Z447,Z447⟩,⟨Z1337,(R Z4852 u78 78),Z1337,Z1337⟩,⟨Z2242,(R Z5665 u106 106),Z2242,Z2242⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R Z7030 u64 64) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4287,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u79 Z1595 79),(R Z5132 u86 86),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2495,Z5817,Z2495,Z2495⟩,⟨Z3390,(R Z7350 u47 47),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3691,(R Z7739 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨Z992,Z4624,Z992,Z992⟩,⟨(R u117 Z1905 117),Z5288,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2742 117),Z6318,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z307 u15 15),Z3875,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u32 Z1191 32),(R (R Z4763 u78 78) u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2047,Z5527,Z2047,Z2047⟩,⟨(R Z2906 u128 128),Z6767,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4141 u86 86),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z4879 u78 78),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2322,Z5697,Z2322,Z2322⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7079 u47 47),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z746 79),Z4389,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u65 Z1692 65),(R (R Z5156 u86 86) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z5841,Z2576,Z2576⟩,⟨Z3454,(R (R Z7443 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3733,(R (R (R Z7768 u30 30) u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u53 Z1036 53),Z4653,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1948 u46 46),Z5329,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2760 53),Z6469,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3978 u78 78) u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1244 57),(R Z4785 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2070,(R Z5547 u106 106),Z2070,Z2070⟩,⟨(R u57 Z2928 57),(R Z6825 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4181 u86 86),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1471 u30 30),(R Z4900 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2395 u106 106),Z5731,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3237 u47 47),(R (R (R Z7136 u30 30) u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u32 Z777 32),(R Z4473 u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1760 u106 106),(R Z5183 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2622,Z5954,Z2622,Z2622⟩,⟨Z3503,(R Z7502 u30 30),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3780,(R (R Z7822 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R Z1100 u30 30),Z4678,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1973,Z5366,Z1973,Z1973⟩,⟨(R u53 Z2817 53),(R (R Z6556 u30 30) u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4008 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,(R Z4820 u78 78),Z1302,Z1302⟩,⟨(R u121 Z2128 121),Z5576,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2954 57),Z6892,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z621 u15 15),Z4236,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5084 u86 86),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R Z2448 u107 107),(R Z5762 u106 106),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3341,(R (R Z7237 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z879,Z4512,Z879,Z879⟩,⟨Z1818,(R Z5225 u106 106),Z1818,Z1818⟩,⟨Z2693,Z6022,Z2693,Z2693⟩,⟨Z3569,(R (R Z7627 u46 46) u47 47),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R (R Z7687 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u91 Z958 91),(R Z4566 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1864 68),Z5264,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2728 53),Z6206,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z248,Z3832,Z248,Z248⟩,⟨Z1164,Z4729,Z1164,Z1164⟩,⟨Z2028,Z5406,Z2028,Z2028⟩,⟨Z2878,(R (R Z6686 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z461,(R Z4036 u78 78),Z461,Z461⟩,⟨(R u91 Z1368 91),(R Z4857 u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u43 Z2247 43),(R Z5670 u106 106),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R Z7036 u64 64) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u79 Z734 79),Z4294,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1611 32),(R (R Z5138 u86 86) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2503 u128 128),Z5822,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3415,(R (R (R Z7361 u30 30) u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3708,(R (R Z7750 u30 30) u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),Z4629,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1913 117),Z5293,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2747 117),Z6342,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3879,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u32 Z1202 32),(R Z4768 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2055,(R Z5532 u106 106),Z2055,Z2055⟩,⟨(R Z2910 u128 128),(R (R Z6778 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4150 u86 86) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1405 32),(R Z4884 u78 78),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2328,Z5704,Z2328,Z2328⟩,⟨Z3203,(R (R Z7094 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z750 79),Z4396,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u65 Z1703 65),(R Z5168 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2584,Z5846,Z2584,Z2584⟩,⟨Z3469,(R (R Z7450 u30 30) u47 47),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3739,(R (R Z7791 u46 46) u47 47),(R u68 Z159 68)⟩,⟨(R u117 Z1062 117),Z4659,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1954,Z5336,Z1954,Z1954⟩,⟨(R u117 Z2780 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3983 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4791 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2076,Z5560,Z2076,Z2076⟩,⟨(R u121 Z2934 121),(R (R Z6844 u30 30) u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4187 u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1475,(R Z5062 u86 86),Z1475,Z1475⟩,⟨(R (R Z2399 u78 78) u106 106),Z5736,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3263 u123 123),(R (R Z7144 u64 64) u128 128),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u79 Z793 79),Z4482,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1764 u106 106),(R Z5189 u86 86),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2639,Z5970,Z2639,Z2639⟩,⟨Z3528,(R (R (R Z7530 u30 30) u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z175,Z3786,(R (R (R Z7831 u47 47) u64 64) u128 128),Z175⟩,⟨Z1131,Z4690,Z1131,Z1131⟩,⟨Z1977,Z5372,Z1977,Z1977⟩,⟨(R u53 Z2821 53),(R (R Z6598 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4012 u78 78) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1314 u30 30),(R Z4825 u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2157 u46 46),Z5582,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z6970 u64 64) u128 128),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u79 Z639 79),Z4250,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z5105 u86 86) u106 106),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R (R Z2476 u46 46) u47 47),(R Z5767 u106 106),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3355,(R (R (R Z7256 u30 30) u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z905,Z4528,Z905,Z905⟩,⟨(R u4 Z1828 4),Z5230,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2700 124),Z6077,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3591,(R Z7639 u46 46),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,(R (R Z7704 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R Z4574 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1883 53),(R Z5270 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2734 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3839,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1178,(R (R Z4752 u78 78) u86 86),Z1178,Z1178⟩,⟨Z2033,Z5411,Z2033,Z2033⟩,⟨(R Z2883 u64 64),(R (R Z6710 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4046 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1373 91),(R (R Z4862 u78 78) u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u124 Z2287 124),Z5682,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7065 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z738 79),Z4306,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5143 u86 86),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5827,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3425,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3715,(R (R Z7756 u30 30) u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),Z4636,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1924,Z5299,Z1924,Z1924⟩,⟨(R u117 Z2752 117),Z6378,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z330,Z3883,Z330,Z330⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z4774 u78 78) u106 106),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2060,Z5537,Z2060,Z2060⟩,⟨(R u57 Z2916 57),(R Z6790 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4162 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 (R u91 Z1424 91) 124),(R Z4889 u78 78),(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2344,(R Z5711 u106 106),Z2344,Z2344⟩,⟨(R Z3207 u128 128),(R Z7114 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u79 Z754 79),Z4406,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1720,(R Z5173 u86 86),Z1720,Z1720⟩,⟨Z2605,Z5855,Z2605,Z2605⟩,⟨Z3475,(R (R Z7473 u64 64) u128 128),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3759,(R Z7800 u47 47),(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),Z4668,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1961,(R Z5353 u106 106),Z1961,Z1961⟩,⟨(R u117 Z2785 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3988 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4795 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2080,Z5565,Z2080,Z2080⟩,⟨(R u121 Z2942 121),(R Z6853 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z605,Z4206,Z605,Z605⟩,⟨Z1481,(R Z5067 u86 86),Z1481,Z1481⟩,⟨(R u79 Z2431 79),Z5742,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3321,(R Z7159 u46 46),Z3321,Z3321⟩⟩,⟨⟨Z833,Z4494,Z833,Z833⟩,⟨Z1788,(R Z5198 u106 106),Z1788,Z1788⟩,⟨(R Z2663 u123 123),Z5982,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3534,(R Z7548 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),Z3801,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u1 Z187 1)⟩,⟨Z1141,Z4695,Z1141,Z1141⟩,⟨(R Z2001 u47 47),(R Z5378 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2835 117),(R Z6638 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4021 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1325,(R Z4842 u78 78),Z1325,Z1325⟩,⟨(R Z2161 u46 46),Z5655,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2981 121),(R (R Z6997 u30 30) u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z645,Z4266,Z645,Z645⟩,⟨(R u32 Z1557 32),(R Z5110 u86 86),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2481,(R Z5772 u106 106),Z2481,Z2481⟩,⟨Z3373,(R Z7303 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R Z916 u86 86),Z4545,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1836 4),Z5247,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2705,(R (R Z6100 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3596,(R (R (R Z7651 u30 30) u64 64) u128 128),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3619,(R (R Z7672 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u91 Z945 91),Z4551,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1853 68),Z5256,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2715,(R Z6154 u46 46),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z208 65),Z3823,(R (R Z7849 u46 46) u47 47),(R u65 Z208 65)⟩,⟨Z1154,Z4706,Z1154,Z1154⟩,⟨Z2014,Z5395,Z2014,Z2014⟩,⟨(R u117 Z2846 117),(R Z6658 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z436,(R Z4028 u78 78),Z436,Z436⟩,⟨Z1331,(R Z4848 u78 78),Z1331,Z1331⟩,⟨(R (R u43 Z2212 43) u47 47),Z5661,(R (R u43 Z2212 43) u47 47),(R (R u43 Z2212 43) u47 47)⟩,⟨(R u124 Z3093 124),(R Z7013 u47 47),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z663,Z4282,Z663,Z663⟩,⟨(R u91 Z1592 91),(R (R Z5128 u86 86) u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2489,(R Z5784 u106 106),Z2489,Z2489⟩,⟨Z3384,Z7334,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3686,(R Z7733 u30 30),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R Z4586 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1893,Z5285,Z1893,Z1893⟩,⟨(R u117 Z2739 117),Z6294,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3868,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u32 Z1184 32),(R (R Z4760 u78 78) u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2040,(R Z5522 u106 106),Z2040,Z2040⟩,⟨Z2898,(R Z6744 u46 46),Z2898,Z2898⟩⟩,⟨⟨Z493,(R Z4126 u86 86),Z493,Z493⟩,⟨(R u91 Z1384 91),(R Z4876 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2319 u46 46) u47 47),Z5689,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3158,Z7075,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z743 79),Z4374,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u1 Z1663 1),(R (R Z5150 u86 86) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5834,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3446,(R Z7430 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3722,(R (R (R Z7763 u30 30) u46 46) u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1030 53),Z4647,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1945 u46 46),Z5308,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2757 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3934 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z4780 u78 78),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2066,(R Z5544 u106 106),Z2066,Z2066⟩,⟨(R u57 Z2922 57),Z6820,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4170 u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,(R Z4896 u78 78),Z1447,Z1447⟩,⟨Z2377,Z5726,Z2377,Z2377⟩,⟨(R Z3233 u64 64),(R (R Z7133 u30 30) u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u32 Z770 32),Z4418,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1741,(R Z5179 u86 86),Z1741,Z1741⟩,⟨Z2610,Z5865,Z2610,Z2610⟩,⟨Z3498,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3775,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1095,Z4673,Z1095,Z1095⟩,⟨Z1970,Z5362,Z1970,Z1970⟩,⟨(R u53 Z2808 53),(R Z6546 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4004 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,(R (R Z4816 u78 78) u106 106),Z1288,Z1288⟩,⟨(R u57 Z2089 57),Z5571,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2951 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z618,Z4230,Z618,Z618⟩,⟨Z1498,(R Z5080 u86 86),Z1498,Z1498⟩,⟨(R u79 Z2442 79),Z5749,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3333,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z864,Z4509,Z864,Z864⟩,⟨(R Z1815 u107 107),Z5207,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2673,Z6010,Z2673,Z2673⟩,⟨Z3563,(R (R (R Z7596 u30 30) u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R (R Z7682 u46 46) u47 47),(R u65 Z20 65)⟩,⟨(R u91 Z952 91),(R Z4559 u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1860 68),Z5261,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),Z6178,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z225,Z3829,Z225,Z225⟩,⟨Z1160,Z4718,Z1160,Z1160⟩,⟨Z2025,Z5399,Z2025,Z2025⟩,⟨Z2865,(R Z6674 u46 46),Z2865,Z2865⟩⟩,⟨⟨Z450,(R Z4032 u78 78),Z450,Z450⟩,⟨Z1338,(R Z4853 u78 78),Z1338,Z1338⟩,⟨(R u43 Z2243 43),(R Z5666 u106 106),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R Z7031 u46 46) u47 47),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4290,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5134 u86 86),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2498,Z5818,Z2498,Z2498⟩,⟨Z3405,(R (R Z7352 u64 64) u128 128),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3694,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),Z4625,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),Z5290,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),Z6330,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z315 79),Z3876,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u32 Z1193 32),(R (R Z4764 u78 78) u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2050,Z5528,Z2050,Z2050⟩,⟨(R Z2907 u128 128),(R Z6769 u30 30),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z546,(R Z4142 u86 86),Z546,Z546⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z4881 u78 78),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2323,Z5700,Z2323,Z2323⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7081 u64 64) u128 128),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z747 79),Z4392,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u65 Z1694 65),(R Z5165 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,Z5842,Z2581,Z2581⟩,⟨Z3455,(R Z7444 u30 30),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3735,(R Z7773 u47 47),(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),Z4656,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1949 u46 46),(R Z5330 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2761 53),Z6470,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z3980 u78 78) u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1245 57),(R Z4787 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2071,(R Z5549 u106 106),Z2071,Z2071⟩,⟨(R u57 Z2929 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4182 u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1472 u30 30),(R Z4903 u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2396 u78 78) u106 106),Z5732,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R (R Z3258 u123 123) u128 128),Z7138,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4474 u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1761,(R Z5185 u86 86),Z1761,Z1761⟩,⟨Z2623,Z5958,Z2623,Z2623⟩,⟨Z3505,Z7503,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3782,(R (R Z7826 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R Z1101 u30 30),Z4685,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1974,Z5368,Z1974,Z1974⟩,⟨(R u53 Z2818 53),(R (R (R Z6565 u30 30) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4009 u78 78) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1310 u30 30),(R Z4821 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5577,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u57 Z2955 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z625 u15 15),Z4238,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5087 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2454,(R Z5763 u106 106),Z2454,Z2454⟩,⟨Z3351,(R (R Z7247 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z882,(R Z4513 u106 106),Z882,Z882⟩,⟨(R u4 Z1822 4),Z5227,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2694 124),(R (R Z6026 u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3581,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R (R Z7693 u30 30) u46 46),(R u65 Z24 65)⟩,⟨(R u91 Z961 91),(R Z4569 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1871,Z5266,Z1871,Z1871⟩,⟨(R u53 Z2729 53),(R Z6218 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z249,Z3833,Z249,Z249⟩,⟨Z1165,Z4730,Z1165,Z1165⟩,⟨Z2029,Z5407,Z2029,Z2029⟩,⟨(R Z2880 u64 64),(R (R Z6690 u46 46) u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z462,(R Z4042 u78 78),Z462,Z462⟩,⟨(R u91 Z1369 91),(R Z4858 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u43 Z2249 43),(R Z5671 u106 106),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7056,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4297,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u32 Z1612 32),(R Z5140 u86 86),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2504 u128 128),Z5823,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3417,(R (R Z7369 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3710,(R (R Z7751 u30 30) u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),Z4630,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1914 117),Z5294,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2748 117),(R (R Z6346 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 Z322 79),Z3880,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1205,(R Z4770 u78 78),Z1205,Z1205⟩,⟨Z2056,Z5534,Z2056,Z2056⟩,⟨(R Z2911 u128 128),Z6781,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4151 u86 86) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1406 32),(R Z4885 u78 78),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2330,Z5707,Z2330,Z2330⟩,⟨Z3204,(R Z7108 u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u79 Z751 79),Z4397,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1706,(R Z5170 u86 86),Z1706,Z1706⟩,⟨Z2585,Z5848,Z2585,Z2585⟩,⟨Z3470,(R (R (R Z7452 u30 30) u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3741,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u117 Z1064 117),Z4660,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1955,Z5338,Z1955,Z1955⟩,⟨(R u117 Z2781 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3984 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R Z4792 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2077,Z5561,Z2077,Z2077⟩,⟨(R u121 Z2939 121),(R (R Z6845 u30 30) u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4188 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1476,(R (R Z5063 u86 86) u106 106),Z1476,Z1476⟩,⟨(R (R Z2400 u78 78) u106 106),Z5737,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3317,(R Z7148 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4489,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1765,(R Z5192 u86 86),Z1765,Z1765⟩,⟨Z2649,Z5974,Z2649,Z2649⟩,⟨Z3530,Z7539,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3787,(R (R Z7832 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1134,Z4692,Z1134,Z1134⟩,⟨Z1981,(R Z5374 u106 106),Z1981,Z1981⟩,⟨(R u53 Z2822 53),Z6602,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4017 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1315,(R Z4838 u78 78),Z1315,Z1315⟩,⟨(R Z2158 u46 46),Z5583,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6976,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u79 Z640 79),Z4252,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5107 u86 86),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5768 u106 106),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3357,(R (R Z7287 u46 46) u47 47),Z3357,Z3357⟩⟩,⟨⟨(R Z911 u86 86),Z4530,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1831 4),Z5231,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2701 124),Z6078,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3593,(R (R Z7642 u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3679,(R (R Z7717 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R Z4576 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),(R Z5272 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),Z6234,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3841,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1179,(R (R Z4754 u78 78) u86 86),Z1179,Z1179⟩,⟨Z2034,Z5413,Z2034,Z2034⟩,⟨(R Z2884 u64 64),(R Z6728 u47 47),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4047 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1375 91),(R (R Z4863 u78 78) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2290 u106 106) u107 107),Z5683,(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7067 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z739 79),Z4310,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5144 u86 86),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5828,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3427,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3716,(R (R (R Z7758 u30 30) u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),Z4641,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1925,Z5302,Z1925,Z1925⟩,⟨Z2753,(R Z6386 u46 46),Z2753,Z2753⟩⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z4776 u78 78),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2061,Z5538,Z2061,Z2061⟩,⟨(R u57 Z2917 57),(R (R Z6792 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4165 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 (R u91 Z1429 91) 124),(R Z4890 u78 78),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2345,(R Z5712 u106 106),Z2345,Z2345⟩,⟨(R Z3208 u128 128),(R Z7115 u47 47),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u79 Z755 79),Z4413,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1726,(R Z5174 u86 86),Z1726,Z1726⟩,⟨Z2606,Z5856,Z2606,Z2606⟩,⟨Z3477,(R Z7475 u46 46),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3760,(R Z7805 u47 47),(R u68 Z164 68)⟩,⟨(R Z1070 u86 86),Z4669,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1965,Z5355,Z1965,Z1965⟩,⟨(R u117 Z2787 117),(R Z6534 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3993 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4797 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2081,Z5566,Z2081,Z2081⟩,⟨(R u121 Z2943 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z606,Z4210,Z606,Z606⟩,⟨Z1487,(R Z5069 u86 86),Z1487,Z1487⟩,⟨Z2435,Z5743,Z2435,Z2435⟩,⟨Z3322,(R (R Z7162 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z840 65),Z4497,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,Z5200,Z1797,Z1797⟩,⟨(R Z2665 u123 123),(R Z5990 u30 30),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3536,(R (R Z7560 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3803,(R (R Z7842 u64 64) u128 128),(R u1 Z192 1)⟩,⟨Z1143,Z4696,Z1143,Z1143⟩,⟨(R Z2003 u47 47),(R Z5380 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2836 117),(R Z6642 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4023 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1326,(R Z4843 u78 78),Z1326,Z1326⟩,⟨(R Z2162 u46 46),Z5656,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3010 57),(R (R Z6998 u30 30) u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4270,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u32 Z1562 32),(R Z5111 u86 86),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2482,(R Z5773 u106 106),Z2482,Z2482⟩,⟨Z3375,(R Z7304 u47 47),Z3375,Z3375⟩⟩,⟨⟨Z917,Z4546,Z917,Z917⟩,⟨(R u4 Z1837 4),(R Z5248 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2706 124),Z6106,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3613,(R Z7656 u46 46),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3620,Z7673,(R u1 Z15 1)⟩,⟨Z947,Z4552,Z947,Z947⟩,⟨(R u68 Z1854 68),Z5257,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2721 53),(R Z6158 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3826,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1156,Z4713,Z1156,Z1156⟩,⟨Z2016,Z5396,Z2016,Z2016⟩,⟨(R u117 Z2847 117),(R (R Z6669 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z440,(R Z4029 u78 78),Z440,Z440⟩,⟨Z1335,(R (R Z4849 u78 78) u106 106),Z1335,Z1335⟩,⟨(R u43 Z2213 43),Z5662,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3094 124),(R (R Z7015 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4285,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u79 Z1593 79),(R Z5130 u86 86),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2491,(R Z5785 u106 106),Z2491,Z2491⟩,⟨Z3385,(R Z7339 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R (R Z7737 u30 30) u46 46),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z4587 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1900 117),Z5286,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2740 117),Z6302,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3873,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1186,(R (R Z4761 u78 78) u86 86),Z1186,Z1186⟩,⟨Z2044,Z5524,Z2044,Z2044⟩,⟨Z2901,(R Z6745 u47 47),Z2901,Z2901⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4133 u86 86),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z4877 u78 78),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2320 u46 46),Z5691,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7076,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4382 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u1 Z1666 1),(R (R Z5151 u86 86) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5837,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3451,(R (R Z7433 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3726,(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),Z4648,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1946 u46 46),Z5309,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2758 53),(R Z6454 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3966,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,(R Z4782 u78 78),Z1235,Z1235⟩,⟨Z2067,(R Z5545 u106 106),Z2067,Z2067⟩,⟨(R u57 Z2926 57),Z6821,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4173 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1469 u30 30),(R Z4897 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2382,Z5728,Z2382,Z2382⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7134 u30 30) u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u32 Z772 32),Z4420,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1744,(R Z5181 u86 86),Z1744,Z1744⟩,⟨Z2611,Z5868,Z2611,Z2611⟩,⟨Z3500,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3776,(R (R Z7817 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R Z1097 u30 30),Z4674,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1971,(R Z5363 u106 106),Z1971,Z1971⟩,⟨(R u53 Z2809 53),(R Z6550 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z387,(R Z4005 u78 78),Z387,Z387⟩,⟨Z1291,(R Z4818 u78 78),Z1291,Z1291⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5572,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 Z2952 57),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z619,Z4233,Z619,Z619⟩,⟨Z1499,(R Z5081 u86 86),Z1499,Z1499⟩,⟨(R u79 Z2443 79),Z5752,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3337,(R (R Z7172 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z869,Z4510,Z869,Z869⟩,⟨(R Z1816 u107 107),Z5223,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2691 u60 60),(R Z6014 u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3566,(R (R Z7604 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u91 Z954 91),(R Z4560 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1862 68),Z5262,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),Z6182,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z228,Z3830,Z228,Z228⟩,⟨Z1161,Z4719,Z1161,Z1161⟩,⟨Z2026,Z5401,Z2026,Z2026⟩,⟨Z2869,(R Z6678 u47 47),Z2869,Z2869⟩⟩,⟨⟨Z456,(R Z4033 u78 78),Z456,Z456⟩,⟨Z1339,(R Z4854 u78 78),Z1339,Z1339⟩,⟨(R u43 Z2244 43),(R Z5667 u106 106),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R (R Z7033 u46 46) u64 64) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u79 Z732 79),Z4291,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u91 Z1597 91),(R Z5136 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2501 u128 128),Z5819,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3412,(R (R Z7358 u30 30) u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3696,(R (R Z7745 u30 30) u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),Z4626,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1909 117),Z5291,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2744 117),(R Z6334 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3877,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u32 Z1197 32),(R (R Z4766 u78 78) u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2052,Z5530,Z2052,Z2052⟩,⟨Z2908,(R Z6775 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z548 4),(R Z4146 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z4882 u78 78),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2325,Z5701,Z2325,Z2325⟩,⟨(R (R Z3183 u30 30) u46 46),Z7083,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z748 79),Z4393,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1698 65),(R Z5166 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,Z5843,Z2582,Z2582⟩,⟨Z3456,(R Z7447 u30 30),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3737,(R (R Z7786 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u53 Z1041 53),Z4657,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1950 u46 46),Z5332,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2762 53),(R Z6478 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3981 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),(R Z4788 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2072,(R Z5550 u106 106),Z2072,Z2072⟩,⟨(R u121 Z2932 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4185 u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1473,(R Z5059 u86 86),Z1473,Z1473⟩,⟨(R (R Z2397 u78 78) u106 106),Z5733,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R (R Z3259 u123 123) u128 128),Z7139,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4475 u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1762 u106 106),(R Z5186 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2634,Z5962,Z2634,Z2634⟩,⟨Z3515,(R (R Z7511 u64 64) u128 128),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3783,(R (R Z7827 u46 46) u47 47),(R u68 Z173 68)⟩,⟨(R Z1102 u30 30),Z4686,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1975,Z5369,Z1975,Z1975⟩,⟨(R u53 Z2819 53),(R (R (R Z6566 u30 30) u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4010 u78 78) u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1311 u30 30),(R Z4822 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2145,Z5579,Z2145,Z2145⟩,⟨(R u57 Z2956 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4245,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5103 u86 86),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2472,(R Z5764 u106 106),Z2472,Z2472⟩,⟨Z3352,(R (R Z7253 u30 30) u46 46),Z3352,Z3352⟩⟩,⟨⟨Z888,(R Z4514 u106 106),Z888,Z888⟩,⟨(R u4 Z1825 4),Z5228,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2697 124),Z6054,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3585,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R (R (R Z7696 u30 30) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z966,(R Z4570 u106 106),Z966,Z966⟩,⟨(R u53 Z1874 53),Z5267,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2731 53),(R Z6222 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z250,Z3835,Z250,Z250⟩,⟨Z1176,Z4732,Z1176,Z1176⟩,⟨Z2030,Z5408,Z2030,Z2030⟩,⟨(R Z2881 u64 64),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z464,(R Z4044 u78 78),Z464,Z464⟩,⟨(R u91 Z1370 91),(R (R Z4860 u78 78) u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2268 u60 60),Z5680,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7058 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4298,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1614 32),(R Z5141 u86 86),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2505 u128 128),Z5824,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3422,(R (R Z7387 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3712,(R (R (R Z7753 u30 30) u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),Z4633,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1917 117),Z5296,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2749 117),(R Z6362 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z323,Z3881,Z323,Z323⟩,⟨Z1215,(R Z4772 u78 78),Z1215,Z1215⟩,⟨Z2058,Z5535,Z2058,Z2058⟩,⟨(R u57 Z2914 57),(R Z6783 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4157 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z4887 u78 78),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2334,(R Z5709 u106 106),Z2334,Z2334⟩,⟨(R Z3205 u128 128),Z7109,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u79 Z752 79),Z4398,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1712,(R Z5171 u86 86),Z1712,Z1712⟩,⟨Z2599,Z5849,Z2599,Z2599⟩,⟨Z3471,(R Z7457 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3756,(R (R (R Z7795 u47 47) u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u117 Z1065 117),Z4665,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1957,Z5339,Z1957,Z1957⟩,⟨(R u117 Z2782 117),(R Z6494 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3985 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R Z4793 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2078,Z5562,Z2078,Z2078⟩,⟨(R u121 Z2940 121),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z595,Z4190,Z595,Z595⟩,⟨Z1478,(R Z5065 u86 86),Z1478,Z1478⟩,⟨Z2429,Z5738,Z2429,Z2429⟩,⟨Z3318,(R Z7154 u46 46),Z3318,Z3318⟩⟩,⟨⟨Z811,Z4490,Z811,Z811⟩,⟨(R u43 Z1776 43),Z5194,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R Z2660 u123 123),Z5978,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3531,(R Z7542 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3789,(R (R Z7837 u46 46) u47 47),(R u1 Z180 1)⟩,⟨Z1135,Z4693,Z1135,Z1135⟩,⟨Z1984,(R Z5375 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2833 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4019 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1316,(R (R Z4839 u78 78) u106 106),Z1316,Z1316⟩,⟨(R Z2159 u46 46),Z5586,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2977 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4258,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1553,(R Z5108 u86 86),Z1553,Z1553⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5769 u106 106),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3359,Z7295,Z3359,Z3359⟩⟩,⟨⟨(R Z913 u86 86),Z4533,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1833 4),Z5233,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2703 124),(R Z6086 u46 46),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3594,(R Z7643 u30 30),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3680,(R (R Z7722 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R Z4581 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1887 53),(R Z5273 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2736 53),(R Z6254 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3854,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1180,(R (R Z4756 u78 78) u86 86),Z1180,Z1180⟩,⟨Z2035,Z5414,Z2035,Z2035⟩,⟨(R Z2885 u64 64),Z6736,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4048 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1378 91),(R (R Z4864 u78 78) u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2295,Z5685,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7068,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z740 79),Z4311,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5146 u86 86),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5830,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3428,(R (R Z7397 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3718,(R (R Z7759 u30 30) u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),Z4644,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1928,Z5303,Z1928,Z1928⟩,⟨(R u53 Z2754 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3885,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1231 u86 86),(R Z4777 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2062,Z5540,Z2062,Z2062⟩,⟨(R u57 Z2918 57),Z6794,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4166 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 (R u91 Z1430 91) 124),(R Z4892 u78 78),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2346,(R Z5713 u106 106),Z2346,Z2346⟩,⟨Z3209,(R (R Z7117 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z756 79),Z4414,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1729,(R Z5176 u86 86),Z1729,Z1729⟩,⟨Z2607,Z5859,Z2607,Z2607⟩,⟨Z3481,(R (R Z7478 u64 64) u128 128),Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3761,Z7806,(R u68 Z165 68)⟩,⟨Z1079,Z4670,Z1079,Z1079⟩,⟨Z1966,Z5356,Z1966,Z1966⟩,⟨(R Z2805 u86 86),(R Z6536 u30 30),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3996 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4798 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2082,Z5567,Z2082,Z2082⟩,⟨(R u121 Z2944 121),(R Z6859 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z607,(R Z4213 u106 106),Z607,Z607⟩,⟨Z1495,(R Z5071 u86 86),Z1495,Z1495⟩,⟨(R u79 Z2436 79),Z5745,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3323,(R (R Z7167 u46 46) u47 47),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z843 65),Z4498,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1803,Z5201,Z1803,Z1803⟩,⟨Z2666,Z5998,Z2666,Z2666⟩,⟨Z3538,(R (R Z7561 u46 46) u47 47),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3806,(R (R Z7843 u46 46) u47 47),(R u65 Z202 65)⟩,⟨Z1146,Z4701,Z1146,Z1146⟩,⟨Z2008,(R Z5381 u106 106),Z2008,Z2008⟩,⟨(R u117 Z2843 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4024 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,(R Z4844 u78 78),Z1328,Z1328⟩,⟨(R u43 Z2198 43),Z5657,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u57 (R u43 Z3011 43) 57),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u57 (R u43 Z3011 43) 57),(R u57 (R u43 Z3011 43) 57)⟩⟩,⟨⟨Z653,(R Z4274 u106 106),Z653,Z653⟩,⟨Z1568,(R Z5113 u86 86),Z1568,Z1568⟩,⟨Z2484,(R Z5778 u106 106),Z2484,Z2484⟩,⟨Z3376,(R (R Z7306 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R Z938 u27 27),Z4548,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1838 4),Z5250,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2707 124),Z6110,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3614,(R (R Z7659 u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R (R Z7677 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u91 Z948 91),(R Z4557 u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1857 68),(R Z5258 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2722 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3827,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1157,Z4714,Z1157,Z1157⟩,⟨Z2021,Z5397,Z2021,Z2021⟩,⟨(R u117 Z2848 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z446,(R Z4030 u78 78),Z446,Z446⟩,⟨Z1336,(R Z4851 u78 78),Z1336,Z1336⟩,⟨(R (R u43 Z2215 43) u47 47),(R Z5664 u106 106),(R (R u43 Z2215 43) u47 47),(R (R u43 Z2215 43) u47 47)⟩,⟨(R u124 Z3098 124),(R (R Z7021 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4286,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1594,(R Z5131 u86 86),Z1594,Z1594⟩,⟨Z2493,(R Z5788 u106 106),Z2493,Z2493⟩,⟨Z3386,(R (R Z7342 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3690,(R (R Z7738 u30 30) u47 47),Z35⟩,⟨(R u4 Z990 4),(R Z4588 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),Z5287,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),(R Z6310 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3874,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u32 Z1187 32),(R (R Z4762 u78 78) u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2046,Z5525,Z2046,Z2046⟩,⟨Z2904,(R (R Z6747 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4134 u86 86),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z4878 u78 78),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2321 u47 47),Z5692,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7078 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4384 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1689 65),(R (R Z5153 u86 86) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z5839,Z2560,Z2560⟩,⟨Z3452,(R Z7440 u46 46),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3729,(R (R (R (R Z7767 u30 30) u47 47) u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1033 53),Z4650,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1947,Z5312,Z1947,Z1947⟩,⟨(R u53 Z2759 53),Z6457,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3977 u78 78) u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R Z4783 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2068,(R Z5546 u106 106),Z2068,Z2068⟩,⟨(R u57 Z2927 57),Z6823,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4174 u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1470 u30 30),(R Z4899 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2388,Z5730,Z2388,Z2388⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7135 u30 30),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u32 Z774 32),Z4470,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1750,(R Z5182 u86 86),Z1750,Z1750⟩,⟨Z2613,Z5871,Z2613,Z2613⟩,⟨Z3501,(R (R Z7488 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3778,Z7821,(R u68 Z170 68)⟩,⟨(R Z1098 u30 30),Z4677,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1972,Z5365,Z1972,Z1972⟩,⟨(R u53 Z2810 53),(R (R Z6554 u30 30) u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4007 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1296,(R Z4819 u78 78),Z1296,Z1296⟩,⟨(R u121 Z2126 121),Z5575,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2953 57),Z6886,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z620 u15 15),Z4234,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1533,(R Z5082 u86 86),Z1533,Z1533⟩,⟨(R u79 Z2447 79),(R Z5761 u106 106),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3339,(R (R Z7201 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z875,Z4511,Z875,Z875⟩,⟨(R Z1817 u107 107),Z5224,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2692 u60 60),(R Z6018 u47 47),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3568,(R Z7615 u47 47),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z956,(R Z4565 u106 106),Z956,Z956⟩,⟨(R u68 Z1863 68),Z5263,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2727 53),(R Z6194 u30 30),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z242,Z3831,Z242,Z242⟩,⟨Z1163,Z4720,Z1163,Z1163⟩,⟨Z2027,Z5402,Z2027,Z2027⟩,⟨Z2871,(R (R Z6685 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨Z459,(R Z4034 u78 78),Z459,Z459⟩,⟨Z1340,(R Z4855 u78 78),Z1340,Z1340⟩,⟨(R u43 Z2246 43),(R Z5668 u106 106),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u79 Z733 79),Z4293,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5137 u86 86),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2502,Z5821,Z2502,Z2502⟩,⟨Z3413,(R (R Z7359 u30 30) u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3707,(R (R (R Z7747 u30 30) u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),Z4628,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1911 117),Z5292,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2745 117),(R Z6338 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z317,Z3878,Z317,Z317⟩,⟨(R u32 Z1200 32),(R (R Z4767 u78 78) u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2053,Z5531,Z2053,Z2053⟩,⟨(R Z2909 u128 128),(R Z6776 u47 47),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4149 u86 86) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,(R Z4883 u78 78),Z1394,Z1394⟩,⟨Z2326,Z5703,Z2326,Z2326⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7085 u30 30),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z749 79),Z4395,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u65 Z1700 65),(R Z5167 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2583,Z5845,Z2583,Z2583⟩,⟨Z3458,(R (R Z7449 u30 30) u46 46),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3738,(R (R Z7790 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),Z4658,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1952,Z5333,Z1952,Z1952⟩,⟨(R u53 Z2763 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3982 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),(R (R Z4789 u78 78) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2073,Z5559,Z2073,Z2073⟩,⟨(R u121 Z2933 121),(R Z6839 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4186 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1474,(R Z5061 u86 86),Z1474,Z1474⟩,⟨(R Z2398 u78 78),Z5734,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R (R Z3260 u123 123) u128 128),(R Z7141 u46 46),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u79 Z791 79),Z4481,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1763 u106 106),(R Z5188 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2635,Z5966,Z2635,Z2635⟩,⟨Z3527,(R Z7522 u30 30),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3784,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1129,Z4689,Z1129,Z1129⟩,⟨Z1976,Z5371,Z1976,Z1976⟩,⟨(R u53 Z2820 53),(R (R (R Z6568 u30 30) u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z410,(R (R Z4011 u78 78) u106 106),Z410,Z410⟩,⟨(R Z1313 u30 30),(R Z4824 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2151,Z5580,Z2151,Z2151⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z6958 u64 64) u128 128),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u79 Z638 79),Z4246,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5104 u86 86),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5766 u106 106),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3353,(R (R Z7254 u30 30) u47 47),Z3353,Z3353⟩⟩,⟨⟨Z899,Z4522,Z899,Z899⟩,⟨(R u4 Z1827 4),Z5229,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2699,Z6074,Z2699,Z2699⟩,⟨Z3589,(R (R Z7632 u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R Z7701 u46 46),(R u65 Z27 65)⟩,⟨Z970,(R Z4573 u106 106),Z970,Z970⟩,⟨(R u53 Z1879 53),(R Z5269 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2732 53),Z6226,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3837,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1177,(R (R Z4751 u78 78) u86 86),Z1177,Z1177⟩,⟨Z2032,Z5410,Z2032,Z2032⟩,⟨Z2882,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z466,(R Z4045 u78 78),Z466,Z466⟩,⟨(R u91 Z1372 91),(R (R Z4861 u78 78) u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u124 Z2285 124),Z5681,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7064 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z737 79),Z4305,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 Z1623 32),(R Z5142 u86 86),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2506 u128 128),Z5826,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3424,(R (R Z7392 u46 46) u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3713,(R (R Z7755 u30 30) u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),Z4634,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1919,Z5297,Z1919,Z1919⟩,⟨(R u117 Z2751 117),Z6370,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z327 79),Z3882,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1218,(R Z4773 u78 78),Z1218,Z1218⟩,⟨Z2059,Z5536,Z2059,Z2059⟩,⟨(R u57 Z2915 57),(R Z6789 u46 46),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4158 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1423 91),(R Z4888 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2342,(R Z5710 u106 106),Z2342,Z2342⟩,⟨(R Z3206 u128 128),Z7112,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u79 Z753 79),Z4405,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1717,(R Z5172 u86 86),Z1717,Z1717⟩,⟨Z2602,Z5852,Z2602,Z2602⟩,⟨Z3472,(R (R Z7460 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3758,(R (R Z7796 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),Z4666,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1959,Z5352,Z1959,Z1959⟩,⟨(R u117 Z2784 117),(R (R Z6529 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3986 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R Z4794 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2079,Z5564,Z2079,Z2079⟩,⟨(R u121 Z2941 121),(R Z6852 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z599,Z4198,Z599,Z599⟩,⟨Z1479,(R Z5066 u86 86),Z1479,Z1479⟩,⟨Z2430,Z5739,Z2430,Z2430⟩,⟨Z3319,(R (R Z7157 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z814 1),Z4493,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u43 Z1782 43),Z5197,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R Z2661 u123 123),Z5981,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3533,(R (R Z7545 u64 64) u128 128),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3799,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1137,Z4694,Z1137,Z1137⟩,⟨(R Z1998 u47 47),(R Z5376 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2834 117),Z6630,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4020 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1319,(R Z4841 u78 78),Z1319,Z1319⟩,⟨Z2160,(R Z5653 u106 106),Z2160,Z2160⟩,⟨(R u121 Z2979 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z644,Z4265,Z644,Z644⟩,⟨(R u32 Z1555 32),(R Z5109 u86 86),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z5770 u106 106),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3372,(R Z7297 u30 30),Z3372,Z3372⟩⟩,⟨⟨Z914,Z4538,Z914,Z914⟩,⟨(R u4 Z1834 4),Z5234,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2704,(R (R Z6098 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3595,(R (R Z7649 u30 30) u47 47),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3683,(R (R Z7726 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R Z4582 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1888 53),(R Z5275 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2737 117),(R Z6278 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z281,Z3861,Z281,Z281⟩,⟨Z1181,(R (R Z4757 u78 78) u86 86),Z1181,Z1181⟩,⟨Z2036,Z5417,Z2036,Z2036⟩,⟨Z2892,(R Z6738 u30 30),Z2892,Z2892⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4122 u86 86),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1379 91),(R (R Z4866 u78 78) u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2316 u46 46) u47 47),Z5686,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7070,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z741 79),Z4312,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5147 u86 86),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5831,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3443,(R (R Z7410 u64 64) u128 128),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3719,(R (R Z7760 u30 30) u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,Z4645,Z1023,Z1023⟩,⟨Z1931,Z5305,Z1931,Z1931⟩,⟨(R u53 Z2755 53),Z6422,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3886,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z4778 u78 78),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2064,Z5541,Z2064,Z2064⟩,⟨(R u57 Z2920 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4168 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 Z1435 124),(R Z4893 u78 78),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2347,(R Z5716 u106 106),Z2347,Z2347⟩,⟨Z3211,(R (R Z7127 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z757 79),Z4415,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1734,(R Z5177 u86 86),Z1734,Z1734⟩,⟨Z2608,Z5862,Z2608,Z2608⟩,⟨Z3491,(R (R Z7482 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3762,(R (R Z7807 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1082,Z4671,Z1082,Z1082⟩,⟨Z1968,Z5359,Z1968,Z1968⟩,⟨Z2806,(R Z6538 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z377 68),(R Z4001 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R Z4814 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z5568,Z2083,Z2083⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z6870 u46 46),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z608,(R Z4214 u106 106),Z608,Z608⟩,⟨Z1496,(R Z5072 u86 86),Z1496,Z1496⟩,⟨(R u79 Z2437 79),Z5746,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3325,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z845 65),Z4505,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u107 107),Z5204,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2667,Z6002,Z2667,Z2667⟩,⟨Z3540,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3808,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1151,Z4702,Z1151,Z1151⟩,⟨Z2010,Z5390,Z2010,Z2010⟩,⟨(R u117 Z2844 117),Z6654,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4025 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1329,(R Z4845 u78 78),Z1329,Z1329⟩,⟨(R u43 Z2199 43),Z5658,(R u43 Z2199 43),(R u43 Z2199 43)⟩,⟨(R u57 (R u43 Z3013 43) 57),Z7003,(R u57 (R u43 Z3013 43) 57),(R u57 (R u43 Z3013 43) 57)⟩⟩,⟨⟨Z654,(R Z4275 u106 106),Z654,Z654⟩,⟨(R u91 Z1590 91),(R Z5114 u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2485,(R Z5779 u106 106),Z2485,Z2485⟩,⟨Z3380,(R Z7317 u47 47),Z3380,Z3380⟩⟩,⟨⟨Z940,Z4549,Z940,Z940⟩,⟨(R u68 Z1848 68),Z5251,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2709 124),(R Z6130 u30 30),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3615,(R Z7664 u47 47),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36982 ok36982)
