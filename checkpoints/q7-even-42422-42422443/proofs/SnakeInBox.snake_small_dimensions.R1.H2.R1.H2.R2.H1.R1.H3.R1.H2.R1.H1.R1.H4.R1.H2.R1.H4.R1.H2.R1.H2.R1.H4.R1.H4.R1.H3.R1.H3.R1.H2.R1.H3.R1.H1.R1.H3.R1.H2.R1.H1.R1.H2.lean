import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s35829 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391803) (lf 104464611000356) (lf 90117)) (node (lf 30239724199971) (lf 139652607549530) (lf 30239724199971) (lf 30239724199971)) (node (lf 963880284776317062) (lf 136354475212878) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15369543845) (lf 15235252284) (lf 15369543845) (lf 15369543845))) (node (node (lf 1646725) (lf 3457383) (lf 8117423179721670639676) (lf 1646725)) (node (lf 97318524510351) (lf 15033024556) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523106831) (lf 1117015867520909402) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 101164465455116) (lf 8389501005) (lf 8389501005))) (node (node (lf 3422724115) (lf 819750798618968110) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 9298194936729743179822) (lf 1499191) (lf 1499191)) (node (lf 65427317923927) (lf 15234875406) (lf 65427317923927) (lf 65427317923927)) (node (lf 8121147495) (lf 999880487445200916) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684845205) (lf 139650190983173) (lf 12684845205) (lf 12684845205)) (node (lf 8389107765) (lf 139650191228982) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675210) (lf 2056224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 91269800181786) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1138823) (lf 3342663) (lf 8117414160427787976742) (lf 1138823)) (node (lf 2751782949) (lf 1117018060839911524) (lf 2751782949) (lf 2751782949)) (node (lf 14027399365) (lf 1026940568519524436) (lf 14027399365) (lf 14027399365)) (node (lf 16175128777) (lf 16845946950) (lf 16175128777) (lf 16175128777))) (node (node (lf 11476770955) (lf 3391859) (lf 8117450202418946539582) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 126458870415404) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 1080990369439416422) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194343) (lf 6124994650483552600078) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182836929063844724740) (lf 1035923580867362862) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015642742935) (lf 8412634130898297126964) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 15234924564) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 101165002326036) (lf 2039929) (lf 2039929))) (node (node (lf 12819062935) (lf 5637783557) (lf 12819062935) (lf 12819062935)) (node (lf 12819292335) (lf 9298185933928534933558) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 16845668388) (lf 16980353243) (lf 16980353243)) (node (lf 3326229) (lf 891802890870751264) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1220741) (lf 3473749) (lf 8117396151526836600880) (lf 1220741)) (node (lf 1400875) (lf 139654083960944) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 1135033558256894036) (lf 44535388921869) (lf 44535388921869)) (node (lf 893027) (lf 16846127196) (lf 893027) (lf 893027))) (node (node (lf 13758505101) (lf 3441021) (lf 122058944790596) (lf 13758505101)) (node (lf 434227) (lf 9150395804158429397038) (lf 434227) (lf 434227)) (node (lf 1080978823225868432) (lf 1144050660095754340) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507057660081) (lf 7674638246268285353998) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14429642899) (lf 123157382332421) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119897) (lf 9150548929844295155764) (lf 66524279119897) (lf 66524279119897)) (node (lf 48934106603593) (lf 16845553686) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056411) (lf 120956211920916) (lf 2056411) (lf 2056411))) (node (node (lf 158331889188880) (lf 15033475156) (lf 158331889188880) (lf 158331889188880)) (node (lf 97322144410151951708749891) (lf 139651667624012) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 17114603743) (lf 1022424879364341808) (lf 17114603743) (lf 17114603743)) (node (lf 3506467) (lf 990893079265738784) (lf 3506467) (lf 3506467)))) (node (node (node (lf 335877) (lf 3490139) (lf 8191201146618365050936) (lf 335877)) (node (lf 59927477723149) (lf 1026919677798285356) (lf 59927477723149) (lf 59927477723149)) (node (lf 112713566560397) (lf 1135030265761988694) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958091) (lf 7674539165976971395084) (lf 1958091) (lf 1958091))) (node (node (lf 2214731789) (lf 8926167084) (lf 2214731789) (lf 2214731789)) (node (lf 11363446580124630417428) (lf 8043744282121173909550) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48933972369477) (lf 1022431474018287628) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023635) (lf 118756785979406) (lf 2023635) (lf 2023635))) (node (node (lf 14563877015) (lf 100060793061381) (lf 14563877015) (lf 14563877015)) (node (lf 12416622745) (lf 9298194940028278063156) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867454570648) (lf 124806381305888) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1148555359906676926) (lf 8117414151631694954518) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 29140078370853) (lf 981902372551442437) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 1144039663368699980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 1022439173552586808) (lf 1859683) (lf 1859683)) (node (lf 3260721) (lf 14898937888) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 155655) (lf 3522875) (lf 108862657576996) (lf 155655)) (node (lf 127005338443943) (lf 136354475319416) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 1135032458745249870) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13208400242012121219142) (lf 1022435875420307518) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1384601) (lf 3441003) (lf 107764756545596) (lf 1384601)) (node (lf 131404458762415) (lf 136347495596076) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232104501263) (lf 1144039664308224090) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980517101) (lf 107761535320076) (lf 16980517101) (lf 16980517101))) (node (node (lf 5570224147) (lf 95666571952174) (lf 5570224147) (lf 5570224147)) (node (lf 34638441930775) (lf 1144050656471875630) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232641372183) (lf 1022413882368851988) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 7674584206371291693076) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832607387) (lf 112155823800325) (lf 14832607387) (lf 14832607387)) (node (lf 16980091061) (lf 9298122883533751631926) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956382669815962) (lf 1022420480512458788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293453) (lf 8117396139432208695322) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3490125) (lf 8117423167627042734118) (lf 1204363)) (node (lf 3825541157) (lf 139653278638180) (lf 3825541157) (lf 3825541157)) (node (lf 1712329) (lf 125359358771284) (lf 1712329) (lf 1712329)) (node (lf 16175112361) (lf 1022438075651555408) (lf 16175112361) (lf 16175112361))) (node (node (lf 13624270987) (lf 3539315) (lf 8191327250706466537534) (lf 13624270987)) (node (lf 62125695672361) (lf 17047486508) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716465226540220432) (lf 1117024664016584816) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16040911023) (lf 738668406630514702) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147925139) (lf 1135002772535476270) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 1144026467618357300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 1022408384944848918) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693419988264353848) (lf 7969849205141493235732) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14966841499) (lf 125353251864654) (lf 14966841499) (lf 14966841499)) (node (lf 12819341497) (lf 9150666024534118629430) (lf 12819341497) (lf 12819341497)) (node (lf 16980353229) (lf 1022421580158320678) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 11006148640) (lf 3277079) (lf 3277079)))) (node (node (node (lf 122887) (lf 3424599) (lf 8117423173124600873008) (lf 122887)) (node (lf 385067) (lf 139654620815480) (lf 385067) (lf 385067)) (node (lf 51132727140421) (lf 139654620708948) (lf 51132727140421) (lf 51132727140421)) (node (lf 909387) (lf 639588115048153100) (lf 909387) (lf 909387))) (node (node (lf 9961593089371192508422) (lf 3383707) (lf 120959567364166) (lf 9961593089371192508422)) (node (lf 12148170915) (lf 8855256906177794457646) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 1144050660229972070) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 7674674275065304383502) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 1026919680147488820) (lf 1677910037) (lf 1677910037)) (node (lf 11511308765289750265880) (lf 9150566944242804670516) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12691760790363645214744) (lf 1022420479841370138) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 208915598639164) (lf 84672461881366) (lf 208915598639164) (lf 208915598639164))) (node (node (lf 158331889188880) (lf 126450682986501) (lf 158331889188880) (lf 158331889188880)) (node (lf 13624729795) (lf 9298122895628379537484) (lf 13624729795) (lf 13624729795)) (node (lf 17114587351) (lf 1130525564072607792) (lf 17114587351) (lf 17114587351)) (node (lf 3309861) (lf 999902477677985824) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598033) (lf 3318163) (lf 104465953177656) (lf 598033)) (node (lf 90673421238059478307651596) (lf 123157516566572) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 1144039664039788630) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056395) (lf 882782497342226444) (lf 2056395) (lf 2056395))) (node (node (lf 5436088337) (lf 125353386082348) (lf 5436088337) (lf 5436088337)) (node (lf 103915996995733) (lf 9298122879135705120814) (lf 103915996995733) (lf 103915996995733)) (node (lf 51133264076821) (lf 1130525561656688652) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056371) (lf 6789077440436839301140) (lf 2056371) (lf 2056371))) (node (node (lf 972878684850667668) (lf 963870381587218437) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9150418326558640242840) (lf 9298276004821570879540) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1794139) (lf 124807723647008) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 107762206408726) (lf 3260675) (lf 3260675))) (node (node (lf 88255274378863047984037892) (lf 1035945571099918422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 1144052857508429900) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811043) (lf 16845832248) (lf 811043) (lf 811043)) (node (lf 3473717) (lf 91270471270436) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548875) (lf 3490115) (lf 8191345250811324891172) (lf 548875)) (node (lf 127005875298467) (lf 17047486469) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286983) (lf 139654083772494) (lf 5973286983) (lf 5973286983)) (node (lf 15503777959) (lf 990899676805562436) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3285391) (lf 8191291220809935880252) (lf 1138699)) (node (lf 105015105872015) (lf 1026938369496236076) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644899552838074382) (lf 1144046261378089050) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484301) (lf 118756651761676) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161191059) (lf 963865983540641797) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 1008906384169156660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511405016791359471638) (lf 1130511268542185492) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130775) (lf 7674593213570546450452) (lf 16712130775) (lf 16712130775))) (node (node (lf 14832607373) (lf 1026932874152804428) (lf 14832607373) (lf 14832607373)) (node (lf 4228309039) (lf 1144034164334084150) (lf 4228309039) (lf 4228309039)) (node (lf 68725718605901) (lf 1022424878559035428) (lf 68725718605901) (lf 68725718605901)) (node (lf 3244303) (lf 104463939911706) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3178833) (lf 108862791794726) (lf 1597587)) (node (lf 12416524455) (lf 1135033558861054054) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 138553498501204) (lf 6107537483) (lf 6107537483)) (node (lf 16712081577) (lf 1022438076188426328) (lf 16712081577) (lf 16712081577))) (node (node (lf 1155085) (lf 3424633) (lf 122058542137406) (lf 1155085)) (node (lf 11879702697) (lf 139653278367788) (lf 11879702697) (lf 11879702697)) (node (lf 132505178579145) (lf 139654621560952) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792662171696) (lf 990869989521358862) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10256632912558071889926) (lf 819754097153851444) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653868811560468630) (lf 139650056962100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 1022420479572934678) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775325369) (lf 107762072190996) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14966841487) (lf 17046290437) (lf 14966841487) (lf 14966841487)) (node (lf 104466222612656) (lf 1144052856032034870) (lf 104466222612656) (lf 104466222612656)) (node (lf 1576312102422495310) (lf 1022435873809694758) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3244315) (lf 11140382752) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1171591) (lf 3211609) (lf 8117459201921619902512) (lf 1171591)) (node (lf 95668988559498) (lf 139654889267324) (lf 95668988559498) (lf 95668988559498)) (node (lf 51132458639373) (lf 8855419057754612645974) (lf 51132458639373) (lf 51132458639373)) (node (lf 13355938164704931299370) (lf 5682263784414951669772) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 11745239183) (lf 17046757381) (lf 120960238452816) (lf 11745239183)) (node (lf 819754100241744018) (lf 963865983540903982) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 5839151171) (lf 1144052860461219960) (lf 5839151171) (lf 5839151171)) (node (lf 1666396739890462770) (lf 103363622961166) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214797333) (lf 1116991671687872517) (lf 2214797333) (lf 2214797333)) (node (lf 101717107974297) (lf 1035951071677956148) (lf 101717107974297) (lf 101717107974297)) (node (lf 136904298930391) (lf 972862188551864346) (lf 136904298930391) (lf 136904298930391)) (node (lf 1139548161054703836) (lf 6936714444521079078934) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11476967587) (lf 136347495596037) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 9298140910026889052236) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 1022420481854636088) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309863) (lf 990899676335603744) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1106053) (lf 3391845) (lf 108863999754296) (lf 1106053)) (node (lf 34637904994343) (lf 963882476215304236) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898132676) (lf 9150666042126304673878) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 8191093036038052151308) (lf 1941613) (lf 1941613))) (node (node (lf 14026940559) (lf 136347495268357) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025301) (lf 1026943872020545582) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544200349672429731860) (lf 124804099473422) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9224480056518695862450) (lf 84672327663636) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1270064574753816586) (lf 981884783251111990) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4228210715) (lf 8412634131997808754742) (lf 4228210715) (lf 4228210715)) (node (lf 12765570287955625001034) (lf 124809065988128) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3547567) (lf 114359276273686) (lf 3547567) (lf 3547567))) (node (node (lf 1026913085091496068) (lf 139652338728967) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 43435608825923) (lf 17046339662) (lf 43435608825923) (lf 43435608825923)) (node (lf 1859747) (lf 1022431477239513148) (lf 1859747) (lf 1859747)) (node (lf 3473719) (lf 96768029491236) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 96768163708966) (lf 1138821)) (node (lf 8486322021408760414342) (lf 1035953265466703877) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490512069) (lf 123159664312404) (lf 13490512069) (lf 13490512069)) (node (lf 16711999717) (lf 1022435875957178438) (lf 16711999717) (lf 16711999717))) (node (node (lf 5033271307) (lf 3457393) (lf 8191345264005464424508) (lf 5033271307)) (node (lf 8781505959783715651750) (lf 123159932780588) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523155985) (lf 1080989269927788644) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584210991) (lf 6789068429939049660430) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 123156980342830) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 1144014372990271540) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 1022435872601735188) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783927) (lf 7305739396888977145876) (lf 17114783927) (lf 17114783927))) (node (node (lf 120958896783500) (lf 139651667558405) (lf 120958896783500) (lf 120958896783500)) (node (lf 17114325175) (lf 1117015865104990262) (lf 17114325175) (lf 17114325175)) (node (lf 139103322218715) (lf 1022435873675477028) (lf 139103322218715) (lf 139103322218715)) (node (lf 3195157) (lf 8191345245313766752282) (lf 3195157) (lf 3195157)))) (node (node (node (lf 172037) (lf 3342673) (lf 8191345251910836518950) (lf 172037)) (node (lf 1384613) (lf 1135039055815114757) (lf 1384613) (lf 1384613)) (node (lf 13758980235) (lf 1117018059967332436) (lf 13758980235) (lf 13758980235)) (node (lf 1117019166727536808) (lf 16846094424) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 9887797121270128132100) (lf 3219847) (lf 114362363281476) (lf 9887797121270128132100)) (node (lf 16174686353) (lf 139654620708908) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353737) (lf 1144040764490956900) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194289) (lf 90169483231246) (lf 16175194289) (lf 16175194289))) (node (node (lf 10268893331) (lf 98964972666932) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136309) (lf 1116991671688134708) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076770979996205891734) (lf 1022435872735952918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16711884985) (lf 8117504222524730900500) (lf 16711884985) (lf 16711884985))) (node (node (lf 122058542629006) (lf 117653516222469) (lf 122058542629006) (lf 122058542629006)) (node (lf 12752191664) (lf 123158993207372) (lf 12752191664) (lf 12752191664)) (node (lf 140202833862875) (lf 15235072038) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244321) (lf 11811553312) (lf 3244321) (lf 3244321)))) (node (node (node (lf 204807) (lf 3359067) (lf 118759067680816) (lf 204807)) (node (lf 33538393350181) (lf 819754091852234796) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947084) (lf 1026943874704900182) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941707) (lf 8191020978444014092300) (lf 1941707) (lf 1941707))) (node (node (lf 1140973581) (lf 98964972404780) (lf 122060286967896) (lf 1140973581)) (node (lf 31339638464533) (lf 123156979941422) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569923) (lf 1022413881831981068) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 8117459183229922230286) (lf 2007251) (lf 2007251))) (node (node (lf 5972959257) (lf 139650057412660) (lf 5972959257) (lf 5972959257)) (node (lf 16711622839) (lf 139653010587700) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930377) (lf 15234973722) (lf 136904298930377) (lf 136904298930377)) (node (lf 9335178535360133824700) (lf 96767089967126) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8338730055520019054755) (lf 17046339589) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 1080987069562355788) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709958095064) (lf 1022431476971077688) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522861) (lf 13959299104) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646727) (lf 3539301) (lf 118759604551736) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 1117004865827602476) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 1144052858179518550) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194605) (lf 7674638245168773726220) (lf 7584194605) (lf 7584194605))) (node (node (lf 936845489248256140) (lf 17046741036) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9002857885867424759956) (lf 1135030263077634094) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 1022425976594284558) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 891794094777696276) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111115) (lf 1080963975053443126) (lf 14698111115) (lf 14698111115)) (node (lf 1414163271698956314) (lf 139650191179830) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 12765570287405265141786) (lf 124809468690464) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227913) (lf 10335027226) (lf 3227913) (lf 3227913))) (node (node (lf 1368103) (lf 1035947770123173978) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 139652607197262) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603336999258325028) (lf 1022438074309378108) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227961) (lf 101166076067876) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 107763145932836) (lf 155653)) (node (lf 56628540203047) (lf 139652607565914) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035937878814244998) (lf 138553498501198) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 134705543946405) (lf 16845865020) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1253521) (lf 3539303) (lf 104466221613116) (lf 1253521)) (node (lf 105015240155303) (lf 17046290476) (lf 105015240155303) (lf 105015240155303)) (node (lf 61029271347279) (lf 1135030266030424154) (lf 61029271347279) (lf 61029271347279)) (node (lf 8389500973) (lf 103363488743436) (lf 8389500973) (lf 8389500973))) (node (node (lf 5570207763) (lf 819750798753185838) (lf 5570207763) (lf 5570207763)) (node (lf 34638441930803) (lf 1144040760867078190) (lf 34638441930803) (lf 34638441930803)) (node (lf 52232775720983) (lf 16845488142) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 9932374036) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832328853) (lf 139650191630390) (lf 14832328853) (lf 14832328853)) (node (lf 8389107757) (lf 8043744286519220420662) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675162) (lf 1022408385884373028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195149) (lf 8117360110635189665818) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3375437) (lf 8191201136722760400934) (lf 1204359)) (node (lf 3288670247) (lf 1135032459349426276) (lf 3288670247) (lf 3288670247)) (node (lf 14564270277) (lf 1080983764853276756) (lf 14564270277) (lf 14564270277)) (node (lf 16175128745) (lf 972891875365814352) (lf 16175128745) (lf 16175128745))) (node (node (lf 13624254603) (lf 3424627) (lf 108864402407486) (lf 13624254603)) (node (lf 1450033) (lf 131956428636204) (lf 1450033) (lf 1450033)) (node (lf 12396716465226540220488) (lf 1117019166458445926) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 17114734831) (lf 82472901722126) (lf 17114734831) (lf 17114734831))) (node (node (lf 10182981044251920580612) (lf 1116988374025961518) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802505322647) (lf 8486421107193269551156) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415255) (lf 16845537300) (lf 135804250415255) (lf 135804250415255)) (node (lf 206716307161176) (lf 8191201126827155750932) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14966546583) (lf 117656804573262) (lf 14966546583) (lf 14966546583)) (node (lf 140200551833775) (lf 1144039661892304950) (lf 140200551833775) (lf 140200551833775)) (node (lf 139103322218701) (lf 1022413883576811558) (lf 139103322218701) (lf 139103322218701)) (node (lf 3162391) (lf 936838887815544864) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1351813) (lf 3490133) (lf 101166881374256) (lf 1351813)) (node (lf 3154485291) (lf 1135043453861691397) (lf 3154485291) (lf 3154485291)) (node (lf 51132458688581) (lf 139653412601940) (lf 51132458688581) (lf 51132458688581)) (node (lf 893003) (lf 14898978910) (lf 893003) (lf 893003))) (node (node (lf 918813498284261508) (lf 3473789) (lf 114362497499206) (lf 918813498284261508)) (node (lf 450611) (lf 9297969756748374245422) (lf 450611) (lf 450611)) (node (lf 1080987069898653840) (lf 1144052859119042660) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16174948529) (lf 8117360104038119899150) (lf 16174948529) (lf 16174948529))) (node (node (lf 14429905047) (lf 123157382996020) (lf 14429905047) (lf 14429905047)) (node (lf 11511025036863824265240) (lf 9298122882434240004148) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526426882133) (lf 124804904779802) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072701) (lf 122055723565076) (lf 2072701) (lf 2072701))) (node (node (lf 19327623192) (lf 15033073671) (lf 19327623192) (lf 19327623192)) (node (lf 13356277955) (lf 8043744298613848326220) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612375) (lf 1130512369932877872) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195173) (lf 999900278654697504) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598021) (lf 3539291) (lf 103366441533496) (lf 598021)) (node (lf 90671650296583557193433100) (lf 1116991671687872556) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121510062301381) (lf 139653010866262) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958059) (lf 84671790792716) (lf 1958059) (lf 1958059))) (node (node (lf 3288473613) (lf 9060384812) (lf 3288473613) (lf 3288473613)) (node (lf 11363464594523139899412) (lf 1008923975952810030) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 48933972369429) (lf 990868890479984652) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023603) (lf 120955809267726) (lf 2023603) (lf 2023603))) (node (node (lf 12416393365) (lf 100064484245558) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 1144040761269731380) (lf 16711622837) (lf 16711622837)) (node (lf 1117012018962432152) (lf 124806918242336) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9408965512754617893054) (lf 103364159832086) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 55528894308389) (lf 981902375571374166) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840311491) (lf 1144040762880344140) (lf 125907840311491) (lf 125907840311491)) (node (lf 827491) (lf 1130525564609478712) (lf 827491) (lf 827491)) (node (lf 3309873) (lf 6936723459416915230756) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548871) (lf 3162431) (lf 8117504231320823922724) (lf 548871)) (node (lf 127005875314855) (lf 138553498501125) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 139653278367822) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219110) (lf 12751495230) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1646745) (lf 3457387) (lf 8117459208518689669180) (lf 1646745)) (node (lf 131403519221903) (lf 17046339628) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465414) (lf 9150621008329054142554) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177933) (lf 108861046964236) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 95663149137925) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 1144052855495163950) (lf 31339772698647) (lf 31339772698647)) (node (lf 65427317907479) (lf 1022418280415428628) (lf 65427317907479) (lf 65427317907479)) (node (lf 7986667575) (lf 8117306064141126238228) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684796045) (lf 112159112200268) (lf 12684796045) (lf 12684796045)) (node (lf 2072765) (lf 1144031965310795830) (lf 2072765) (lf 2072765)) (node (lf 1810525) (lf 1130506871569350692) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 101165404979226) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3359055) (lf 104464745218086) (lf 1335435)) (node (lf 3825606697) (lf 139653278654564) (lf 3825606697) (lf 3825606697)) (node (lf 1777865) (lf 126458870415444) (lf 1777865) (lf 1777865)) (node (lf 16711983305) (lf 13959454800) (lf 16711983305) (lf 16711983305))) (node (node (lf 11476885643) (lf 3252619) (lf 118760007204926) (lf 11476885643)) (node (lf 11215841098488869093392) (lf 1080989262411497516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396716465226540187664) (lf 1135039062526099568) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17114718383) (lf 792711602964267022) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147957909) (lf 1135002772669693998) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651925142) (lf 123157382545460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 1130494776001740822) (lf 135804653068487) (lf 135804653068487)) (node (lf 206716306915384) (lf 8117423157731438084116) (lf 206716306915384) (lf 206716306915384))) (node (node (lf 12819030159) (lf 126452897726542) (lf 12819030159) (lf 12819030159)) (node (lf 12819341489) (lf 9298239977124063477814) (lf 12819341489) (lf 12819341489)) (node (lf 1135030266232520908) (lf 1022425978204897318) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3293463) (lf 828753594659684384) (lf 3293463) (lf 3293463)))) (node (node (node (lf 188423) (lf 3473751) (lf 104465416306736) (lf 188423)) (node (lf 352291) (lf 139654889177093) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 139654889177172) (lf 44535388872717) (lf 44535388872717)) (node (lf 811083) (lf 6493893502061884063756) (lf 811083) (lf 811083))) (node (node (lf 81605370723237347941498886) (lf 98965106622469) (lf 122059079008326) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 1144014372587618350) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1144052859253260390) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 8191183109130111352846) (lf 811091) (lf 811091))) (node (node (lf 2214797335) (lf 1035926877187244037) (lf 2214797335) (lf 2214797335)) (node (lf 11511308765289616048152) (lf 9298140896832749518900) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12691900403601495359512) (lf 1022421579353014298) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1711436585126035516) (lf 828744798566613014) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 2617548835) (lf 126452763508820) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 1144031966787190860) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465621479638) (lf 11811971120) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3162407) (lf 12616957984) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598041) (lf 3342687) (lf 107764488110136) (lf 598041)) (node (lf 90673421238057828838834188) (lf 1080963973643681836) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 8855473100950141190230) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056363) (lf 936825693675978764) (lf 2056363) (lf 2056363))) (node (node (lf 5436219409) (lf 126450682658821) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 1144031964773924910) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 15234859020) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 82473304375316) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 963870384741597238) (lf 1269787) (lf 1269787)) (node (lf 4228358171) (lf 1144050656874528820) (lf 4228358171) (lf 4228358171)) (node (lf 52233044189211) (lf 124807857881120) (lf 52233044189211) (lf 52233044189211)) (node (lf 3416479) (lf 8117459187627968741398) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414891845003001860) (lf 1117010363385823237) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878448541828) (lf 15033073742) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876195) (lf 1022421581634715708) (lf 1876195) (lf 1876195)) (node (lf 3506485) (lf 7305703376888051138596) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 120957285662756) (lf 286739)) (node (lf 127005875364007) (lf 17047486597) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416069) (lf 139654620708942) (lf 5436416069) (lf 5436416069)) (node (lf 131407143297191) (lf 15235317828) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1006739467) (lf 3375473) (lf 114361826410556) (lf 1006739467)) (node (lf 131403384938639) (lf 1035945568885194796) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 1144050659424665690) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 8191345237617185357836) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 963865986829303854) (lf 10403111059) (lf 10403111059)) (node (lf 93696104703966975552176150) (lf 8855256909476329340980) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038389123694614) (lf 1022425976996937748) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130743) (lf 91269397528596) (lf 16712130743) (lf 16712130743))) (node (node (lf 103364428988556) (lf 1035940071326973957) (lf 103364428988556) (lf 103364428988556)) (node (lf 174826577117230) (lf 1026943872557416502) (lf 174826577117230) (lf 174826577117230)) (node (lf 68725718556749) (lf 1130511269615927332) (lf 68725718556749) (lf 68725718556749)) (node (lf 3260687) (lf 108861986488346) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3211601) (lf 8117504232420335550502) (lf 1597603)) (node (lf 1384615) (lf 139653412601861) (lf 1384615) (lf 1384615)) (node (lf 6107553867) (lf 17047486548) (lf 6107553867) (lf 6107553867)) (node (lf 1117024664420122824) (lf 1022439175700070488) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 9887652990688889487364) (lf 3449251) (lf 8117459212916736180292) (lf 9887652990688889487364)) (node (lf 11879702673) (lf 139653412601900) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353741) (lf 139654889996412) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510795824) (lf 9529720846) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10256777027746147745798) (lf 918833288956182580) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1515577) (lf 981883680853753908) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 1022425977131155478) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114393) (lf 7674737328758622568468) (lf 16712114393) (lf 16712114393))) (node (node (lf 104463940632718) (lf 17046741070) (lf 104463940632718) (lf 104463940632718)) (node (lf 104466222612656) (lf 123158993158220) (lf 104466222612656) (lf 104466222612656)) (node (lf 192420910940246) (lf 1022438072832983078) (lf 192420910940246) (lf 192420910940246)) (node (lf 3277083) (lf 828759092217905184) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1237127) (lf 3227993) (lf 108863462883376) (lf 1237127)) (node (lf 26941055131685) (lf 963865983540641836) (lf 26941055131685) (lf 26941055131685)) (node (lf 59929625468941) (lf 9150566962934502342742) (lf 59929625468941) (lf 59929625468941)) (node (lf 1958125) (lf 666609712812425228) (lf 1958125) (lf 1958125))) (node (node (lf 11745222795) (lf 17046740999) (lf 122059750096976) (lf 11745222795)) (node (lf 1482805) (lf 123156979892270) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 124803965255692) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 8117423154432903200782) (lf 2023669) (lf 2023669))) (node (node (lf 3825410069) (lf 1116991672560844852) (lf 3825410069) (lf 3825410069)) (node (lf 136901614297269) (lf 1080987067951743028) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709622509721) (lf 990876587061379098) (lf 123709622509721) (lf 123709622509721)) (node (lf 1139548161054703804) (lf 90170020102166) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12013838499) (lf 136348368306260) (lf 12013838499) (lf 12013838499)) (node (lf 46734412128323) (lf 1144034165810479180) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709890961617) (lf 1022424879901212728) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375405) (lf 13153894432) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1187975) (lf 3424613) (lf 8117504242315940200504) (lf 1187975)) (node (lf 26941189316623) (lf 981896874993221676) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 9298239994716249522262) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194661) (lf 90169349013516) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456909) (lf 136348368306220) (lf 11879456909) (lf 11879456909)) (node (lf 103915996881045) (lf 1035951071275302958) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544182333624451366932) (lf 1022408384407977998) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16980582645) (lf 738671705165398036) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269907) (lf 123157517230134) (lf 1269907) (lf 1269907)) (node (lf 3422904347) (lf 1144026467752575030) (lf 3422904347) (lf 3422904347)) (node (lf 12765570287955625000986) (lf 120952923586592) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3383707) (lf 8191345243114743496726) (lf 3383707) (lf 3383707))) (node (node (lf 8412526037914533249156) (lf 139652339130454) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 47834058006599) (lf 123159664312398) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 972880880249536572) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 6936804524210208047140) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 7674674288259443916838) (lf 1204357)) (node (lf 8486322024707362447494) (lf 1035953267547095140) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14027399367) (lf 1026938369496236116) (lf 14027399367) (lf 14027399367)) (node (lf 15504023753) (lf 1022438074980466758) (lf 15504023753) (lf 15504023753))) (node (node (lf 1812062219) (lf 3482023) (lf 120958896275516) (lf 1812062219)) (node (lf 8781442908838841073806) (lf 1117012562409111596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434569) (lf 1117018066946818148) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927759) (lf 7674512145478718750734) (lf 7449927759) (lf 7449927759))) (node (node (lf 7748434236364146507923) (lf 123156980359214) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 7896125296833490157620) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881991) (lf 1022438071625023508) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 7674674278363839266836) (lf 16577781975) (lf 16577781975))) (node (node (lf 990895282450497676) (lf 139651668025420) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1564847) (lf 1135030263614505014) (lf 1564847) (lf 1564847)) (node (lf 15101305051) (lf 1022438072698765348) (lf 15101305051) (lf 15101305051)) (node (lf 3227925) (lf 120956614574106) (lf 3227925) (lf 3227925)))) (node (node (node (lf 303109) (lf 3375445) (lf 120957419880486) (lf 303109)) (node (lf 12416589993) (lf 1135039056419192944) (lf 12416589993) (lf 12416589993)) (node (lf 14698504387) (lf 1135032458745249876) (lf 14698504387) (lf 14698504387)) (node (lf 1117024664419893416) (lf 999920070199853148) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 9887797121270329483268) (lf 3375485) (lf 8117540277710028996676) (lf 9887797121270329483268)) (node (lf 1080961229026295952) (lf 139654889177132) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132506252353681) (lf 9150666049822886068324) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 7305658328797149446158) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282175639) (lf 98961684070407) (lf 12282175639) (lf 12282175639)) (node (lf 66524279136297) (lf 139650057011252) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061472918) (lf 1022438071759241238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531563521802424) (lf 8191291198819703324692) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 122058542596238) (lf 117656804573268) (lf 122058542596238) (lf 122058542596238)) (node (lf 12617973936) (lf 1026932871938080844) (lf 12617973936) (lf 12617973936)) (node (lf 15101321435) (lf 16845684774) (lf 15101321435) (lf 15101321435)) (node (lf 3277089) (lf 891813885987192864) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598023) (lf 3391835) (lf 120958090969136) (lf 598023)) (node (lf 26941055082509) (lf 98961281417260) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 1035951073959657558) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941675) (lf 81373255860236) (lf 1941675) (lf 1941675))) (node (node (lf 2214731791) (lf 100064484048940) (lf 122060555403356) (lf 2214731791)) (node (lf 33538661720085) (lf 1026916379263664174) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569875) (lf 1022418279878557708) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 108861181181966) (lf 2007219) (lf 2007219))) (node (node (lf 5973155865) (lf 139650056749063) (lf 5973155865) (lf 5973155865)) (node (lf 136901614297257) (lf 9150611980239078457396) (lf 136901614297257) (lf 136901614297257)) (node (lf 136904298930329) (lf 16845586458) (lf 136904298930329) (lf 136904298930329)) (node (lf 1148555360443678942) (lf 7674674279463350894614) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1351717) (lf 17046741076) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 1117015866581385292) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958095056) (lf 1022435875017654328) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408175) (lf 14496235552) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1187973) (lf 3359079) (lf 8191345261806441168952) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 1135019264605519916) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898083468) (lf 1026943874973335642) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501029) (lf 8117360102938608271372) (lf 8389501029) (lf 8389501029))) (node (node (lf 1204243) (lf 17046011911) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 139653010538542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106587207) (lf 1130512367651176462) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549813) (lf 936830091722489876) (lf 16980549813) (lf 16980549813))) (node (node (lf 14698111123) (lf 1116992772072472630) (lf 14698111123) (lf 14698111123)) (node (lf 1414164371210584090) (lf 981884780365381686) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 122610379350227) (lf 138003608223776) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260681) (lf 7305649328194964455450) (lf 3260681) (lf 3260681))) (node (node (lf 30239321546787) (lf 1117012562409111557) (lf 30239321546787) (lf 30239321546787)) (node (lf 98531217821732469624815622) (lf 125359358771278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13134568224772871192612) (lf 999902478013808700) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3277113) (lf 7231970443788607258660) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 7674737337554715590692) (lf 548869)) (node (lf 88858040197222780681601030) (lf 125359359058020) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 17047486542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 1022431477373730878) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1384593) (lf 3359083) (lf 8117450201319434911804) (lf 1384593)) (node (lf 97318524477583) (lf 119852807913516) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232238784527) (lf 139653010899034) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315497005) (lf 104463000387596) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812127763) (lf 918829990421299246) (lf 1812127763) (lf 1812127763)) (node (lf 31339772796967) (lf 9150666020136072118318) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106488855) (lf 124804502126612) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 6125057704176870785044) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684845197) (lf 139650190983175) (lf 12684845197) (lf 12684845197)) (node (lf 68723570810925) (lf 1008923976489680950) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956933029609626) (lf 1022413883442593828) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 96767358402586) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3440973) (lf 103365233573926) (lf 1335431)) (node (lf 3825541159) (lf 1135032459483644004) (lf 3825541159) (lf 3825541159)) (node (lf 1646789) (lf 1135026961187029076) (lf 1646789) (lf 1646789)) (node (lf 16712081637) (lf 1022435876628267088) (lf 16712081637) (lf 16712081637))) (node (node (lf 10403045515) (lf 3473779) (lf 114361960628286) (lf 10403045515)) (node (lf 62125695688749) (lf 136354475212844) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396576851988690042896) (lf 1135033564967960678) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16175194287) (lf 8117261024846317568014) (lf 16175194287) (lf 16175194287))) (node (node (lf 83418980840614172431630340) (lf 1116988374160179246) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968320663) (lf 9150503893848021368884) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631495) (lf 124804636344342) (lf 122609976631495) (lf 122609976631495)) (node (lf 206716307161144) (lf 103364025614356) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 12819062927) (lf 119855827861582) (lf 12819062927) (lf 12819062927)) (node (lf 17114325175) (lf 8855473083357955145782) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 1022418281623388198) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 990882084149297184) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1613957) (lf 3359063) (lf 7010609521500759752752) (lf 1613957)) (node (lf 3020251171) (lf 1135043454465704056) (lf 3020251171) (lf 3020251171)) (node (lf 42336231399437) (lf 1135039055815114836) (lf 42336231399437) (lf 42336231399437)) (node (lf 892971) (lf 15235530846) (lf 892971) (lf 892971))) (node (node (lf 1171471) (lf 3506557) (lf 118760544075846) (lf 1171471)) (node (lf 3691405347) (lf 1144013273075974190) (lf 3691405347) (lf 3691405347)) (node (lf 1080987069898621072) (lf 9150666050922397696102) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1085498367919390896) (lf 96766553096206) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7896026202252887867526) (lf 123157383012404) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11511308765289750364184) (lf 1144031965176578100) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 66526426865737) (lf 1022408385213284378) (lf 66526426865737) (lf 66526426865737)) (node (lf 208915598770268) (lf 7674539171474529533974) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 19327623184) (lf 15033491540) (lf 19327623184) (lf 19327623184)) (node (lf 13624713411) (lf 1008923977966075980) (lf 13624713411) (lf 13624713411)) (node (lf 14967070935) (lf 1022431476434206768) (lf 14967070935) (lf 14967070935)) (node (lf 3227941) (lf 12348489760) (lf 3227941) (lf 3227941)))) (node (node (node (lf 204817) (lf 3195229) (lf 7674701319752812838968) (lf 204817)) (node (lf 90673421238059478307651620) (lf 139650056749100) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 9150611998930776129622) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859787) (lf 738667307118886924) (lf 1859787) (lf 1859787))) (node (node (lf 5435957261) (lf 15032745989) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740181) (lf 8486466139891008454702) (lf 101716973740181) (lf 101716973740181)) (node (lf 46734814781461) (lf 1022438071088152588) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056419) (lf 122055320911886) (lf 2056419) (lf 2056419))) (node (node (lf 14563877013) (lf 100064618463286) (lf 14563877013) (lf 14563877013)) (node (lf 16711622825) (lf 9150666023434607001652) (lf 16711622825) (lf 16711622825)) (node (lf 9150593986187843141784) (lf 103360737280032) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3162371) (lf 7674701301061115166742) (lf 3162371) (lf 3162371))) (node (node (lf 55528894341157) (lf 123159664312325) (lf 55528894341157) (lf 55528894341157)) (node (lf 918844288368394372) (lf 1144046260438564940) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843875) (lf 12348842040) (lf 843875) (lf 843875)) (node (lf 3375413) (lf 7231871364596804927524) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 8191291207615796346916) (lf 155659)) (node (lf 100617059360931) (lf 138553498501127) (lf 100617059360931) (lf 100617059360931)) (node (lf 4899528773) (lf 139653412601934) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 15235268670) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1646761) (lf 3506539) (lf 8191246184813662093372) (lf 1646761)) (node (lf 96218744414351) (lf 981902372551442476) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364581849158054887438) (lf 9298194960918998990938) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980484325) (lf 8191291194421656813580) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403094675) (lf 95666437783598) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 7527091336166825705524) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 1022420479438716948) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114800375) (lf 90169885884436) (lf 17114800375) (lf 17114800375))) (node (node (lf 14832279693) (lf 981896874993221637) (lf 14832279693) (lf 14832279693)) (node (lf 16980091061) (lf 1008926175512969270) (lf 16980091061) (lf 16980091061)) (node (lf 51133398294605) (lf 1022421580024102948) (lf 51133398294605) (lf 51133398294605)) (node (lf 3162383) (lf 8117414153830718210074) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3408207) (lf 107763280150566) (lf 1597579)) (node (lf 11342766245) (lf 1117019160351539302) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 131956428636244) (lf 1663051) (lf 1663051)) (node (lf 16711983273) (lf 15235416144) (lf 16711983273) (lf 16711983273))) (node (node (lf 13624369291) (lf 3375481) (lf 8191345265104976052286) (lf 13624369291)) (node (lf 11216124826914795094032) (lf 1117018059967332396) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12396716465226405969936) (lf 139654084690032) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1974385) (lf 828740400520101902) (lf 1974385) (lf 1974385))) (node (node (lf 810731505810817156) (lf 139649654759470) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076626847213796245654) (lf 1116991671688085556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 1130500273559961622) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130777) (lf 8191210134026410508308) (lf 16712130777) (lf 16712130777))) (node (node (lf 14966513807) (lf 136347495546885) (lf 14966513807) (lf 14966513807)) (node (lf 12819308721) (lf 1144046258962169910) (lf 12819308721) (lf 12819308721)) (node (lf 1826911) (lf 1130512369261789222) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 891803990382395424) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3490135) (lf 7969876242132420296752) (lf 319495)) (node (lf 11745452195) (lf 139654889250940) (lf 11745452195) (lf 11745452195)) (node (lf 51132727140365) (lf 1008926177660452950) (lf 51132727140365) (lf 51132727140365)) (node (lf 811051) (lf 7674485122781442850828) (lf 811051) (lf 811051))) (node (node (lf 9961593105863934074886) (lf 100064618266629) (lf 118761215164496) (lf 9961593105863934074886)) (node (lf 12282388643) (lf 1008918478394589230) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 1144050660901060720) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 101164599672846) (lf 811059) (lf 811059))) (node (node (lf 3825410071) (lf 1035926879268028468) (lf 3825410071) (lf 3825410071)) (node (lf 12416639157) (lf 1144034164199866420) (lf 12416639157) (lf 12416639157)) (node (lf 12691900403601361141784) (lf 1022425977399590938) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1711436585126035516) (lf 990874387567869974) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 87650737709102135901454371) (lf 126452897726548) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161633475) (lf 1008926176989364300) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212121) (lf 15235153968) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227943) (lf 936856480001851424) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598057) (lf 3514795) (lf 7674737348549831868472) (lf 598057)) (node (lf 90673421238059478307602444) (lf 1135007169977434156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 9298194958719975735382) (lf 121509793800333) (lf 121509793800333)) (node (lf 1663147) (lf 990868890009731084) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 126452763508780) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447573) (lf 1008926174976098350) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995510293) (lf 16845471756) (lf 51132995510293) (lf 51132995510293)) (node (lf 1859763) (lf 6789095454835348815892) (lf 1859763) (lf 1859763))) (node (node (lf 6107127827) (lf 963870384875814966) (lf 6107127827) (lf 6107127827)) (node (lf 4094058523) (lf 1144052855897817140) (lf 4094058523) (lf 4094058523)) (node (lf 51133398278171) (lf 124808529051680) (lf 51133398278171) (lf 51133398278171)) (node (lf 3482023) (lf 108861718052886) (lf 3482023) (lf 3482023))) (node (node (lf 125906229436579) (lf 139652338728965) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878649892996) (lf 125351037141070) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1892579) (lf 1022424880169648188) (lf 1892579) (lf 1892579)) (node (lf 3522869) (lf 7674638258362913259556) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548883) (lf 3227973) (lf 122056797306916) (lf 548883)) (node (lf 6715398561535624495238) (lf 17047486471) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973286981) (lf 139654889177166) (lf 5973286981) (lf 5973286981)) (node (lf 9076870067985174806694) (lf 16845930564) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812045835) (lf 3408241) (lf 8117540273311982485564) (lf 1812045835)) (node (lf 131404458745999) (lf 1080981565829988396) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523156041) (lf 1144052858447954010) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211047) (lf 120955675049996) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013723795) (lf 981880382318559237) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 9150404814656219037748) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110882003) (lf 1022431474555158548) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783975) (lf 7674638249566820237332) (lf 17114783975) (lf 17114783975))) (node (node (lf 120956615032972) (lf 1117004865827602437) (lf 120956615032972) (lf 120956615032972)) (node (lf 12819292335) (lf 1035951071812173878) (lf 12819292335) (lf 12819292335)) (node (lf 1567303803656110156) (lf 1022425978070679588) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3326223) (lf 114359544709146) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 114360350015526) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 139653412855910) (lf 11879653541) (lf 11879653541)) (node (lf 13758980291) (lf 1035953265466703956) (lf 13758980291) (lf 13758980291)) (node (lf 1117024664420122792) (lf 14496325720) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 9887797105876965343236) (lf 3473785) (lf 108864805060676) (lf 9887797105876965343236)) (node (lf 16174686383) (lf 139654083772460) (lf 16174686383) (lf 16174686383)) (node (lf 123709085556881) (lf 9150621013826612281444) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510795824) (lf 7305649321597894688782) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84023517546404981246148614) (lf 98964972617780) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813353) (lf 123157382594612) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191327264458147414166) (lf 1130512368188047382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114361) (lf 8117459186528457113620) (lf 16712114361) (lf 16712114361))) (node (node (lf 122056126677134) (lf 17046290439) (lf 122056126677134) (lf 122056126677134)) (node (lf 12752224440) (lf 1080976068271784012) (lf 12752224440) (lf 12752224440)) (node (lf 192420910907470) (lf 1130525563401519142) (lf 192420910907470) (lf 192420910907470)) (node (lf 3178785) (lf 936845484885409824) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1368199) (lf 3277145) (lf 8117504237917893689392) (lf 1368199)) (node (lf 33538124898341) (lf 123156979630124) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114947140) (lf 9298140915524447191126) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941731) (lf 6051198665889813790732) (lf 1941731) (lf 1941731))) (node (node (lf 783705509597364358) (lf 95666437472300) (lf 8191345279398627213400) (lf 783705509597364358)) (node (lf 33538930286629) (lf 139649654308910) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 1022407284762116108) (lf 14430134467) (lf 14430134467)) (node (lf 2056437) (lf 104463134605326) (lf 2056437) (lf 2056437))) (node (node (lf 5972893717) (lf 1135006071070359604) (lf 5972893717) (lf 5972893717)) (node (lf 12416639145) (lf 1117015864970772532) (lf 12416639145) (lf 12416639145)) (node (lf 136903762043081) (lf 1022438072027676698) (lf 136903762043081) (lf 136903762043081)) (node (lf 1139548161054572732) (lf 7674593214670058078230) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11476983971) (lf 138546787287045) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 1026943874033811532) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764496) (lf 1022425979412856888) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440941) (lf 13288128544) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253511) (lf 3457381) (lf 8191291218610912624696) (lf 1253511)) (node (lf 34637904994319) (lf 123158993141804) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707800064226900869260) (lf 1144046261109653590) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389533805) (lf 6936723446222775697420) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940557) (lf 138547391594540) (lf 14026940557) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 1080987067549089838) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544200348022960848916) (lf 1130494775464869902) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712114405) (lf 792714901499150356) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269899) (lf 1026920779524898870) (lf 1269899) (lf 1269899)) (node (lf 1414164371881738282) (lf 123157516763190) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 12765570287955624935450) (lf 124809334456352) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178761) (lf 120956346138646) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682161262724) (lf 123159933149274) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 56630151028807) (lf 139652338729038) (lf 56630151028807) (lf 56630151028807)) (node (lf 1603340847750594628) (lf 1022435875286089788) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3178809) (lf 7674674287159932289060) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 101166210285606) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1035953267681312868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270279) (lf 139652338729044) (lf 14564270279) (lf 14564270279)) (node (lf 15504023721) (lf 1022439174492110918) (lf 15504023721) (lf 15504023721))) (node (node (lf 9597722763) (lf 3539313) (lf 122058407919676) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 139652607197228) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434513) (lf 1135032465456332900) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927727) (lf 8191020979543525720078) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 1026916381478387758) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 8043699249423435006004) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 1022439171136667668) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781943) (lf 7969822183543728963604) (lf 16577781943) (lf 16577781943))) (node (node (lf 120958896734348) (lf 139651667558407) (lf 120958896734348) (lf 120958896734348)) (node (lf 17114325167) (lf 139653010604086) (lf 17114325167) (lf 17114325167)) (node (lf 139103053766861) (lf 1022439172210409508) (lf 139103053766861) (lf 139103053766861)) (node (lf 3277077) (lf 792723697592205344) (lf 3277077) (lf 3277077)))) (node (node (node (lf 565253) (lf 3391829) (lf 122056931524646) (lf 565253)) (node (lf 1450153) (lf 139654083772421) (lf 1450153) (lf 1450153)) (node (lf 14698504331) (lf 139653278367828) (lf 14698504331) (lf 14698504331)) (node (lf 1117024664285675688) (lf 14764761180) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 9731940491) (lf 3391869) (lf 8191345268403510935620) (lf 9731940491)) (node (lf 1466419) (lf 7527082325669036064814) (lf 1466419) (lf 1466419)) (node (lf 1080987069898653896) (lf 1144046262049177700) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175177937) (lf 8117315068041846112270) (lf 16175177937) (lf 16175177937))) (node (node (lf 14429659287) (lf 963869282075574279) (lf 14429659287) (lf 14429659287)) (node (lf 66524279136281) (lf 8043744285419708792884) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798001593970114710) (lf 1022439171270885398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 114359142055956) (lf 2072827) (lf 2072827))) (node (node (lf 999903581216882830) (lf 119852807913477) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1597507) (lf 1080976068271833164) (lf 1597507) (lf 1597507)) (node (lf 140202833862871) (lf 1022418282294476848) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293473) (lf 936849882931986464) (lf 3293473) (lf 3293473)))) (node (node (node (lf 139269) (lf 3440987) (lf 122057602613296) (lf 139269)) (node (lf 33538393350157) (lf 981883680853491756) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082885) (lf 1080987070233444438) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958115) (lf 7674521151578461880332) (lf 1958115) (lf 1958115))) (node (node (lf 3288473615) (lf 112159112134700) (lf 3288473615) (lf 3288473615)) (node (lf 11363464596172608782372) (lf 1080959575597416494) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 981902380672499858) (lf 1022420478901846028) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056439) (lf 8117504219226196017166) (lf 2056439) (lf 2056439))) (node (node (lf 10268893333) (lf 139650057429044) (lf 10268893333) (lf 10268893333)) (node (lf 136901614297241) (lf 9298185932829023305780) (lf 136901614297241) (lf 136901614297241)) (node (lf 1117015867454570696) (lf 124805575901216) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1148555360443678910) (lf 8117396137233185439766) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 24741763391523) (lf 17046339591) (lf 24741763391523) (lf 24741763391523)) (node (lf 97926090784102505085681668) (lf 1135030265090900044) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709958062288) (lf 990893079735795768) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457327) (lf 999920069864292384) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253509) (lf 3408231) (lf 120958627840056) (lf 1253509)) (node (lf 97318524510375) (lf 139651667558444) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523139655) (lf 1035951074228093018) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315693645) (lf 96766418878476) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 17046757420) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 9150611976940543574062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587159) (lf 1022431474152505358) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443547829) (lf 972858889278324756) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698111115) (lf 1135007169977434117) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 123157516812342) (lf 1548349) (lf 1548349)) (node (lf 122610379350171) (lf 811040) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293449) (lf 90170288537626) (lf 3293449) (lf 3293449))) (node (node (lf 30239724216359) (lf 1135026961187028997) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 126458870415438) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 1022439173821022268) (lf 16443547845) (lf 16443547845)) (node (lf 3309881) (lf 103365099356196) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 8117459195324550135844) (lf 90119)) (node (lf 88859811120682653817520134) (lf 126458870415365) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575462789254) (lf 1117018059967332430) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1892455) (lf 972881979761164350) (lf 1892455) (lf 1892455))) (node (node (lf 1646737) (lf 3391851) (lf 8191237177614407335996) (lf 1646737)) (node (lf 105015240155279) (lf 15033073708) (lf 105015240155279) (lf 105015240155279)) (node (lf 43435743043599) (lf 9150612001129799385178) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177957) (lf 8191237151226128269324) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422740499) (lf 95662746484741) (lf 3422740499) (lf 3422740499)) (node (lf 34638441930791) (lf 1144046258425298990) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232641470487) (lf 1022407285298987028) (lf 52232641470487) (lf 52232641470487)) (node (lf 7986798679) (lf 7231862348601457147924) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832328845) (lf 139650191646774) (lf 14832328845) (lf 14832328845)) (node (lf 1548469) (lf 8855401025763917086774) (lf 1548469) (lf 1548469)) (node (lf 9224362949183415074970) (lf 1022418281489170468) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260685) (lf 7674674281662374150170) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3457357) (lf 7674701309857208188966) (lf 1597575)) (node (lf 3288670245) (lf 139653278367749) (lf 3288670245) (lf 3288670245)) (node (lf 14564335817) (lf 139652607197268) (lf 14564335817) (lf 14564335817)) (node (lf 16175112393) (lf 990906273875329104) (lf 16175112393) (lf 16175112393))) (node (node (lf 11476787339) (lf 3506547) (lf 8117540274411494113342) (lf 11476787339)) (node (lf 62125695688745) (lf 138553498501164) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901283135817486237712) (lf 139653413601382) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718439) (lf 84671925010446) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182981059645284720644) (lf 1135002771930857477) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 7010591510958326464662) (lf 9298077846437966217268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976631447) (lf 1022407285433204758) (lf 122609976631447) (lf 122609976631447)) (node (lf 1693419988264353848) (lf 7231979442191768993812) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14966546575) (lf 15033491534) (lf 14966546575) (lf 14966546575)) (node (lf 17114325167) (lf 1144040761403949110) (lf 17114325167) (lf 17114325167)) (node (lf 16980386013) (lf 1022420480646676518) (lf 16980386013) (lf 16980386013)) (node (lf 3227927) (lf 999889283538255904) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1105927) (lf 3408215) (lf 103365904662576) (lf 1105927)) (node (lf 368683) (lf 139654620708869) (lf 368683) (lf 368683)) (node (lf 51132458688525) (lf 139654083772500) (lf 51132458688525) (lf 51132458688525)) (node (lf 909411) (lf 16846143582) (lf 909411) (lf 909411))) (node (node (lf 9961448974183116652550) (lf 3539325) (lf 8191345269503022563398) (lf 9961448974183116652550)) (node (lf 12282405043) (lf 7896026214343152943150) (lf 12282405043) (lf 12282405043)) (node (lf 8855446076609772716176) (lf 1144046262183395430) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974947) (lf 7305739393590442262542) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 1026919680013271092) (lf 1253401) (lf 1253401)) (node (lf 94300641405253634983526424) (lf 1008926175378751540) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426865689) (lf 1022413882771505178) (lf 66526426865689) (lf 66526426865689)) (node (lf 208915598770236) (lf 8117261029244364079126) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 158331889188880) (lf 125353251864660) (lf 158331889188880) (lf 158331889188880)) (node (lf 14161584323) (lf 8855401037858544992332) (lf 14161584323) (lf 14161584323)) (node (lf 17114587355) (lf 1022435874480783408) (lf 17114587355) (lf 17114587355)) (node (lf 3260709) (lf 990895278289027104) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335889) (lf 3162463) (lf 8117423177522647384120) (lf 335889)) (node (lf 90673421184014633310388236) (lf 963870381587218476) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724033677) (lf 9298185951520720978006) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859755) (lf 792710503452639244) (lf 1859755) (lf 1859755))) (node (node (lf 3288604689) (lf 125353251864620) (lf 3288604689) (lf 3288604689)) (node (lf 103915996995749) (lf 8855401021365870575662) (lf 103915996995749) (lf 103915996995749)) (node (lf 51133264076869) (lf 1022439170599796748) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056403) (lf 675621310113693716) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 100064484294710) (lf 14564139161) (lf 14564139161)) (node (lf 16711622809) (lf 1144046258827952180) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867454455960) (lf 124807186710560) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3195139) (lf 104463671476246) (lf 3195139) (lf 3195139))) (node (node (lf 88253503491431971867082756) (lf 123159664713814) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 1144050658485141580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811075) (lf 15235219512) (lf 811075) (lf 811075)) (node (lf 3424565) (lf 7305658340891777351716) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 114360215797796) (lf 286731)) (node (lf 127005338427555) (lf 138553498591356) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416071) (lf 1117024657037197390) (lf 5436416071) (lf 5436416071)) (node (lf 16577781927) (lf 16845881406) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379454317793767374980) (lf 3539307) (lf 108864268189756) (lf 7379454317793767374980)) (node (lf 105015105904783) (lf 123159664312364) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929465358) (lf 1144040763819868250) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676941) (lf 114358605185036) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 95666572001326) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 8043600170231632674868) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 1022421578950361108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 6936723450620822208532) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832607381) (lf 123158993625164) (lf 14832607381) (lf 14832607381)) (node (lf 1564735) (lf 8855419040162426601526) (lf 1564735) (lf 1564735)) (node (lf 68725718605909) (lf 1130507971080994852) (lf 68725718605909) (lf 68725718605909)) (node (lf 3211535) (lf 103364428267546) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3457359) (lf 8117459196424061763622) (lf 1335443)) (node (lf 11879653543) (lf 1135033558256893957) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 136354475212884) (lf 5302231115) (lf 5302231115)) (node (lf 16712081609) (lf 16846028880) (lf 16712081609) (lf 16712081609))) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 120959030493246) (lf 7453250302387237781643)) (node (lf 11216124826914660876304) (lf 1135032458745249836) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085556937) (lf 1135043460572610680) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657386792662171728) (lf 936826793187606542) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1237015) (lf 139649654775854) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1135006070466002996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068439) (lf 1022418280549646358) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130745) (lf 104463537258516) (lf 16712130745) (lf 16712130745))) (node (node (lf 14966841495) (lf 138547525812302) (lf 14966841495) (lf 14966841495)) (node (lf 12685090993) (lf 1144050657008746550) (lf 12685090993) (lf 12685090993)) (node (lf 52232909938767) (lf 1022431475763118118) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162395) (lf 990883183660941344) (lf 3162395) (lf 3162395)))) (node (node (node (lf 581639) (lf 3178841) (lf 107763951239216) (lf 581639)) (node (lf 11745452171) (lf 139654889177095) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 8486484176279750525014) (lf 59928820162573) (lf 59928820162573)) (node (lf 614443) (lf 78074720927756) (lf 614443) (lf 614443))) (node (node (lf 9731956875) (lf 9060384773) (lf 8191345275000580702288) (lf 9731956875)) (node (lf 12282388627) (lf 1144026467215704110) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 1144052859924349040) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 8117414147233648443406) (lf 679987) (lf 679987))) (node (node (lf 5972893719) (lf 1035926879402246196) (lf 5972893719) (lf 5972893719)) (node (lf 101717107974313) (lf 1026943872423198772) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622509769) (lf 1022431474957811738) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711436585126035516) (lf 10066591766) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 11208532131) (lf 131948912214021) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 9150566957436944203852) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212113) (lf 16845766704) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260711) (lf 972885277557686304) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760605869320014184452) (lf 3375461) (lf 8117459206319666413624) (lf 79791760605869320014184452)) (node (lf 1433647) (lf 139650190983212) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1144040763551432790) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023323630321834) (lf 9395503116) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456911) (lf 126452897726508) (lf 11879456911) (lf 11879456911)) (node (lf 101716973625493) (lf 1144034163797213230) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200349672429731908) (lf 1130485979371716622) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1728691) (lf 7674539170375017906196) (lf 1728691) (lf 1728691))) (node (node (lf 6107127819) (lf 981884780365135877) (lf 6107127819) (lf 6107127819)) (node (lf 4093992987) (lf 1008918478931460150) (lf 4093992987) (lf 4093992987)) (node (lf 50033349713947) (lf 118753900298272) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 8117504223624242528278) (lf 3514795) (lf 3514795))) (node (node (lf 810740302977712260) (lf 139652339114070) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1630279) (lf 131948912214094) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 1022425979681292348) (lf 1859779) (lf 1859779)) (node (lf 3424567) (lf 8117360116132747804708) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 8117360117232259432486) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 17047486599) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 981902372551442516) (lf 5973352521) (lf 5973352521)) (node (lf 16175128805) (lf 1022431477910601798) (lf 16175128805) (lf 16175128805))) (node (node (lf 2885787659) (lf 3441009) (lf 118759872987196) (lf 2885787659)) (node (lf 7010555477762724118670) (lf 139652338729004) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434573) (lf 1035953273654001764) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 666610812324053006) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 981880385338818606) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 9297978767246163886132) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 972858890016981012) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 96766955749396) (lf 17114783959) (lf 17114783959))) (node (node (lf 120958896783508) (lf 1135019265209892940) (lf 120958896783508) (lf 120958896783508)) (node (lf 1564855) (lf 1080987068085960758) (lf 1564855) (lf 1564855)) (node (lf 123709890977997) (lf 1022431475628900388) (lf 123709890977997) (lf 123709890977997)) (node (lf 3178773) (lf 118757591285786) (lf 3178773) (lf 3178773)))) (node (node (node (lf 106501) (lf 3260753) (lf 118758396592166) (lf 106501)) (node (lf 12416524453) (lf 139653412872294) (lf 12416524453) (lf 12416524453)) (node (lf 14698520779) (lf 1080989262411497556) (lf 14698520779) (lf 14698520779)) (node (lf 1080990369708572840) (lf 15235481688) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 8191291225207982391364) (lf 81000834017446539126980612)) (node (lf 16174686377) (lf 1135043453861691436) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579089) (lf 9298194966416557129828) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194321) (lf 8191093037137563779086) (lf 16175194321) (lf 16175194321))) (node (node (lf 10256777044238889312262) (lf 98965106835508) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 31339772813337) (lf 1080962874132299828) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571222) (lf 1022431474689376278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641107641) (lf 108861583835156) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 122058542629014) (lf 17046757454) (lf 122058542629014) (lf 122058542629014)) (node (lf 12752224432) (lf 139651667574860) (lf 12752224432) (lf 12752224432)) (node (lf 123710025195735) (lf 11140882470) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211553) (lf 990888681219162144) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1630343) (lf 3342681) (lf 114361021104176) (lf 1630343)) (node (lf 33538124898317) (lf 139649654046764) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827885064449117683724) (lf 1144034166481567830) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056429) (lf 7231790286609372577804) (lf 2056429) (lf 2056429))) (node (node (lf 1187857) (lf 95666571690028) (lf 120960775323736) (lf 1187857)) (node (lf 33538930286613) (lf 981880382318870574) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 1022408384273760268) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 107761669537806) (lf 2007267) (lf 2007267))) (node (node (lf 3825475609) (lf 139650056749061) (lf 3825475609) (lf 3825475609)) (node (lf 12416639129) (lf 1135030263480287284) (lf 12416639129) (lf 12416639129)) (node (lf 136903762043033) (lf 10335576090) (lf 136903762043033) (lf 136903762043033)) (node (lf 1139548160517701820) (lf 91269531746326) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12013854883) (lf 138547391594580) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 1035951073288568908) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976714764496) (lf 1130512370469748792) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457325) (lf 990906273405468704) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384583) (lf 3506533) (lf 114361557975096) (lf 1384583)) (node (lf 34637770711055) (lf 1080976068271767596) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 1144050659156230230) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194637) (lf 91268860657676) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027202705) (lf 17046011909) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759972) (lf 1117015864568119342) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544200349672429617172) (lf 1022420479036063758) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16712114357) (lf 828743699054985236) (lf 16712114357) (lf 16712114357))) (node (node (lf 1794203) (lf 1035927978779656246) (lf 1794203) (lf 1794203)) (node (lf 1414164371881738266) (lf 1080963973643878454) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 12765561280206010400794) (lf 122052435230752) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211529) (lf 828746997589868570) (lf 3211529) (lf 3211529))) (node (node (lf 1026919682362613892) (lf 1035947767908483077) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 56630687948871) (lf 123159932780622) (lf 56630687948871) (lf 56630687948871)) (node (lf 1603340847750594596) (lf 990895278759051324) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3211577) (lf 8117396144929766834212) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 7231970444888118886438) (lf 1597573)) (node (lf 1384489) (lf 1117018059967332357) (lf 1384489) (lf 1384489)) (node (lf 1646791) (lf 123159932780628) (lf 1646791) (lf 1646791)) (node (lf 16712081639) (lf 15235334214) (lf 16712081639) (lf 16712081639))) (node (node (lf 10403029131) (lf 3359091) (lf 7969876249829001691198) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 125359358771244) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418185) (lf 139653279383652) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449731119) (lf 81373390077966) (lf 7449731119) (lf 7449731119))) (node (node (lf 46732801122323) (lf 1035923580733145134) (lf 46732801122323) (lf 46732801122323)) (node (lf 100617327796375) (lf 1008918478797242420) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 1130525562193559572) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 8117396136133673811988) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403111055) (lf 139651668041804) (lf 10403111055) (lf 10403111055)) (node (lf 2089151) (lf 9150611981338590085174) (lf 2089151) (lf 2089151)) (node (lf 14832853197) (lf 15235055652) (lf 14832853197) (lf 14832853197)) (node (lf 3293461) (lf 828752495148040224) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1155205) (lf 3424597) (lf 7674674293757002055728) (lf 1155205)) (node (lf 1515689) (lf 139654083944560) (lf 1515689) (lf 1515689)) (node (lf 1679437) (lf 1080990361923141716) (lf 1679437) (lf 1679437)) (node (lf 909421) (lf 15235514460) (lf 909421) (lf 909421))) (node (node (lf 13758472331) (lf 3416479) (lf 120959433146436) (lf 13758472331)) (node (lf 3691421747) (lf 7896017207143898185774) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229187940496) (lf 9298276031209849946212) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16175177905) (lf 91268994875406) (lf 16175177905) (lf 16175177905))) (node (node (lf 118209782161559) (lf 963869285364187188) (lf 118209782161559) (lf 118209782161559)) (node (lf 66524279119913) (lf 1008923976355463220) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777753) (lf 1130525562327777302) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 8191345242015231868948) (lf 2089211) (lf 2089211))) (node (node (lf 158331889188880) (lf 15033073669) (lf 158331889188880) (lf 158331889188880)) (node (lf 4765294659) (lf 1117004865827668044) (lf 4765294659) (lf 4765294659)) (node (lf 15101321431) (lf 1022420481317765168) (lf 15101321431) (lf 15101321431)) (node (lf 3326241) (lf 972878680487821344) (lf 3326241) (lf 3326241)))) (node (node (node (lf 204805) (lf 3473755) (lf 8117414170323392626744) (lf 204805)) (node (lf 33538124849165) (lf 123157382332460) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082829) (lf 1117015867252473942) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056431) (lf 82472767504396) (lf 2056431) (lf 2056431))) (node (node (lf 5435957263) (lf 5637505029) (lf 5435957263) (lf 5435957263)) (node (lf 11363464596172608782356) (lf 139649654358062) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 51133264076883) (lf 1130511268005314572) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023651) (lf 114358739402766) (lf 2023651) (lf 2023651))) (node (node (lf 12416393367) (lf 918834388467810358) (lf 12416393367) (lf 12416393367)) (node (lf 12416622761) (lf 1144039661758087220) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627905540248) (lf 124805710135328) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1148555360443547838) (lf 101165136543766) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 29140078338083) (lf 17046757460) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926681079912863791333380) (lf 139653010784332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709823844560) (lf 1022438074040942648) (lf 123709823844560) (lf 123709823844560)) (node (lf 3522863) (lf 14764703776) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1384581) (lf 3424615) (lf 122058139484216) (lf 1384581)) (node (lf 105015240155307) (lf 117653516173356) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232238784583) (lf 1080987070501879898) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693613) (lf 8191183108030599725068) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812111379) (lf 810743599364210734) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424645268) (lf 1144039661355434030) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775721031) (lf 1130525561790906382) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 990873288056242196) (lf 2023543) (lf 2023543))) (node (node (lf 10403094669) (lf 1135007170581987382) (lf 10403094669) (lf 10403094669)) (node (lf 4094074925) (lf 1026920777310175286) (lf 4094074925) (lf 4094074925)) (node (lf 122610245001371) (lf 1859616) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 8117315074638915878938) (lf 3326217) (lf 3326217))) (node (node (lf 56628540153895) (lf 139652607197189) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023044291) (lf 131956428636238) (lf 127008023044291) (lf 127008023044291)) (node (lf 16443547813) (lf 12617277500) (lf 16443547813) (lf 16443547813)) (node (lf 3359035) (lf 8117423166527531106340) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p35829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36ec68182731b9d47361cb821aa397156c707c4bb011d363e707838f0771362e32f8aaf0d8a18bc6c583591b1e0e3c335865f23960a740789114a3971cfc8e583911615472e39f8bb09b1f1cfc5284d8b8c6223a41b185f303ee1cfc55d8b6d06fe07946c583a91b1d1fbe45987ee914722cc45186d090a722ac42951c98f6a471e45b878ca38b070442991c391561ee28dfc7410e7e325460a85af18f12abe3178aaf0dba1b548df873aa383220440251bf8e7e29441b38b5a955f1cfc5578cb29a470e445d8484b8e0e14344258608955f18bc318873f14a21d0464a86c30ab615440478c79189603cc55785cd1c8e2d762d78c14955f1cfc3a08c950cd211dc7208a618b1a2fa2515c833144b22e43c1494987060e0446c48e98c4a18bc31888e916ba28ac5128aaf1c060ae44a44a2591d22d74515865f0d8a28947018363070229824a4c363129244541c0894692930e044a44a259446289404784bb193923a65ae8a2b0c5e23a2557ca23144a2d6a474ce0311d20dfc1c08aae91d31ba436a8a6105f201044748a251a4523a61c1804111d2348e5ad83ba96bb28ac37486dd0daa189470183670e7637a40b282f91a460b5c530cb5d070629828dcc78311721e92515c73f0c4a1b5436e91b90c6218bc39d8c9f0e7e28ac514865f0ab646cc5ad84bb0d8946f641d84f08f7b1f8c0e488690f7946ee3e18776a37318bc11f86250cbe0ebc36291b90e7e0d9c8d951b98e7e12ec64f477b8ef6048c448879ca2a301bc8a88854a36b46d43bc51b790a646d645588348f8b22ac3e251b3945228ac04751af81e2023a5b2c167011d2d6e15c82b7011d15862b090e496ab134c1e5840094c71d042c285830cc246ba404c809101e218a442c73f0e2a1a9c3ae48499166212222bcb5516d21a4459291b316aa2da453182470d1a2d6c2f18691164a1a245b28671165a1a5c24b8651110a2324437882311261ad459c83db0bf6096c22b51ad81ee023a8d4c80f10112d565aa8a62a2e71fc4440c89b110143a62e090e896ab46d446488bb070619c48d49173164a16445aa8b490b7646b28afc65122be20128dac7ff048e0e0c32b865316d646d43b091ab071e457458a51b58b822d528d9c42f165946c688488baa35f1b843b151ad8cb2195c2c581770b0946ae32b8653074a18d28d4c6710e89469e1fb8e1e9057232441551638bca458a8d2c6650dd6161a8d1c3f70c1146863448752a33f1094047519d8f6a1ebe45b87aea3371eec8ccd15100dd1fe645587f88ffb21a43fe5197899e143a8cac6110c71464e09d808e8ee71dcc3e951918d4a1b12445c88b0ca1463e351875aa31b16643aa86d90b0142a638b875a917b13a4854476b8ed622f28c5c4970d6946263b9918791761d1a42cc8590ee622ec3a25185919221628c1c6a30ec1158632187448abb157404585608a771c7c0a183308a6b14ec37085348c1b1794306474f8d021d3a8c0c3a30eb945fe2f685f1042d45f61ab83b4a2f71dcc4428650910f16fc2ee47db8ca209e444388bf0fb545e63a688618ca222ec46488848edf1dbc430485b917e216a8bbc439086a00d28bac5ef0be200d28b9c6910e8e2da28b8c4d30b8a16228b7c8c3104f226c413516d8b461a443ab516b8d6245a645e88bf11292006266858d0ae11db624982a50d69121e38f8143065509ee2f28801100a1dac3b687db10fa222c13d84870c191f7e377853c890f121c32847718ee21f7a43fc8b310fd459e1248278a2cb090c1528278a1db43b4328516387ee1832425c8811136212a8b0c65110be457e44d888aa2bb0b0c1ba515b84920b0c1bd5159899614328abc57108b221644648822a2ab216446488ba8fbb226c3ee5153821604b28a8c8910ef5453e1e1840285ff010c11681cf03e50bd617a86db05fd453602a822f050608528a5c15101fe04840e191498f32451e45c87b6a28b134c2c1514381c206fa8a0c111021e1bc289fc2c70655437e38e90dea27b106c260513b8082058c047452b8c22107c29546138bda184c3375139839e07c40f786fd05f144de0e781f0a26b015c1e48400a1bb43742038419083611c2899c167085644c2295c0550a5544c602a8231011d44be00780010452079a2bfc57f0cdd14ae10c80330809149629585250de144b620d84c4a257015c20f808e8f8722e43e1512780aa449a894c22d00aa073c10c512784320074047512580aa08bc10d481b916e206a891c73f0e1a446a890c4af011d447e2e085d8a23b22ec3a6511b8d560e743ae51198e7a1a3437c8752a22f1cf42d3838b0de61d5288ac36506ce023a889c429011d4446887874d11761dcc3ff889f06ea1934368510f8c8219143688375221b228c4598802a217020c2af417d905219443b7888c82f705ec0be8034a21323243ff44c3827606ea25ec4bd010e130a883c143037943868708588a1df178c33f90eea20b050c29b5103836e0a1c0da51018f4e22ac3c850ff8546099287ec741086e161a87dc143036d43e639e8691086e1d6436c8586a1ef0d8c17c50f58d060e143a350f3917e2002878c2c106e943be0f285faa1db22fc44350eb8d021d1a874c73f073e1d82873c2c306f14396266858f0ae1438e1e184190dea0fa2870c4d909b600d286fc5ed0d52084c30a50dd8792102231ac7190ec518ce319808d0c69) (ReplayFast.packedGroup 6 0x400638885370db21cea7e1c13d0aae1c4429a853708360f2c2014fa78bbe240e2ac89029e0b155c29c4f019f4e3c0416c8fc29c2b3bec74b84811df11ffe03b802503e50d76029805506610906389835d02760caa038c043008201c412087d786fa25241b182f4848301040218f050cbe1f5c89180710c4a400470a8a2900f601fc03e861f0102449c15a86a522460e6c14c82410cda178c341898312b228d415f870903ca17dc8f28873119222cc3ff889f1182439c368874d02d615b4264858b0b0e280270ac7d7056a3852800c7d7224623e270ac35913530e541dc47d78082010c78287d6929b0e444c1494791b60e4446a48ed8bca1a7438491f291b323b446d88d50bca1a743848203049247323ebc65f11b2479c3eb8958926b1c4c70a48ff885e45e23ebc65f11b2479c3128a290cbe236447f91e70fae24b41c889348faf197c038894911b223fc0f2894712020d6412387d6928f079403886830cbe479c4a482430582260c1ac89470bc61f543ec88b3101e21cc3f388c70bf60b8c3a684ed13b51f5e34187471186226c3eb8947a1fe0ee249ac04303ca400247fd1e711f1236603889490c4a0e3c46c861f135223fc4a3894d0cf60924161837504061c2434e827b126926a6038894911b2187c1c7862523de1a0c8f8891d1436090c87882030e121a7413d89a8a3e301c44a488d923de0afc1c781e523e201c44a491ef03ca1a0c1c790f10ffe23248f251f38406182a46cc8d923e624c41cc8958a3e71a0c1c78625072e25d448090f11fe7178c0f287ff11923fca8f8c24706ea1ffc46491eb12191dce3b987fe91b323648f7c38f0c4a235447390f10cf646228f6c6d90a321cea8f5c67b0bc621bc3f288bb0bf60b8c276874ca3d319ec3a351e78e1a38ba8f2c5e31fe721bc2fb4f519fe63d441858fe2a3c70b7413287e98fd2478644d87d6a3bf3ff479282d920c547760f28ff8a3b700fc02284b308f5476621990e4a1e3092487851d7854609e28eac1e51ff920be44d882ea31346243ff4d2d89d634b28e9c2d10de14746124839106e901c603891231499344602080431e09228616e887590ea226c3f440718c3e0104038801d008601fc49482171a2222844aa8f0586c636861c382f49143187c518869d008a189451185e30082010c6d0897f0e12080c15f8fe51e0a182c43e88bf11421b4427289d69b43189451185e306b247441dd83b911ea0df41c7867f048617dc1608da110f147462f182a311ea19fc12185f710e622cc3ea837f04c9473e13291c390e622cc3ea4d118c3e28c4494869d0c4a288c2f180410086473c4aa86f706c6344417a82fb12fe0df415e8709040623d430582430722470a8e7c6251446079447a51cd8c16470e8e08374a37f198c36251bb8fba2012886d10d0da134460208043058e34428dac1e51b1133ee67d806e9c7301bc67d80ba9c5f1a8c3ae4e218db61b4c70ac359072e0ca26f1c3591baf0e5c1dc4da1a3520dd2474c5c9231d197e32f873f11d21b0c47c803f0086337a6c9c89b10e9337e6e78da104b633b2474c65f007e0114474873f0cd211d452689db0e7e337c4cd4d1186b20bea66fc67b008200fc02180450bc61ba436a83db0b2617d466f8d111b2621cc45988c10e9a0df412f82db05fa23623c6c049116e1e340644dc98f76071a3bcc8ab0ef201ba6e1c839038220343df4db5895646d40374ce980de46ec0f346e790e622cc460466b82be023a32fc66b0dce197c362862f0e821cfc36e86d505722d6c88a873b0aae156c6744dad8506085a677c51b0a4206ea557c84f0f4722dc3d149038ab6023a373c05100ae240c39c8aaf19de1b9a6c5c8bf11421b42677ce2f1c42120468146e78dce014c02b86dd0a72268c71c85051c412abe0298d4092070154029873f0dd21b7419689871a82240c1858de8920701546dd466b91d22abc3178cef0dba1b54481873b0d8619ac88a477b8ef601ba69fc1c11a6b470c3d3466b9c72373c37386dd0cd6197c029805100aa015c6a08d031b760a6c710853904e614144894d2d99fe048c428879991721e62677c62f11d22abc48180f5097612dc6774d2b8702299267fc4150a9933be2f98e3919de33b267dca250eed33d63dc81c899df1d041f685ab1c2a390427384511771240e2f98741120603d425d84b707da16ac7208e1519da11447238bcc92071ce436186310cd6197c6c5855b0ba215448e5912b00a6014402a829b19ea240c6968d3f19de34d413984891211240e028890319f634ac67f490399ea014c36e86e900aa0cb432f866b00a20a6c6d68d2b1bc6240c6e44d2b8a1234aa6d6c0530dba1ba402a832d0cbe19ac028829b1b86240c6eb4d2b8e7e27ca67ac05500a2014c67a8d2b1b5a36d428484891345451e60f85931799391e2c8858f1771362e6c5865f00a219ac02a829b00a61b74374832d1bd2373c6a08d031b76240e18582731205363e07e81329b171d0439f808f0aae33a62e58e470e7e33a46bdcc050b5e318a674c7410e7e3212557c61f0c6218bc32f8aaf0d8a362c6744d1f99062f742c68c3099d3363c1cd86dd0daa1cec39f8a512396473c8e680f1011e051c2ab8165237e03c43a0873f01aa12fc2e58091013a10fc6e48d7b1a3e33a40738039016a1e0e0df91470f05473e8e58af8a39b363c39f8a51239a)) (q (ReplayFast.packedGroup 6 0x1a0453b4aab8cf61a0c5554573899a15ca949c3db0bf51246219869f09214a462a89282a51f192c2b852758d0649d2946c70d0ebd4a2e04e8034a4d31aac93452898d061d12943c70f0c294a163879278a5071c4493c52818e1a49e293fc5430a1d49f62a184eea4f71a0490e52798dee0d8c39d4a778d0629da93bc70922e7080c4769173061d49d61c2874ca4e7179438488a29b5b1a7c6d652718f8222ea937c6cb1115466e8cd81bea4db0e1c1da526b811a02242b3522b8bca1c249154bb5886610c45da50f78dee43da934c39d0ec5499e3cc8774a4cb020c2b35263848e0b041bc526190d6200a92fc4cb09dd497621b859f0b0d496e3b58744a4b319ec3a251ed886e47b292bc5970bb549561e383e4a4a71c54353875aa4a30f6c33e84cb2415493e1c58756a49b41c42828f5ea49714fc391524983a607ba923c84311890a76078829ca48b0f0c200524387b613bc22a8827108148b6381854321ca48b442e5241899e150c8b252178b46485a91fc6a70e2a1854119863ca47b3f6491dcfd509023aca91cc233042948de2758f42a46b169c2ea523387ba206403752318d1a1be43a844af895e177a917c8ab0e462114456522d90d61c8a915c76f111145961ed9164a4531bcc215873aa44f1dac4575225847e18da911c29d053e093410c5221899e150c872921f8a1a212442e4575a43a15d21bbc2c106ed47960f291e48fc71ddc3f182ac9f8719f47e151658b1a4594400521da2aa1d3290dc6830e9948662d285de8ac3216c3b58560a42f1a443a852158e1a1d6a909c38b0ea948461c5916ca41f0acc158808ea41b0e743558760a41717d4904c4ef240f210c43b52058d021d12901c71721f148068aa874890b31a042c8885923f547fe3488752a3fb16a43488756a3f7133c2c891f5886215c28f6c5970b01123e417848ea3cf230c3a651cb846a07da8d1c23d0c6d46362669181886615c28b2c4ef22b720fc42e51398eee1f8c15750e78b6e43862698580a1bb0e2c3a94fc387b617d2782c67b0e9938e62c785609b5b090c4454d8f87861012474c5430e452006218880091b3251c46c427b8d3e09ea464c04f23e922fe01b8e38917301d47e1484b8bca212a45bc4b9239522ce3a090e09163010c89c48ab8e0e468a454c7412319229e02b90dc914b1c7c873489f8dc247b244dc73f230122660258d8e91231cfc474488f80aa36b2446c7111e0921ee34c916490e30e448ad44c3872e130a2fac5e30be9048601c81208c13179430441e9807607a20f5c03b03d5079e01d81e687bf00f41ef43dd807a0f721f0c03d07c102de01b80b6817300dc05c40b3806e02ca05ac037016902ee01b80ba826b012c09a4133809604ca09bc04b026d04c60258130824b00e409240c78092031a065c0490195032602480c8819b01240664207809a081a102c04d0409049e01c8126824700e409143fb809e0fea1fcc04f07f1182e2f2860a907b22fc41e486d917e21c23e0c8c90f812116464887a906f232442240179122005a40bc891102d1f3e44887ce8f8f22443e3478791221e1a3f0c8910fc11e4e4488792903f224441b48159122207a407c8ab10291f3645587cc8f4f22ac3d3479b91561e6a3f9c80f0fe51fb640787ec8fb3203c3ec43c190da0f02426c86d1099210e4368842905321b4414488b9136222a439c89b113121ae45988b08fcf22cc3f3483f916620fa434c8b310e52036406886a9033203440c4857901a215a41cc80d1071208640688208fc721a43f147d190d21f423e4c8690f911d9e45c876690cb22e443248139172204a3b2c8b70ec9219e45b8866901722dc40547cb916e1f2a368c8a90da1222645386d09023229436847c1913e1b42328c88f0ca11dfe44686508efb222432843c190220f020e6c7c1039901be3bf806e8eef1df403747758eee01ba3b4c77500dd005e3b480168ecf1d9c00b45f78bc617da2fcc5e30bf117ee2f185faa24f015c89351db8e7e479a717c73f1c5d468634591da8cbf1cf432f4b5580ae2d528c1c73f2305463e39e91a0a2e31cfc8c750a98e7e42a28a9c04122a5453e02b914ea2db1cf48b651458e8245c289bc7412289446e11691368a5708cc29550f98e7e446a10ac0550429085e02a82168433015410c421d80aa0872202c0570809102602b84088807015c201440180ae1002203c057080d1d7e39f875e8ebb1cfc3ae47618e7e1d823adc73f0eb51d8e39f87628c6b1cfc31a421b80aa086a0f8c04303e116163a085848b071d042c145898e8216222c0c7410b01161e3a085868b3b167487c47558e7a1d520ecc5f103b10f3e2f783ce81ab014406a46158bda18520a2c0530289030e01f80c2825b010409641ef808607ba0fbc04303ed07ce02181f283eb010c0fa43e7808a0f9a1f2c04507c90fae02283ea87d301141f443ed808a0fb2302c5eb0c091d6639e87588eaf1cf43ab47538e7a1d4a3a8c73d0ea11ffe02187fea34b1d048d2517f80aa45fa871c04521c547e612e82591ce51d963b28016a3eb03ac8fa51f7870e0eea8fac40f1b6947ce054866ea3e31bc408d91ee89af135426b8034a3df199c8f74d2d82aa00f469651ef8cca02bc8ba51cd865206bc1965179833a065c04f80c2a24f0f24201429b80a2015414d51058cfe079413250ff80ae14d2873c5bf2209) (q (ReplayFast.packedGroup 6 0x4f8e210846307c94f8604d80c690db17dc436887c868b055c1a253df80a6044c9eec17522e9341e6838d871ba20b6c6854cfd81b633f29edcd0502aa35c29ecc6d70ea54f5e22580e501754f5616b815302414f4e0a493d181fa04c29e7c2db25794f360ac81511a314f2e07093c9812a02ca96cc5eb0be24b629e3c1650acd341e9e38d0d05aa341a9e3c2d705b236229e2c03d00763642674c1cb19d14f0e07080e919c14f061778dd299e701340248cf2a77f027406a53bd82ce10742b353bb8f5204ca9dcc6c324494ede07f8d2ca76b222c4028378a767209c22c4e3382662abc2a44dd981c202543c180b29ba717ac2f88e3299b737646e9844b19b54ec60a58132a75f013c0258d32a75b1b7c37585ed0bde100c29c53ab885618e29d4c5eb0be207d2905c67d07b6482a9d3ce1309d638da6b4cd6909d635c29d2c5eb0bde0fa29d1ca2501654e7e2f585ed00f24e7603b8636a72b03d425f4e33846e07ca70ecd631aba0b646824d3d9c3a38cc2828d3c9193120446451958bd617b48a8c08b011218da3d0c4290d8617fe07b84c48bfb1be43ac405980960164751431fa2a215220ebc1d705a10bfe0b08521028901660278edb063e016420f86fd0dee013475f804f232a3b6a02dc1610a4210742b14059863e013c76d80591dc20584290841d0e66158a02cd1531d3e013475f8059063a3b3418f804f1db60bfc2758ed70832016a17fc04d1d7e24ec16c8eb90bfe0bfa02dc31f009e016c76d4059863e013c76d939f00b23b5c02dc5fd274101669d18e9f009e3b6c9ca85211dc213e418f804d1d7e13ac02c893b273a17cc17f8eb905b23b3439a932280b313ac27c800900b2016c16981250f42215c2a453a3a73e013c76d831f009a3afc8a986f70dfa46561199194a7430f0c1f4539f809e107c76d539d8016016402d854907c24e6e40b8854a72b013475f804f0a563b6a204c5290a621bc218fc04d1d7e013c76d8d031a02102429485310de20c7c0eb93952733086410e822f04624e5e1cd83b8a72b013c76d804d0c223afa9c9c1c70f6e1e640904409809a3afc0278edb0c2210229c8c349271f1fe467a4409809a3afc0278edb1a0634042958325063e1bc41e58408a71b08c410c515382ba454a9c5c1cf03dd48e691c8614a71308e430253878d1e0f8c302538581e603dc23a53838d821aec33741bd80a601440de5381886e165c2c2537f899e15e29bec631011d4dee1ed9350a6f310dc2c0527b805e07ca8fdd1fb0b2249ea9bbc5e511554dd6379918ea6e745542bb53718e8a45548c0536f8e8a4db69138722a6d70afc38587c0a6d300bc10a53678b861d8a917c6970bca48ba9b2c84511754d8e46188730d5d48de2698532a1b31dac3a350c1a18248dc86c53618b6e47b29afc7e710d6228c16f84e30e4d4d76392886b112d4d6e2a985dca1531a8c85447d3a2f61f4a9acc88b10214d5e92a83e5078614ca9aacd9310bd4d4e9a7845aa6a317d422a934f905221da3adc5b90eb54d3611c81f6a69710941f65349857e1f029a3c3f710954d1616386f0a687091c1ba534185461ac299fc1cf04294cf637182f6a67721b444a533990da22ba44ec7d911394cde165812905f14cd6097913ea6670e043a353318c6201c4047532f950e2a642c78aa6822b045408b932d8e661cb4378532b81b606fa994c145022e04543785327849a083c3548298a50f194c330847488f718dc943863c88e711ec32c84729b8703a46e184a48f3f04841a187fd0f3d4c0e20683bf02464c0c1ee532581d233d2991c15f04620c741b453218f4604c298fc65b0cda11da98ec6bd0d6e19ba98dd1c50a914c66177812ca6031ce421586390c0a1ce498093178d0e18e298ac5d30d894c4e37e8604904320843d648198d4e1d8a3c5c3dd10321e2a988d05309123b12987c0f7098d4c3607a84c4a61704c40098204a61305dc2c15307883e101a982c6530cc211da981c8190f414c0639c863aa5ff026c3c6516b8cea45aa3efc71f02861f7c29d52fd86be0ec297dc6fb0eb14be622f846b0cdd0cbe114803b009605348cc4327865e1b8c19352f782aa03f42828134a5eb220440852d181da4b42979c60107d14bc607e8122a5df174c2af52ed8a4249123c4c7c90f114bae07f8122a5d314b420052e78f4a1e6409152e5801a02d2971c0fd02461e5c3d18898a5c30f0c6c7861907d14b7604992dca5bf28943c752b782424adc09952dd81924b743c747b1820a05c409987a70f614b7651280b4a5b71bb436f832ca5b308d40f9516ba2d61d1296bc7130651467e022919ea5ab105c0748db4a5a718041f652d1813a030a967c58f18f9443688690f097131c143818b88a59b1f0445652cb820a04c2964c0dd01b63ed2963c09b0191413607480df1d5512a620b84132099128e251806909514b162748122a587133c2658c26a5831a0c3a352bfa44e1d226c7c4191b1d4af60e581e6a577132c3e052b982424ade3cc87a4a56b0afc93952b38cfa4a4a958c43108b54abe5a98c9903ca2a8a94ec71325394ab6109833086230afc188529d8dee4a72955c1e50bed4aa61c090f0a54f0d641da52a586660caa44dc7190d56226a951c70111454a8637d83890ea54a7e1668216a53b0d4c39d529b858e0d4c17b52998dfa1bc294bc0e101754a560f282dc94ef) (ReplayFast.packedGroup 6 0xc9aa8ec4252a21546e1198216aa3311cc23b804522ed545e4579515899a362aa89c70b0bca0fdc3068889061a144e4268512aa2318149c481ee8fe308fc20f863c8fbb0c3c13c87dd0fe14cf6369933caa1f364c43985f704b21ac2a86c2130e3a0ca41998724a6831aa49a08298aa1719ec2fb55098b76541e2cd9505aa0205ec2c1858509b6540e21e8034aa03136421d8580a24312d489054ff8d1238bc3698752a9fb090c88254fba87a437a9b0c4d326c115d621885910ae953e634c8c46a9ef1d5c3aa86530da61d72a7ac5990b7222a63ab865911511f4e15282430fa609a2a79c3b7076a0a8c199935da6ba1ac2a78c1770b1121b6339886d11d953be3ec88c69c1f12e470752a9a66646c495454ed87360eda9a1c2c106fe4d0a3d9c0170f6605c2a75c333076553a619c94e78e0a1c92306c5e50c194cc63179330a94f0544a53539b882a4e6aa05c40d281502e611080b885e3058c1784005809e00128a4c15122911e7e0a9879ea5ab056496a52218e0648828abc43122ad50be082942ea8330384a0c54e582960702a71c15726554c0611f9300a29700e48a548b1845a22c291cc6a7247152ee0b094baa96308f4a5854af82a652baa50c42129414fe60a993f8a803037ca00540581be501294cc5eb25314fee0a793faa79f08849e754e18296376296ec0d925b94d6e2df935aa5c3109497045618b1e1582a6fc7010e4907362f481cca9bb108c2b143c18bce0f02455c69b1155531e38a94c6a97b0584a5e544d847251320f9c23903e552461c69490a8131744a04544b847e512aa03c425280d4af611092bca9b719cc2fa531982c64c629bbc69b26ed4ba620d92e8a9b308d40f852c981be4b22826c0eb209929de33a8a76955719d4555489982922262447c22f111d4cfe116933ea7cf03bc9f34059809201629d0c41927414efe07693bea9af108c9d248198e2a2062a6ac41b224d197e32b865ea29f10648a7511b8086446a91cc7152471526e165949aa9a71c348b854d18b4217f2a67c4370b3e1612a66d4cd18522a1c3418679186230b437c94ca91231c5c44854cd8cfe2a1a404c80906f1532e1c5918ea9931c7430a54c78b922062a62c42b0acd2d9611d8b64a9870f9c01680c2a98308d40f754bf847a18f2a5ec523028952ee18e8519028952e62138562a96f106c203544d884a5132a5ac08d011608540178144a967012c0a78778a3e703bc06a93e723e552c635f82baa5a7109496941f38c0207ca962c0ff02aa4b12001c03d101e1de400583dc800300040018170a95f0b64093478d8f6a00343c654ad944a51a2a55c39b052d52a613993e0a94f13b48a454a5887e12faa51c02707d1528602280f508ce023c01383e6a8db03c406a511381ea51b2056c23d222502ae05680ab0cdd527e07b823d0d860aeaa4ec4672875526e1648034a93300cc0f8549781e212faa4ac6810862164422a539ba7360f72a49c7171c5d52462d492faa4bf164c92f548f885e1152a46d1690d69485e3799216a9171b64370873a913f14d4388889f0a6552262f785ed0dd61b7c29994878836100aa42d1c70f46032414fc00d02610a5e14f8663052d520e2f2869522f5520657d8b9d21be329aa3fc7550eae1bcc37d8456a8fb1704a3dc5c917e517f634685fca8e71c4ca39547989a6170c2c05477869a44faa3ac6db065548be3838543245d51ce1ac832a9e5b19d499948bd917a3cb2870c5c521c151c62e3875ea7a303f49e8541d88260efc23f941ca5e30524978546f944a50caa36c467018551ae22694698126036405a5467877e50c2a32c03d082646623c1c7830169518e20e808ea803026ca005461806e03a4a2fc14b2819517639887372281516e21f9432a8a300c4a285459812a50d2a2bc43f07c9515604a80e519f650d2a29d2270e5151462908400a89f1c7431c544d8c0218e29cdd39b0a91512e0b3873906d151263089447883e100aa22c42507d1510e20d8400a883059c39c943f8856158aa1ec41f08014a661639298a8770f0c20c83e4a873119c25f54378846157aa1ac0e5089602d2a19c0950169507e0a8941ea863103c1fc542f829650b669f8132a85708fc04754298ffa1eaa9e8c14925ce4f42a13c0d90896121496e54258126036406454218f325082a11c41d080150863db81c8a83f03f48a4541d8a120fe2a0dc2392255506651288132829505e38c875ea82b11441ee80110169504e00d8023011d0b460e982d080330064010808ea823103c23f84a4a81f114405a540d8096466a306cd8b10fa1832a05c04f077e48ca178c12d05ca0bc437840a382a24baa050c0a1014619baa04c42702c214742af54078c020f9aa02c48501914bce21292f2a80709dc063538b845a4e2aa00c48101911dee01c877aa28f0f1c1f54d1fa802347a530ca611929347e8a38d1ea803391c68f53ff85020a2c33753fd81fe13b498153fb8a0a04ca3c4c0f508be028c06140b981721e2495e53f981fe0b64090426d8112022c308863a84c7098c322826ca7ef01349fac77727e71ff41a153f1811202341f4803102594fbe0a581051a7e04c2885c08722154fb611081cb03d54b8e0a492e2800b20548cc800507f14fae073919aa7d31a2c23c53e7814e0a0406a514983824524091524588324912889c0f722254f9601e84152331)))) (q (q (ReplayFast.packedGroup 6 0x59463a3874507064cbab14c8c3118222044249628ac6f1b5c2f5911b05ed0d76163871906ba45dcb1b9644ac9f2aac1c1932f15322a8c5408a9f14aa1d1434c84330bc60924430564d858e0d34b02564b98fe56f463e56498e320e64717564797ba300c24b8caaac7758ec58f5645978a2f645d9922f17ad590e2c99110ac83164c90242cf859a0b3ab1fc8731021451e0bb9136878b0f148a38588ac7b1c842ae9095210a150c1ed8c58ac5f2be42c98af915e24814b1788c0ac772d4c24b8b2aa153170c85451378b8a44daa9ed5592a7958e62c081890b1158deb038593240a230c4608881109221acb1483332c6b54d4a6f8c5aac530cac194812f03f257fc5f9962918b5581e6308c03194a132c2a196070d36212ab19c04300820bf2b18c6ab26cd5706ae08802a6cf1c5c9b3562f90d23f0ab16d3bd0a6d52062f2869d04061f6a883c3a1220d149618085eb17be2aa43428c851426285c57d83a12c5a329ca40943b083e1874a889193059a14942e5562d899a10c42f2870126b21a6c6025613ac26200299ad33528f958ae7a090d709d642faaf7d0f32bdd54361d0950ca27f0e8489f56298e021a6c30556278b1e1d12b12c1bb036e029406a5201990a480460256238312061423b5621a12e42242758f24816f024c06c80b6ac3f108c2b3561d8ace586e29b853509aa100ab0cc5e50866562ab0bc7170b861d7ab0ac719074a51c2b09c5ad24a558462e4875eac1f4614a3e5201a3b2163c900533589961c0c99a55efabde362aa3ec5ad189a4764a3e533590d621242a19334ac1b171cb05c177299d4cd6a9a8333266a143a8cbc86b1092150c3819196ac0f0fbc1fb90df1949465e8cb9535025e581a31ac3a50c69582621083ecac0f0ccc89f55b581fa0524ada5605874a121aabcd4c5085655e29a4c7052691580e3819601a59a23a2ad1c42307d905f60be948eaabf1334aaf5559808a010c302553daa7a5562904c3db241255fa395c86b0e5545962669164aac7132cab141bd8b3616ec2c186e10dde579c1d081bd2b460ca2affc4cb24fd57f639184e70be957ee2f2869b0866222a951c5e5254557e62a28547233557de2c9858f17a5574688495eeaadf0b0cae8538182ee166c2dd93812add57d6a4d86f0abe705646ec55f1899655aaaf7c64d0d9a0dd2ae8c4cb2ba157b624985d6abd716bc8ec55e9841e4d02af3c03f008206522b9c58f0ae557962ad8551028954a62c79528abc71bd4a8855e18db2161aaefc3db291d56a61ed95a8ab3f175c0cb853f2b3d57762d7918cabb710bc44555d98d3e222aaebc17714c557568c286750b1e557421983712905574e23f8608aba31c2c88855cf8e461384a6d55cd80aa015c30a47cf840a1f3c3d455cb8d2a1ac2ae4c08d042d571e0b59588ab8b57044608748aabb1334aae55c18e0a5702ae1c43108b1570615f935eab7f073c10b55bd8d2a1c0430555bb8e2e48daadcc0c92b6f47240e04783812a03843c155b5a57204c2ad9c0ff024156c607f939382a24e4a407c039007a13d2406c835101e0f7a3dfc80d0f7d56be34b86b08a271c1c2f284330b5e0fdc289877eaad71794ab551d3806200cc8e947eb90861faaad6c497291d56ae33b8431099a178c1ed95a52a9a45ec420816b104656a627a92b12b4f04740588192ab4b364c7e1529b8dee4a6aad1c20d2a1156861d092acab3f0474278559d91024ddaacdc0c12b33034407c55978cfe17d2acac12905e9464e0dc81b701a2464a9a7d34f2561545e2f19516ab2713bc4218888ab2305dc2dd8582ab1f179434d888aab1b4b34a9a48b191620bd2ac5c69b22f54ac62c692b0ab1316fc87d42cf859e00d293ec4cb24f9561e34b9576ab0b20a43f555838c9e0de2ac0d4db09ce1caaabfc3db29b555d62c69574aafb0fa4239557b84260ca23f8c7f121bd5246348949091d31c0c4745579811218f29a9c3db26a6536a903c3db29b6481c27a5577892e1aba99dc6970ce60f6c24b94db26761abaabac673099a10c41ed954129b605ac43b88291086116c27a819b816204740cd55738b7605dc9c05553aaa60b7aab8c809196d55be2dd8177036e06e48a9956da5a20652aafd55f196d55ae38388a2aad307e41998328aab705dcaad55678bca1c04a8a5565899a1a641248677196e553436386cd2abd558e2a184f0aac30434096555f90ba218c45191a90c9a0dea992c42307c932de2c6954898cf1de49924c09996e319c604555d886615daaa6c58d08625532aadc5b90b36298a1d1c6ab074618d2aacd557262549fe381927eaaaf10941f25555818211caaa9c4e90e4d5546217845aaa9f03cc061554da2c25522aa5c54318f1462e342888a9e531a5c8c5446f89da3ca2230c46108de19baaa4c4cd086215daaa3c6732a8e536aaa0c58d2a81551e99d86b0aa8b1f0443743eb8ca6198423843c5878a0faaaa1c42307d1550633984cd07b610c42fa93550aed54fe0ce80f322f154f60f68034aa7707b40ec551daa2254741f25539878a0f92a9bc06f10721292a9ac7030a861c9aa99c165025954c602b83ff006954be046856298cf32fc9178c66aa5b211444952ad8e3a4ab2a95c20f269a0762a94c4cd0aed549e029805103750f361e684dcaa4b324c60985af18ed548e2d78c74aa43323c63785af1819547e2b1816102ce) (ReplayFast.packedGroup 6 0x32cc54c94792a831c5cb0854798e4231842ae90aa953351ec9a98aa928f64d4c70595410e0a2a64266858f1112228c3b788c11c7216b48c19478aa8351ec1ae8b9b26a629a2a3dc2c306ba0b0458883871736420c1c18a68a8f313349a98aa30cea1d1446088bb2546461497d8aa0a6a7091c1c188b123620dd297dc4cd103216b45a9918128f5462e123842f23154a4e119821aa483162c8a3430390d657c41819534a40f132cb0151bd8bda18ca8c8d1c32209456e15190fb86660ee26f9c83d10f9345e0f292ab10ea0b8a64bc2b52321302626585430f8246f2578c397090d1cae1c692fa8a4b13c48ad8570891f0e2c88c436d85ae54d21aec35d07162bc41cb8c59195a0db42d0817721f617f42ce819718c6327c5ef811d0996150cabf83db10ee210c279436d95e20d741cb8c59195a0e2c3908c85099a0db45ac82c1091e157463185430e061dfc64f85fd0a4a16a457d8bdf04921a64218867726b237cc703836b196e354442e81830e560b5c68b477f8e0651e2247caf1190a0d741cb8c59195a0e2c0a1877f0b1616a45ef8c09193e149457d8699091e05ac65b885f10e632b434c8bdf0cee55dc602448f886206cc0db80c50b5a2004602885f092e123a604c67708621334aa0920726a605acad3452595e246ac578835d0b522f7c642836d16b20b04292816b2ae20dfc554452586ba1a3437c826f0e7a14923bfcaf106ba0e5c62c8cad071617f464f877f2aea2f7a3bfcaf106ba0e5c62c8cad071617f464f86730bc6050c38f872123561a443ac86d90db6121c1998c090b5a301434b84330efe1df43b7886910d656048c6436d899a2bc41ae839718b232b41c5872129220b1c1a686fb17be121c17c82f70762163433b855d18c604740ed82a31552150c38184f1048e210441d884323c246141328cb706d60db4703888898b30e2c344875722324a841da85a91552327c5ac833317be19fc0f2837f0582228494947578d121d5a5fdd10910dd2f5e163834d06512bc61ae838b0e320e64b24889b0eba1d7c442911929ee1a4c2d6858b0b4216a4b08961d099a58a4578824918b2150c5eb92410cee200464b8bfb10be1794ac54bd797664d1c5eb4c5998b256ac5e24af195e22b349208ae2ac5332645ec924118b9587663e8bf7189a0fdc26585431095575e2e395d6a8f3178cb005367a6ce1984a3c5607849e0a82b02c1e523d557661c18aa8ab1710ccaec5503870e0eca870c2b5052d0d76870835d19654ef61bf8aa6a6f334d409b5335872e4882870c39721c14a962cf9378a5331bbc167843b0b1148fe0cc93bf037142ae2a190aaa45f54c41f183cea32f5404a81858082f305e421e8588a1c30d748cb8c6321c248ba8cbd19721f717140bb90faa26b1794ac550e186ba465c2c5859317be10dc8708c6324422d640bb94cf0b0e16b437786e1226a230487a8aa8a26b132c424886b24fe44d4a9a51ab848e2aa2870d19706ba164c5ef84370b1643828cbc397232e46ac1ae8c63245f48845ac83810e9248b65a988c0a32f0d748cb5221870e48061a683b4a3570e5c38f835d2356050ca3b81b702d648049108b5907020b043a488bb230a4424ac19528a4432d1c1c082c10e9222ec8848379048e2a62900c58f168e0e041609221240222ea910d0f5265d48068848379048e4cba8d5c71f06ba16b40a1947716b20e0490051978b1e321289ac12f2549302629b93bd0a792fce160824906f12d4e43588e886bb58541ae4aab97e62a3c62d8697048e1c04a4186af08fa1822458c383258118d61fb92208ac30b0493893328a2719cc445435d86ba0e6431a88850732592438c8aab16a6144c33a81f90ac222c41608b47165616bc59f48b1916213342c78745118222ec9519185181115865a986750ac1144e5a985130cea163c3a288c3117622048c295bd1813302462d4c9d98fe2ffc62e843324592aae6558c0318c248bc652456195560cccb1a88af0ed615849998b46981357ac5fe4b5396a60b043ef4aab86520c9c15e812f0fbe19d445884cd0b1e15843a2884711824a8c93f8c5a91632a646268c7d07064b04af888c08fbf31fc2668aa319420e0c96092a3118118d638c87210c6a14ec2e481430dde1f7cb1683268c6b480c38c87210c6a0c741ab85c9298e5894043961c8c6b480cb0285c9298e050c1669625010a085a289ca992c962d1c9b290f486bb59341ae43cd845e0aea1aec34d058e0e1c38c8399065251dcb2483b1045e0d7415d80f3079a19c48d585ad034606642c585ab0d1e144c6418aa71956300c64e8af918c2091c34c84330bc6465c3be45138b5a1c643a288c11176461499a43cd870e0d341cc82c70e320ca44589477076208bcb24835d057603cc04381290e420f342898819247e068c922913503324e142d54513870e0d341cc82c70e320ca44589477076208bcb24835d057603cc07780f7010e1c8410b803307d2144c31a81b90d264a1c0c18d1f2c8a58f4b17964f0492320c65595ab1811144e09785ad034658a40cc858b1556320c5538cab18062be46308ca5099a091c33c86990a252aae5558744879b0b1cb1b87190e7e1bf494c82f7079a13740f6802d2a360944353866e86bb0e1c1a68399058e1c6419488b1076258dc09480412c921cfc93486ab0426083413e85ad06ba19bc33896072c52)) (q (ReplayFast.packedGroup 6 0xeec2ee82b72672383aa9ec33305460eeaa89d153036953fe2f183db2b2553460da81b707364efaa3ec17501a606e2a3dc173028206daa3cc7e710d6554a99cc13d025605a2555d59f0332124c55542c58bd20b143e052fb817e05d40cc52cf8e461abc29f95eca45f135c8bb922f00694a3e05f843908ed0d76347917706ba00d293fd57f267253a23efc0830fbd49860b282f8a4b705dc0cb523f82ba0512915c59b228d48262cd81770b7648fa1aec3e308e108261ae859d04120e7c5ce431186720c42626c5e3189946ae37e953ca15721ac2f190aaa1e3092442650abab9e228a133c243054a099a641d10921e12e4e0118b92838b179c2f481c51ae531ee3da81c2909b0dd48d8874c8b3b08241cf859d18f6320c659838b190a213488c8c9e9c0f0e2c8fe4d6f8bce17a42e14c8398f61674659838b0d121d5c88c92a10b52321464f8b5917be13342f1934907b619f443785f48b3b320c6b78209073e16726b7c209073e320c5068cb28b3b08241c78cad196630145ca859d193d32763f382dc990708241cf8c7b84120e3c55482c326a53166a988614972f19d43a24b9380ea04b25c6c23b22752dbe04182ba96a3216c26685770c9654523bfc5e324e2496231fc05300a206ca104c77f06ba08245ce8b51171a1334aa08b850a8618fc5cb838b18b253dc88c8b6f0b1648245c94b518efe0d741048b9d07162d423bfc209091e1dfa62dd567115e537a5cac38b29a11dfe31f87210efe327c44286328eff1dfc31f8209109a22145ca4c59871616a4a7b4b958e4218ca426c4cd05861c142f187c110de54544578cad2afe2f7ca4894e916b11dfe16187050c7e08241c58b950efe321463d888529ee178c63e85a9179a55fc43788450f8223b4426920315d91dfe104838b05861684a7b8c9f228e318c265877e989b5514abf459d87160b0c99d8bdf292216748d58b5902d60dec93094e8972b0e2c6568c7f16a31684a7b4aab8162116254cc16d02de071231fc2090c7e31641044a118cfe345a506c5a10d49222610188030fde0c3a426c4cd099631323efc13d2c491a961c587568c7f0e2ca7f46358e0a21fc43595bd060e1c92181c161298908261ae888904121a941818b9b171a163c31a8b970cea1d1446088bb230a4bec5ca95d516e918d61ae8b8d23062214a4985ad172a2e145ba84330c690c0e44486a505860e4431f830315f232ac9018c6124b61a949018c610a861c842ae8209190613345058a0d103216b45a98c0310ba10cc34b857902da05bc1b88aa70cf21df41fec5e70bd235bc0e2c01703890c0e444863f0d4a082442683fd24060ff416187df11822aac41f884910d60c0c2658543142254d496784f10b5a0ccc19c811d24d22d4436986e3070e0be23efd6510cea1f7a1fec39115da163c1fe484da98e20642d68c9d0cea594446088bb16a6583a31fc39105861c1435282090d5a460c4268885292616b42668e070b1e2a64550863f056a2bcc9208ad29543230445d88a3230a4a3a31fc3b706fa486c3a68aa1150218fca894a9998b648aca3e4a118e0a150ca9a83090a1d1a961ae8b9d04121c141618cb3190a284450a84cd0d4a230445d88a3230a192c2f385e92a52170e0b6816f0a23005c6be81c58f76070e0e18065038908261ae8209153214445cd8b850e0655d45cb90ab06ba170a288ca9904120b0c2888c610b8e206492dcca51c4717949034aab918221ac461888118b63174ade83072c69144616195750b8e206492d88c110921c14390855d02ee5834a3c81b7097a1a040978aab0996150c181851124fe228c5fe847f1c452aae4618873110222ec5558c5ca4b75904a3c52418d36544a54cc35d15322e72855c8b114d12a6639082090aba1c141618cb318c6132c2a18e3511462304352c8b1155108261ae820917360e44659920315f10826b0b820887fb0e4457a8af30cea1d1446188c1110221ac855420986ba2e741048721072232b457d92410cea1d1446188c1110221cc43583fd2156329a1fec5c5142e284c3548a9907fe301434b8b8902f6451433683fd26820a140dc420986ba2e741c8820915f50ff62e28177036e0edc1dc9145070e19b4991829884131c845098a170412329c2f285c509a64a945ef8c052c821a6c461918b1551082635282b50b8a2a641fe8177036e45140dc813d0cda03440478209053142aea6f83072b792e2612695e895331c6c2e284d30a7a14cc09e94c494ab496c457488991122a62455c15f028922264558889196522ae444947b26a62aa2444d47b06ba2214b0b888914aa32946308b890996362c43e88ab180529568558a552aeb171c8c150ab8e42585c2ae835d21554d9e2cf914694ab4d4c9b38a54951f1984a784a55954619d43a288c31182220452a957515412956af888ed151e58c452a5367a6ce55d62e38818a6cf162c9b3859328f35834b2250aba1562e122e1c8c3118222044359479172a20642e18b53170951e61ae869511d218243918b8507de14fc2e195ba9c0f13343828885194a559c423887d115e381c65595bd11da2be487c920d0e2e16b4630854324fe0c2c3944e07910a32943829493230631842d685430a1a0fdc60148898e4215742f28e070a86316a426c8850e0a31fc63e94932306179462685ad0996150c444884d0a1a0fdc5fb4a999532) (q (ReplayFast.packedGroup 6 0x38ee34692a09c73091cab84dfb873e38ba107c20f0b3935de92c936511d935961cf94c6841f16cc10748d38e2e0e7cb0845b38e2e16f41cf875e8a23169c927420f841e1672189c70506720e0495f8726841f57bc107831309f216fc2888e430b6635f2288d5ef041e0c4c64a8a0314021c1416185bf2b262f4cb2088c110d635dc5a6833907024d7a189c59d0626163c2c695e917d10c4e2668705058614446b286410c96179c2f48745118222ec41f87ef10d64614407952902de05b46be81c30f6a1d9402388d3062635de1c393389acb1c1426682c3114621744608e39240a4a242d6959314f9144628885e30bca330c3dfc617199514462df959317d214443428aba8a230b0c266870511462094a8a88af0b7e564c5f4843114a229342888cc32a9214fc2ee849308aa0f443df94e916d91efe34386fd2b4e4e247074511a9fe0f6c29f8455062b124c2ee420f8b3a57bc1078c95192219d418a87bf0a22230c460887310d6162c32387050b7e4b3a3dfc20f062a57bc64a8c910cea1d14460886b09f216fc3df94e916991efe1c38a9d070637ec6b285b38b661efc0e144df8f6a38ec43385b2862b083caf78c950e0a0b0c18a895b09be1444460886b0e0a1c8a4adc7c1117614464588a9c862b57bc1078c95192219d43a288c3062a16945e98a9d17f2091c34b95da862b57bc1078c95192219d43a288c110d6230c43987050e4616fc29f85d717f2124c34b86ae841f57bc2ce84cd0e0a0b0c107858b0b4a35dc70888c1117620fc3f788a3230a0b14407864b2a5205bc0b683151bfe0e1cb2a83138e0a0134025895b06720c4a18ac5e70b16169470888c10fde1c14161836b062a14426bbc20f0b4a162c38282c3199e29345288be90cee35dc2f2864719961c6c8e88b512abe2254457838f07222c2c2df8b8928fa51ec26b9531249614ca8e8c5e90bce292c52785c29aef19dc38282c32a2a2254ac38c1490470b0c8e8420f899a1c14161820f06fa208c2c78ccf149e292c1c38b6d15760ce41238679182a1a5c21993590b7e35dc1bc94791005208e107882324e30df4266870505861d244608ce39c7a228a411c4cd0e0a0b0c6678abb048e19e460a8697086638f49ac420f841e208c2c78ccf1bfe598a555d10906f1208e10784cd0e0a0b0c6fb87c11146208c41d88bb10ba1d246678ce317d210c433b8aab1001338e10782c3099a1c146fb87c111761d246719660841f49c416195170b1e16346678a4d149e292c5288be92cc619342f286410c8e332c2df92fb2cca44246bb887106f62c2c1c7947b157648bc1bf8033049a083c5b6949b2a7535de2f485e702de05b42b5876518f635dab32c5bf0e0a224c45692ceacc7133438282c31022305455d86970866592aa8bd5172cc338f4aa4c705058654544578722aa2f14fc2df85d8a6bb1c1416195169c231d14902867517c907161b5816f02da0c540e24ce3887e151c2a2853f24e217cc38282c3199e293c5258c150d2e16fc2eb95490c82179c6b981c30f6e289440983df1c22119c67180e123360cf405d82a926b955262198697099a545e408964b157549c6266870505865524b3095170b1e1d246fb9270acc355241618705099a15142a396631f8e37dca8a87c1112a22bc41d88bb101e1d246678a4f198619cc392833b182a466c34b849d0d5d552616187052cca545c2c79660aa2f330ca8b8722955716b45559548accb0b0c38296612cc713342c784e7199e330ca6d85e32a89598616187052cc2330c1c18ab0acc313342f1877f199e305433984cd1146217434b84332aba0dbc9ac55efabde1672b2fc69717f1597655a8ab1189a29f2b26cb5f0bc64b369668722abdf169c35285bf2cba57bc1c8838f0b4e59345008a0315de0e2ca7685db0bb20ed4159842716c959361c584cd0e0a0b0cb2688af1bfe5452b2ec5a72cba593e1be8a9d06fe597aaf7c5a70e0a0b0cb30838b2c9e1334af788af0b7e593638282c32cb60ce4b2656618b4e0df4b27965d8b7e5972b27c5fd19122a74b27965f8eaa1bec5a6565d8b4e0df42fe870505861334b2d833906fe5934a8b8ab0acb759442d385fd16ce2d7c62691fd165159462d39650ac9b169cb268726ab3705dc0da52b781fa4ada794c24906e92a4633b8f2894ff29fc54a8a91267629c2555c16b15550f9e1e183e6a5fb0e6c15a862707624bf41b0808f096e566ab2cc0e1233529ee33b8a7a9c67053c7194315809a012c18a565789925642aedc6812bb559562f385e90a21594e25985a50bb6177c2df9645885659142b156518df61d52b27c2c3067207949a1837f193a200ab26c53f0bb11d5e2d38756867b0cf419d919a8adf1b2c2b7964b848e19e4445564582ce05941da963d8352065ab1bc053027a383ab1ac051036958762cd91472c3958c633e85f6915316644545603856a4e5a933c4b32c0504969338124ac5f1e8c9d8562d873606dab14c5bb0bb542b603e812b2a7d22f645e90acac3b166c2dd81772bda17640b28196ac1f57b40b385d8ac071a2c64b55ed8bb252e42ed47738ee609a2af4c5bf2b2557561dd914d0769573e0869532ab77179497a88ecab570adc707935aab4f154c09e812b06c205a29adc5bf26b617742a78b5aab3f0ccc1dd55938b4a560625985daaaa70ad4a7653398b7e1c9439183330a7e) (ReplayFast.packedGroup 6 0x71431a831316360ce42c5872106022cf453f8a710b72494c906960f2bda31b457480890406086c80e4a7f841e071431a831316360ce459e858b0d4a0e2c91894f7071e29fc1bf93431bfe570259ec20f038a18d41898b1b0b162f2c63c86a5246231d493f8c6896372d1458d858d0b262cf41048b43189f16e41c588a886270c4c2ce4c09aa6a22bc6c58de51c6a059ca97836886270c4c0e2858b041e1c845cac39f223e170490685db2bda12d40b09624952b16e495243138b3a0c4c265870505862a545ca83392a6a22bc3b58d8b0c824cca5cac1c5152a163c31a957316992a5654a8313099618d438282c3149e292c5b683392a6a22bc456957310b6362c1628c950c96179c6be8a9917290c4e2ce820f038a55cc1894bc986fe2aea5cacb5d0af12a56908859c8c6b1674390820f038a162c31a838712b529c662a858d1791256e1cf85c12c1e0ed231ac59d0e4218d41c3961c8c6b071431a820f0e0a0b0c34683870b1e256c6ff8383153918d639083872c3a1efc1c381c50b16083c3908c950b1a2fa431a8a71096659142ef4a718f7e325410781c50b1616345f48635182a10cc63c854309960e1c3908ccf0d2e4d74b228e348c6b0e1c39095930bb657b4b0784b501120eec1da839b05750c4e62b858f0b1a31e45e592110411071618984cb14e213341078635167a13240e2859d0b3616e42c0866121d118d60e2820f0e4218d454a86a30b3a0e1c2dc859b0eb657b4b0785d90da61b8c9304a958c6a0c4c26481c5041e1c842ce85b90b364a94546c5db2bda24f604591d08c6b167418984cd0996083c49e81c5172a16945e1964111822a5449e8313099613340e2820f05862a349a9838f0c6a22146274b95870e24f418984cb099a083c84d838315192a565808c5094e324f418986cb06720e04ae2493d8b3a0c4c26584cd038a083c49e872114e231545a185b90b360ce4b07907c94e30e2c2d394f521362cf41bf8a8c927b083c0e283130996133426487210f7e31542dc859b070e4a94b0795ed215a0eea2a2c23507750c4e38283130a8a30242a2870505864b322a3c39f230515160e2820916020c4c1618705041e071429f8543041229c43208745118220fc40788bb230a191c2f285470a8a38f46be85a50b362a545ca8c5b06760ce449e93eb22d5316e3a288c110d6539a5cacc6b178e584c6284a958c821d14460886b070e2e543924a719146362c46088af240a1d24944874506fa19d454a872506660eec361921914e12c0635190e88627071418986a321d20822189c3130b39137e1cf875c8627137c0e28705058628341898b011b16316c45787270672388c5b086a721d12c062f28e3d1c6a1734929920d16020e441cf8e0a98b70e1c1618705038a137c6c588af0e4e2e56199839f07690c4e1618705038a137c506820f06262d0c19c8727115e362c2f28e3d172a38d2189c20f05861c140e284df141a0c4c96685e51c7a2e5663685cd24a52836288865321d11efe1c696508eff169c91844df838a083c161853f0a86082418984df223e2d0c2cd833918aa316c63684e1873e221226fc5a7223d0c4e3828313070e59446398bc90cee0e7c874869329e50c4e2d2911e838b083c18984cb0d1a13240e28705141a31e426f8c4d0f7d137e265868d141a31e429f84e1172a08245e5859b2c821a042ef88c317ea124c413948e86271c143bf84df06263026320936e86271c1410783130efe0b0c26f96010f7f2f2c9b6964089bf1c14161877f0626083c2a1820913e227b45e59641118222ec4519185058a192c2f384df1afa315c54c95288eff071410787210efe150c3df855d1c6a1c1416196008f7f083c0e283130efe150c38282c319c62fa4a7f8cc3181217943df4c09838a338c107877f0a86552464a859b1811338e2d386a48eff31e434485110b390c4e3bf8312989b05dc92e477f858608242d294788627083c0e28b9505861cac38289ef13e631e43bf831318d22d141c38a9726a60e4497e8aea972b14fc10487ef89664862395c5a90d491a46348872a838b07142ce433d8df60e243aa41c5838a166c19e87ef1c222304b2b859b0e0a0b0c67144df8b3635cc2cd8569038616ec26f47ef867a071410787ef099631e463a8bcb172a31a499d8bf48fdf0cf40e2859b041e1c1416187ef189a38f4604c7050586362c60488af023a54d419c8b6d070e496a626c59b172a0e2cb2d92cf21351fbe63c8c7517962e546268c68867b55cc0e2c20f0d1a0cf40e28e11118221ac3f782c30e0a384446088a30c9620fc40788bb230a54a46fb85432ac60c4c938d14b1af937de70888bb230a192ca94816d02de083c4f89654838b0cf4107868d26be230443581c50fdf23a462b41c585861c149af88c11146192c41f880f117646143f785a524e254a40e28df6a6bf1d14944867515691a3626684cb18ad0cf6346820f058632546678a4f149631e4266938917d251e419e885d26bd0cf62a18705058620fc43588a309de54d471a8d7d07aa174c19e84a11c5551e671e9206a713083c63c85432a92169471e535fabba305299cc69718291a3638282c3071614442d391fd0d1a426cb2784cd2cb64b3e1bf965ca57f1a34aac427b84f621c2932c39f2c2d492e043926482fb10bc0be51d181061302107c59d2456083a721c3911589))))) (q (q (q (ReplayFast.packedGroup 6 0x5432aa3c53f114a0822a9dc1770b16160c2dd8208aa5f1bec61854ff841216029a7c15729e9479e1a691f6a2e30e6c1d846f7830e11c22c0d34f041e45c433d86f7189232c42c08be70b262ae41c3961d192610c48f383832a521d340b588c31182209c41f8adaa3cf0f6c2c9867b10be1dbc6c98827118a4acc958825f0e99160637b934f15721bdc9a78cb10b02499c5848c131892083c8b8867b0bc61b641c191ed1926163c9b891e6a98f1bdc1c39652a977090c876419b82d6066aa15c3db02f94dc6124958aa69f54d42c052b98b1e30ba5dfc58f0b222efa934c40f095948068ec858f243945c637b86fb0da616046688caf197f17048b84cbb899a0f6c2c684f4996b1b6436985bf0a79319607e8149257130e61ed934f256530de1a68395076130d62cd85da98530e0c5bf43b3869a0eca60dc3831549301e1cb920097db1b6ca3c4bbb8bc60e0cb2588c323d12e86266858f26e12e7e1a6839924d92dfe2c98fc30dce1d3237ec6fd0dee0e843f8950295e3178c2c7958b11864962547d5d30d5d160637b86fb0da61604668827b195d160637b86d30b022a3c13d8c2f0dee1b4c13d8c8115e232a257ed59d10bd2bc6369827b0dee30042c7820f24b2230c266867b0bc61bdc36984330d2e4dc444585ad24d2092457b4adb899a56a2547c6f70b02324c6668c490b1e083c92c88c30bc6304c21986972c962ae22c0c6f70b0250ac658476385760ee22c0c6d90da60e7c2e38a8f0ec50e9e1cf947084f70e7c65f420f8dee1bf41078c3917421b6c13d8b9f19820d34b248cbb0cea2bc46038c6509960e9c643858f29fd0e9e37b86fd041e09ec5cf8cc107321b4ca38427b8dee1bf41078cc1041e1bf437b83a715fa09ec6438c3917420e6c2c784cd0da649a471785ad180e32ec33a9370874f1bdc37e820f074e1c243858cc1196a359463243a78dee083c37e8249174230e413d8c870b1e133416186d319820e7c7178c0719761a7c219867526b24dc42f285ad103232d213dc6fd041e1bdc66086fd041e1bdc369827b0d562bf213dc6f7041e1bf45d086d90da60e44124839f0b8e256c6038763103232ec3308cb50cea1624384820302d609ea107d4bb0dfa30f45d086fd297654d461b8675074e2b6c37b8249073e16046108bed183654bc2c58bbb041e30a22c0d4bb0dfa531c5bf83a715b62e8436c86d30b8e1d8c40c8661186a1604101858b26c954d63698dfaa98f52ec37e8c3d29761bf461d8c2898371d1445d91852c32379461a94c7183554be2c8927f0e8a306c45d94c72c3230d2a8bc8c110d6230c44087010db61b4c30595690e491aae2e39268874f52ec37e86d3187a1aac1d387630b8230a2a3bc39728ed53de1a683952a0552eea5d94f724a608242e094f78dfa4fdc1cb94f6aa2b32dca87d1552c81540e36d86d32af553fe2d79370a9ef1bf4a7b54f38d7e19ba27bc039007a13daa5dc6fd29764fdca799220a9ef48849fb54f5a71e0d0aa79d4bb0dfa0e5c9fb54bb841243a437e86f70d4618ca913d2272c811d6e351875aa9531aac3ae536f8e0219d49b753658cea56f49b28744a91f109c2ff5479869a2bc265fc5c10ebd30ee2e092a497431bf437b86fb197e30eca3c8397174151e637e86f70df632fc61d9221174307145d0542b8db22cf29fbc1c517454fae34b869915a904fe2c7965f2bee1bf42c78c890cea04fc45a88af0ed61d1ca878a9c827f1bf4644858b0da623a462b813f0e4a1c8c19984e72a060a8caa3413f9406280435687010e0a323c5c88bd7069a51dc10582132a0604fc15191212a8e0f44aaa82baa71307949b6c80126aa4aca9afc41d08094d762408f70a67710a4a15524f8b42493a985c17721f94bf60ab919aa59f0e7c8ed52ab873e4a32952c3a5282d49fe2d78858a4c30d64389873aa48304ec1ab832aa3db16ec8f65219857e362a8e8c22f03aa09f410a4a558cea163c52a88e899d3088467447cd8f4e1f3498551bd8126031a872c6f30ea142b60e08d3527a538f639b85190de1384682c8f1709d6413a705cfd31fb613ac781412582aa03fc0924df79f860f6c9a74c9da4ea0e140f28c9d1181379626785af230131b6b0c88ba98b7542c373925898a316bc8fd4c098b5a49021bdc68b06f52f0e59e8c94972b13f43944b618862222a5a5c5eb23792d0e06e94a8967b166cac84b278cfe4aaa08bc11729752c8e34492a0963b00ec9fb48a18cfe4aac0f288a09637589407781ba91130b0c4448822958709248af8822957b17049064aa1a4e61df253fc14500520352538c1450052044c06a81b892b70e7caba4643899a163c550874d0c82190c451885d21c918d6259847708e610d4a22459d8866091c9ac437b89661b12189c85d10c6228c8d4864d06f1083e4698b94838b167418082c30e0a083c31a8a7106260ce44ad81c48627150c26587211811071653884cb062618d40e2820f0e0a1c841618a7f06f6163c2c98b1d0b72494c9068b232b762af21bdc4cb0b160b0c1808b270b1a2d2c2dc9253241a1764af68b61158602240b2956b07220924101821b10060dec7d8914b1e2529fe5b685931651256e0e2858b041e1c8491886a50716256c538854309960c4c31a870505865974b26837f067237fcac64a718b3a083c0e2831314e2163c2c98bcb17860e7caad4a71841e) (ReplayFast.packedGroup 6 0x493e070924182a206fa902c5bf0a6946be21391aea2cf082435250f384122702869c5bf2c49432e36c807d010214e465a8566999b1a049b19204998b18bc9be4cb180a2014cacd4caf9dbe12248614ca9a1a6432c2408ee499471c442b34c9b80ea01e42af4c8180ea01e42b146a78d4e1c54ae64c718d0652ea62fc04328350bfe20e945105fd30de02980570a7930be0bb914484c309840594c1b889a121496e4c0f80ae518a2a6c8530a990c3e352830f1999300634e8278861f17041cf830e9787461436591809753164490247618b3616ec3b04b058dc21bbc546c39724811d86ab9914715190c3e40c8cc5241a1d843af9417160a1a4c37f87171752303c6388203178621f444190f30ee21fcc1c882c322ce208c18782a306fa53aa202c41b08092f6e160884c97871c1c61b4b99827e1d04332843d2be92bde1be837f28fd1bf626c84db0cb21bf2552c17715491a9665886a51902171cb0a920d24a62e646008af719460b0c34f870904062f0c9328c5e97870fdc30684cb185d2b6e3848888954b1684927838b0cb257843aa46a59836210c414876f178632bc61786a50716381c88c8bdb193632dc33e8ada8d4b2a946548bc3195e162c3524aa5985e2f0c6578c1b108620a43b78aa50cf20e2c703911917b6326c2c68cb715b705ac56d51ab899a228a548c2a51521144e2f18512a23b02fc23c4c078e8e230c45d95d126e121862f1867b10c247a25e1d2b9154a2f0c6548cb10d060e0c12391ab1946301ca41911ca357306c3b78d65235546ee8c48378978732c4b248b9905864d4c658964917321a8c3418383071e1d7444294930dfe328c62f85e5099e2f0a8d8c6cb0d8e1b3488851ab98be379460051878bda17ac31c51718d021644ae14c1ba2e232bc60d8aa522e232bc46292c0a2e321dc1c58e0722322f6c6178fc319352f5e1cc8719027e0e241a68bd705ee446488d51638cea1d1a876c7151bf50f2630a83c9287909e61c88823040646ec13c50eba68646a446390f4a15708fc1b44ce9847207c261bc69b22c530a626788a2980f10cc6004bed813e00d25e1c2c30f82461a5ddc1b7014a06ea392c13f0086010417d46fd887a10dc8d546fb858e51e22c0d1b11e5104fe09f85810df60822355c1c517550f660268ce8841f0f642fa413f827e083c37d8c2c827f54d409f420f8df61aac60f86fd041e2fac34b8bba8d571c9409f86d30d552eee2198bbb150d1c9637e820f0df619ec39286971786230c43986b115b20a945434bc38dfa1bec10791e9106f0e0c54347258df62faa37ed52f0df704fc369827a84ab03d4896413f827e2a2c09f820f0df6312c2c086fd188e0e0c8f488c110d620dc56f872504aa2e02392c387056a1c9212ac13f17e220dc56f86fb18960e0c123825517822fb4613859f17852fb610786fb027e312c8f488bb0cf65864a7b8c42978704fc12a930b178120de10786fb027e312c33d838323d2230c12382551782178c36c8bf12b16313461346fd8df6083c2c0813f106e312c1c1867b23d2230c43986fc906f312c15182a515be0e1c1c191e9118221ac3928c3717011c963828725066645c237ec6b10d2e2fc212ac6fb027e312c12a88af0ed643ac2fbc38315150956ae986fb027e312c36c8255183a2cf4613927f17e1095612a95d3027e16045f68b810e0a1c94199813f13be276cae095ab23ed095637d813f1896311c107867b0bc62fc421786972aee225c44a88690ed643b4b1890eb04aa2a2a2cbc1c5070629ba129c25308e10dce34584b3086e165c2384253832211d209fc58104121bec36c83731786094c37d83731762160410786d9099a04fc5f4925f0b1a482caa38c78827f531c09f4373827e531c1c3820f0cf6094c6038b73185229ba129c1c50b0104fe2c0813f2b5204fca3b8581041e1b64aaa94ff04a622bc3b5837284a753fc107858128ee555409f86d904a623041b9d53b2ab6576a129d4ff041e1604a3b9555027e19ec36c886904a654ecaad925923da57f43828b9084a7083ca3b867b10d217dc2c094ff2aaa04fc2f186d9118622ec8c28253215657f40e294ff041e51dcaaa813f0cf6178c36c8b7323da2e445bc8697086655741b9888a84a7230c439870516e647b45bc8b910d2e10cc358888b04a629ba09fc20f28ee19ec41b858117da31d409f88c31182364c439886b29b6569c27395dd15d60e8437e8c6f0d2a545aaeed569152d569e63a85810e461c0463786fd15d61a6435882a5152d04fe107858128ee555436c953b28ee160409f8208a8ef20dc2c086fb0db6569c63c48378b02083c37d86d911d2497c457876b28ee20dcac886d90df6083c2c0925f11d222bc3b59477106e556c10495dba3da56360e28b90a8ef54ec5f448378b02082410786d90df6160492f88e9115e1dacac688ad106e1b4c8f6813f192a51dc0978b5d2bfd04fe36c91ed0b02083c92c8397027d56366678be52ab608248f68c90a4bf083c7e1887710860f6c2c086fb0db2150c265925f2416563465955d38b0257161048c32ab8316fc36c86d30aa604f429b55a9838a2eb2ad3d4792b2156762cd90e6ab2307145d8558d8b1a2f0aa9dd55b24b254ec5e9557587322212ab4c699054a45aaaadc58f24b15556abf86e72c814c2e36c930aaa9309ac0718264a7e74fcc3d5550d8db6)) (q (ReplayFast.packedGroup 6 0x2ec45378243066e0df415185eb1746079488287d510d2542a58ec389056a0e2414d947716950e261948279071e17b42f89399043a4e7c5654279865217ac13c8ba31c0246d458e838914de2fec58c4b1d84f2380458e829b0dbe1b5c39d83291306261c32e865517622dfc3628631116e2e725bfc3290bd609e45d1867b1c0246d41be86650caa17bc5d69363170251145bf825316e54d8e19485ed174e1a542f58ba30cf6124c9b191e8a36b0a6c1dd4b1d9c020ca42f5827917460a6c32e86ed0caa1b5c58e875317622d2c362926504720bdc53791b516312c765a5832904f22ebc700865d0caa1ab43628cf724ca087c11c955506fa0ca42f58ba31302261414d8dcd1bce367c6dc8d7f1c6e039c0ab8e0d176219ec8f488c31b2617d420a8b1d03ca44e2706c3290bd638345d1555586fa0ca42f68279174e1c042f58ba30a7e367c39188af0ed647a45d88e0d871229bc0f28b189c0309e470683378652260c4c3829b0dbe1bb42f585f10dae0cdc39d9477047a18bc15c808f03e2059417b8d0716310cde19486d70caa1d4c5d885eb05361bb42f88e0116960adc53781f1070a0bdc58c4279866e09e4706c3ab1c1951de36f85eb0bda1b5ca3b54638bda17c41178218a88f1c944ac427984f24e66194839b0cba199c67b82989bd7091c426427984f2295c2f58aff066e0e1c5fd8ac49ba32bfc0f28a5699ef17b42f89398866f09e4a318deb05363744a2386ed0dae555469883370e4a0be408581ab22ea359c67b809102ae576e06d95d1ab6e031a19bc33707362b12ae1c6ed2b2317ac2f886d729b20bdaaaac29b1ba20ca42f685f106164e646d34337865217b42f883371b4e0e6c10e43378536374419b830b1a6206840d58d491ace33dca65c0db2b6e4f82a23c05300aa511aa31d46327b22f266958bc916d9518e36b829b0dda0bdc3f483baa8a301dc0f854479a620c2c6d34279858617b42f5827906fa3ca440291a91102231c4768cb9288e1954950945084f30a6c1dd86d70caa1d4c14d82490bda17c4194826f043a1bb42f582a30fd20bdca28869d040609e4aaa8d82a8a317ac2f68cb915662fec5b15447a3d2332a9c7d38f06954ee6ac88c4aa73f36e4a658e0c9b83197433383af07520a626bbc5ed0be24e326b4cd691a092c8e6e08dc685fb34849db8d5885370bf439c85eb0bda0a6c91284291aee2c8c9cf94c7047e46548cf85df031e0644ae150dda76e351a591c2fd06c64ea432a86d70ea62c8c7004da9997a51445b34b238bd62c8a51bcbb107022c6214dc2fd0e72195436b829b277228dc1b382b92bb6518a51bc6df0dd617b40298057146e14e44db91a713e50a6e17e862f0e7217b419485f1047e0864a23829b1b520ca42f68053130e28dc49793ad040627cc6d88d290a0a36aa6d4c2fd06ce35dc32e86550d8a12ec36b90dd26610a6e6bb865d0caa0bf436284bb0bda0ca42f8823f0432199c36b829b05320d9c1d494629aef35dc32e8da90cce17b419485f1047e086414c8b9d0bd6327c17e83330caa1b5c1b183af16b21d4c55482bf196634ac45053b98bd617b421493b89b5317b419485f1047e08646bb8da8a99709c46e654638ea64cc26d4c3290bda329c57d8b9d04060e446d44d7785fa0ccc19485eb0caa1b5c1b183a90ea6327c5ce8b5919662aa415f838511412c8eaaa8d9e8b2f2ae42cb8a8a85fb17b42f58633047e499419486390116576c1b48b23085657442f882190666197437686550dae1b1464b8ce905460bf4a3185df0b1616940c68d772bc237b466a94cb04be332c5d88b0b0406335aaf0cb73178207145f354cb870637b26bbc3290bd617b455d8ab11566295c6bb8a6ea8c71a945548ca715f62e7438082c3048e1a7410183910fb90ca6a3183290dae532aaeec7d904d52fee5938bfb268555de20b84aca78b23e447e8cc4a5ab10ac6c84dfd847e49926c8c23d230d33566cb8cd508963642194c329047e518c35686df0cba1bb42f586550bda0d641a6863924ca57446e9841f08564f14aed95771a5636246f88df51bde013c64b86c529b60eb46d383311ace088496a848108fe33dc0d68dfcabb7197432a83af0d8955de194834d16da374c2f59576aaab34acaaa8b6c9a570e0c69555d18bd617b411f95d0aba7197432a86c49bdb33746f6844b1be157462128638ab87199432a84751c5a33ac70993a72b85571633d8b7ea74f4e9c69055c388962f02ae0ccd31ac2096c6ae55ab84e6357a6c2c22904563612194d4630dbe1bb42f685f1072e0ca41dc82b7056a085aad3c6df0dae1cea8dac38523694b6e36f86ed0bda17c4195888f25b555deaaa8abb06fe3622aadc6ed0bd617c436b838719d20bda9ecc65527b1555666181e51575551e16c879eaa7700eca9ac2292335447633286552239520e2f885ef290554be34a8697181953fe36f86ed06564b6c1ca94daa9ef0b043e04dc19a1213ac6e054eb9b3e373412d8ceaa9b708cc8bf54c78bd617b4a5dc087010a18daa23c5ed0bde511aa41c17b234951e660e8bf10b5e309a3f4c5eb0be2536216ec2c1048e079488287e905b951de39d842b2345518e1cb85ed0bd618cc1ac86df0dda506c194545183ca2ad2a0dc6df0bd617b436b863304661ceca0bc42b0c6d4c2e21384c4a573571435252658852461a92fc5bd0ebd) (q (ReplayFast.packedGroup 6 0x10402187d6ac9f185c4768a2c92671d0c038868b1a2224ca46ec68b11b9286e312861f1435543ea878800ac37163c340921d1001579e24492dcab930f6c2c99448aa2f1a248725449a4ea1b9c877544786fe23d29f4c37d2b914e2601f8045086e167c9f45341938e07144ba528b8b4e4a2a980c5a70acd4a2e020803f0716067271cc9d71c722912909c3872c6527060f28c5a8e9719d43a545758d0215d21d1c3a322462702555c675174127064e083a31556169c5094b538b422aae37992129383276c4e089590746293447c8b5314524a2c5008a130b36579c0f2838502d60b041238aab23d54a2e47c91fd8d060e142c7874d1186364c5934b5392b223e43418385003a011431295e3147e1a3c30c899b146a164c34a874d118621cc34186af092e26ca4e0cd110747270430983a305a60d34a2343a3938223e44e089db1492184c8fe8959071629341ca837d00fe01f403d808107461a0c9459301146a084c30b8a3f22c6230c460887316a627bc4d9869717424d045008a130cda5672980ca4d00fe020430383950c761a1caac8a492892545c34d89b2a51747f44e0861312b20b04514839506fa01fc040863d11420ad487d51fd80fe01f403d80811382184c1d189db2516256498095c90b1623e4b0d92bf23fa1684514899b27122802b0dc24712b20b0452692752b4322ec884837902d65682ae4c041007e0672ad0c041007e064a78ec1571e39512687a88f8a88f25641639446a6030df4945895906fe23e24e0d301157a2702980d301275b2af43525301957a0822865c3f722b138e60e2897e9bd725d495f897e996b19ec34188e68c27260c4ed81c51491121e3418dea8747121c309808f0b5a0e8c4ed44878c26023c2d683a3275a121c50985ad0742050c1d18cb50a761b6c15e82c7036e05dc0b591a11336280447c8bc91c7132d62d695a1003e0e840a190cb008601141098403196a4c028d0c5a72425432e38f832b064e1bbc10984030a79121e9d6871f02860e84309808f003e121c34795590db61bd486594490a75121e2d68613011e4eb48d095a1090e154431e44878b5a56840a183a1003e159cae48403090d57261098739064d121e38f8143074216b429e86ef06b2121a8d0d5a10e3e050c1d0801f2342159c30f84030a7a1bbc39c8486a34316948d055a18e3e050c29b961b27871bbcad05191964e0dfc8c853ad8b5a0e8c309808f008200fc4f793ad1402284c2cd817703294eb62d789b2a44f489c474537b87b643ba95fc6f9257d1c96163834d0e494a2e09f82c72c6546d602a80510cda1984150461380a2014c2d683a103750f3607783cc883303bc15d43e788320f9a053c0d5005a00ac05380a90c265724201514b81be5192702c7092b75353e1cc925e9a6f19f49bd4d159c260f449d346f7807e17c42f7928a8a731b7c37586f70a7133f60328d7e8def106c9d64065ac9e0194aad93c280cb593c07480d71c260f442f585f1007e5364b2a8cfd236a365c04e8df10dee353c032917f1a2a0b6c8a546f79c260f4433286550dee030a032c0e92caa34dc63d80e92caa593c67e8051007e02748ba80fb020636bc0328131061a3812b2ad55b2c9d521e2f685ef290d556e214955aaca30efc1fc47cf8f9e04c2b27c0e71b995936b0b80a298cf103c633564581fe4522b18c40f233138167028287277d585e3cc94458f6e070a093d421024d384ea228e12ac2b44049e9546fa8de1dd2b09d5fd1aee4ebab08c0ff0ef5583e0078204ac0308fc8cf429d8cba199c2f685f10462085c10c9131063203dc14e517f80a645fa2a4c417094a46dc2a44d3982b2052c69c55ff8a0a0c7aafec04f009a36aaaaad5551c35376e0ab8dda99fb03a467e55f58d4a082459a4e33820a38caaf7c23f22754ea617993a8abd319742f586550bda18cc6c886c4a56f052495b53dd82e64f7297fd2ff094d1ec62b585090f61556e2f585ed0d86468a6bbc31d1aed51162f585ef2889555671885051a752cbe26584f494b72cbc1c18a5aaa170c2c4b652ffa5fe20c269ecd3d2a1613fc2818d32aa1738642848d38a9b74b7c05954af89024b7263dc7a318f54e7e282942ea7330384a1753638dbe1bac02980570a711d4632a86d70ea14a2e028928aa2ff042c8ba4beda38e31ea202c5ed0bde1012107c5490412152a0f3c5f10bde00fc5f64103845e0a148bf4101812a038c05940098f721fe43db87c30f32054c01c822905b252bc090834b06860024009810302021c143bc81e703d61f0433f886f041d4d462f585f119d1473e33e9350a37b08848cd51b58cca19540c8847125a145a62e8855e9c8708fc39c92649c1b03648de4e0181d207026e8c15722851ef612f92bc8713089418582048557039c3de82aa8653536c1948655192e0cde119926486530ad414d89a919ed0a6e1ac8d7684f30cdc13c838f05360ca41c443378be238042f581f5066e09e419485ed043a38346c183911ba2390a706c5f11c0217ac0fa833704f20a6c1838d871c1a37445624e0d866e0e4413c4e018536556a5bfc6b122d2458a1c4c65d0cce17ac2f68cf705320ad4a3b8632866f0ca42f58ba3066e29bc33f83890546195436b875325420df47068b19164e091c8e74b1d8dbe1b5c39d816519890cde1948389066e2c741c38b18963b0ca458e8acb0712) (ReplayFast.packedGroup 6 0x1c9401f80450cf6178c1d1801f003a260c480824900821d3442688c1071e236cab4897912b638bc44889710dfe30a44b5404180361c9400e803f0706236a00ec03f003a0e0c040401d9112007c00d8725003a00fc022867b0746248c4bd8249072221341c188f2803f162c9f480410666006c3928045007e47a446088bb10d64424021807b29be01fc040801f13050206022803f23d222ec884807b118221ac020833329cd01fe00d87250746247c411897680f7006c392801d0746248c411897a808700745044041803601040218da0808b01fc01f801b0086011403d80812626239c392838312ea208c8d488c70e8e00fa040c01b0102239c39288db0fae23cc444c1c511c11f5e00d872511b60b0c01f83a30fae186446c408180f600fc1c1807f00361c94040889509be22248c48822911325d4343897889bf1a6415286b08103436401f407f80360e8c0218045123a4c4c32983a3125a43a448c407b807e006c02180450ce24c4c65a403f807e137c1d18929149a006c03d897f072201fc0408387073e4112040c4df074624a403d897f00fe208c4028881149a020438a88ed1461020626f8a4d074624a447a82a51bf628ea03fc4df0082006c1be807b00860bd41b18e3880f71c9400d403f89be0e8c526801b027e01ec020804300fe0aec1c382f52c660eb43718e2e803b344400dc03f1112221400d801d008a01fc04086370c76110c32995e291130e7c01f476d870243c231ec70d04f500fe00d8a3f09be293433a83a3125a1a6401f80450c7a230c43989db1112162c2c9899b08e61db447c48d5854a53f2444c01b147e137c52683a3125a1a648b582a511f118f600d8a3f09be293433a8041007e18f42c589330e8d18f626f8b971499184e33a84e587224aa2221c70d0eb9085e16c8f9c80fb1c3431d401f8746007400f80812aea596c91c40719fe64d0a00dc4df00fa01ec03f808109ca085c31280710d16006cb248a4d11f2250c8d9401b842e137c272801b06fa0e8c22188f511aa236c4a388e1057e2372221c3a30c3e137c038868b0c4a184c4eb890d1396271c4c596610885184e03f83a3003a085430f84df00e21a2c02286250086184c8ed838f0c7a24a44bf8a231462265c0f2820307b63f9231ec4df00e21a2c33883a32cc22f6c2c982c111ba2412309c4df074624b45268983057e253446e421789ca006c1be84df0746007403f88890c2659245268a290d0e185caac82c113b6085c51a86db11fe28042c7863d11f123feb24830112621a742f2824906fa284c26f8a4d008a0dcc4d9899b0d021d6e2c988fe8c272224272801b06fa24e4309897512f6260c30b90a90582259c4bb8e2312d5184e49c82bf12aa0ce49a087050d0e556430989490da61d6c10449399272254c4aac3a31246288441191c12c9d254e15f83390e0a07144a4c3a3138e243430b839122e6272a49cc9751bd625ec4c189710d0e185caac82c112ce25dc369858f099a1c04717838f2221222626f85f3111224e4b24897f11b6259c794895f2712258a49cc8891262139412488f913b6137c526867b2b92266c9c48a0115e226ca498c3a3125a592448048898746222449181c51219222603f807d06020da427285f300360df444483912cbd222618084df1112293433d894d25512226382833909be24c41c8888921da28c2498c3390086477433d83a30602251c95444e592b259244a489531262071449c401b803613944a4d2cf12b1139626f80710d1618944a484e50fae511a4a4c4df2c92293447c8a291287266cae489da89cb137c038868b0c4a0e8c30f84e512fe240446d897512be25dc12184438d3a110a272c2bf0746187c46c807f0746007410a8625007e010c2728a1b123a080c73a8fe304b63002272c04323a9006e02184df074601f400d801d00fe250c524895311e62914b248385042a0da44bd82bf09ca28840f28f5111a60512272c3a312460104022861713a628b438482032b76407c2728f0e928701f403f894312b259241b4893109be25544ac894900fe0e8c00e821520c64094183839f2105250e4a196490d4643a403f807d06d2595403f807d06d2418c19c820912cd258e26f83a312fe24044b3897112c625d4341824315e1250e47c84df149a0e1416083a3125a090c26f8a4d13b6250cad0921a9287137c526858f14262644500463d874624b412184df149a1a0c90d884d11820e3caf8853b13dd137e1c5965d0c7a04fcb1992a10dc6137a31ec63d2516250a31ec38b2cba4afc03e804300fe020416996572cca598c7fe82d90c7a418ab31d65705a6597495f807d00fe0204b315665acae0b4c1c5965d257e01f4020807f01023c94b31d6550c7b0da4b24863cacaf5974386838b0de61d4c26fc65309bd5956b2b9654a1e7411c73e825f1fe128268798a089803092460056618746092412388d4acbf28845fd88f2acbb4a2c509565ba4a616f420056578082010c16a82d71e19595602080431ff20b6c790560585b23c5a221c3850d02178c0f2965521de110c93a88c323c25814445444388861144aee8650acab0e14340886f10f221a48bd87d9118209ac2239274ac0b11141354f2992ea236cae489309323010401f859b033924ce1be819c91bb09243a1862500e219c434587d71e522134884859311ba24ccb0289908faf)))) (q (q (ReplayFast.packedGroup 6 0x20fc8c288c12bd659044fd8995152a1b841d34267899600f401c86e7165e13cc4fd858b0a7e16e42ec4063871a1664133867d09ea290c2fd88771086018c2fc89d080c719f42cc8a430bf621dc421882910de211401b803d13a2164c22d8f0f0c92018a27ac267071a168c412867d0bf621dc41487eb108621bc4228037007a175422d8f0f085a192403189b92b3a26f2031c05d00be018c030803d007213dc27a854b0d92215400286088bab162c2c989b9137a154438890e70b6e48dca6a85d4904b19f42fd886f108a0e349bb867d0bf621dc42185f913411fae01b803d0862164422d45f9807a00e42c98b2e8b4716642d1897d13aa00ec01b899113fa292c01d85b92246534c493886d1471168e2cc8037007627544c889fd149616e41cc928c84cf16642d18267095f18f45254267807a00e433d85fb10ee210c2fc87eb04ce1b9c257853f0aa213cc26484cb23da2782257c67b0bf621dc42185a50dce21bc42284af0be60e3442088cf104a18dc11988df122a4d844889377120d237e47688df12de4d844b4937712c1237e3898e210e75233e2f9939c908312cc2ef482586ce0d9465a85de84cf19ec2fd85a510f21f642f9890b104a273c13388de904b233c31a880f81821fbc31889028fd719ec2fd887710861fac4c486e70b3626323f5c67b0bf621dc421803d00722624373898d0b76176429f84f309922cf2373c58f1ea11a461b191f68bf31b9c891838311ed168e2cc8a430cf617ec43c87d911e2166452180370076091c1c1826a8b3300dc01d803d222e1dfc50f8599132a168c348916d12a20df447890ef0cfe21e412395dc8b33445c3bf8a1f00721fac4fd8599067a25444788af70bf11fae3bf8a1f006e00ec4c889d08bf30b04508438d871a27dc7948a2f1466313c503438d9e5228bc1c689c90b1a281c9088992871b27241c68a19007600f4266880f1082364c2fc438d9e5228bc41289930b520e344a582c1007600e42fe837d1392133440787eb05c5209601b803d086223ac22d8825107e3e9c40789c89f4f13344e448eb8d0a23aa1c6cf29145e0e34a488993006e00ec88c8a19132227227a8c4cd101d3ca6475838311d61a0c01b803b2582230c8f0824704d51b9e33d91e90dce17ea787c037007a5542769c58f099a203c4208827006e00f434092b08bf700ec01e85fa84cf00dc01d826699f709d44bd410181c6088c67d81009d874f3c16d87c70f3a001a14ec2d70f3d006e00d829c963b006c58e4ebd80364f7273ac01b22fd394e00d91ae9c7b006ca414cc5803633125ccc01b1731303e00d8c0e9c73006c9174e23803658da62cc01b18b1383e00d935a86bb006c1ae42cf80360b3a6fbc01b232d37ae00d92989b43006ca834d4f803654c268bc01b2a7d344600d9192996b006c8904c3980365412614c01b2a112f6e00d8e0e97af006ca4d4b6580362d920bdc01b02f52d6e00d937c95e3006c9ef44d78036135a56dc01b241d293600d91789493006c8f84a45803647ba51fc01b1f4d240e00d8902916f006c45b4a3b80362d6a51ac01b22ed28c600d91749167006c4594a2d803644c2514c01b2265288e00d912a806b006c01a408f8036023a510c14f2bfd286e111822b2035284e741825b1ff922b6a7493491159282600d8427235928060a6813093df1c4471e47d38d321f4a4a9c04f12a524c618689308edb0b043b649db81c253924ebc38117b50f6601d83d893a719f4aef448b892e122a4e5c0492295271e38b8d4e9367091c8c842dd86fe0b721e4c6610791266e1599598932f19f46fb49918cfa30e24c5c39115b5001e0a48006930703fc9ea497f881a59421e6c285079925ee06d93e092f31c5c92f4977858e2f5a4bac13f27e125c609f933685ef04fc17b42f9827e0be24b5c6d50dae1b6436982f08fa719e43e946358d1618d24b3c24d2a55258e0709414837b05dc0de495f807a502a4acc3c32885255633b95ac803b56dca02400781fa0482001c44b00061e1405a8007002200724a9c0e92c61253622588d88f27052407e85090f264eea4a4c6f30eb1251e38d95cc928713b407e8149260524e67368fd708963f42499c80126aa3f0a498c27104461f3217dc13f05f524b68e2820e925305640e44923827e454a48fc01b059e14ea48ec01b2229246600d933a921b1424a17490588464bb2480c03728dd23fe06d9644902b054c070800922851e4e3c98815019200441fc43e1877e10341f048f985ca075a47ac23705de49ec98c48f3882600f407481570ee9239e0b284230e72159a470c0e101d23a3a1adc35b25ad237604380850c75236e193929f065502e612f80b891b30384a194891807200dc729448b885e1a5c2454889844a0c2c1a49429026d213613a827320511f5e7618ebd04e23b4a1ebcc3d03ca19fc16989dd0582091c1bf8b272322345c450886f10f221a40a9822b22121f6446083792a9209ac07f92eb0ef61e742058787286610fc1eb83ed0fae0e2c9998c4a8faf4d347fd4773a352231c9994725882a0f72335c14f02650e8e7568fab04e63eca056c01b047a023a040c01b015901fe0c081b280f73ef475684811f75011600d80530cd5010e18493d28083163c90e9528807f091c3b98822803f006ca9f83b6803b00f422584132465006e00d813f003a0af4909401d8036) (q (ReplayFast.packedGroup 6 0x10841e74d4f81c2036c7254b7f8cea2dfa5ebcec51f723c5c47f8f84879f03d474842cb85920b2c5eb8d4f079d2b3632b866908ed145e356851715993cfe06e8eae9e7700a40a24f2982a25082787c15f063a0512498c14b12613c2e06e80e31c913c1e0af8f06826b03f409a4a2180962882783c045069e0512748c0192225049e0a88126961b03c45864e8f8226051273fc7b7249d23ce3cc88f287bb0c34ada400b82a2028cb08879d0016205c1ee4e7181c2516a72cc7a30abe13e444c4e5388924ff2710c41328a90c8e19194bc85d704fc17586f09be7013c0268fac9b27364c82082271fed364e114822b1fdd32d680e82232085313e0e7914c91570c6c4554bd9a5f2030a5eac1572a752f360b08c0e842b08bc10a4bb3a2ce533460f8beb2bf630aa4d9d0df29f6491401995108f170b041bf89b322b62282007c273001d005669684eb001a00543c54793881e11fc3c94b9997322ecc74a84491d112ece225844d217d2e6685c8e8f08a243425b7cec50902414a5a9cca9090a11fc76d4b4f9d3e120479b4b47845208ac7f840038826000a509d0f323f2284a4b4c24912d12cbe09e8168963f1a6c9a34b0d8842131a508c559142128d602892d1013a28d41e780349563133c90f8de4910f154444345738b1e15cc8aa921a955f01c4352486188661a5c4304aad80a2394a0e8c1d103dd244608284171c6608244884a9f82aa05640ad8ef6952b015c20f95ee950303d42109438948f056498d480d882620342524a4381ee1b0c51ec42909810a1614291f29473180488d4a3381fa4ec2517c08916dd289e2f182c10e0e55145934a1f83ca44148e192b294333ffc83382d91e5528462ad8adb272d281e1fb8d8b108e45624ffcfcd08a239aa4fec2c105862c624fdc2c3161927de1c88b7293d703bc04749e19e423c0c7788f130baa3baa4eac601269925c6436897113aa0b6479d844d1e7d275683d844d20e925c6806844d202121b672c8e7f05b239c2038c38b00e11cf607783b888f7014c02a8326874f0154119808e85bb0afc702407196a601c437987530ca61d5488c85a70e7a327a038c47b074e0b7437987530ce201c2422d34d1ff911ee42286f323422aa21d3c47b074e1bcc3aa85a7168d0e9e1d3847b22321bcc43691a1169d21b623d86f310da468459a486d88f61bcc3a986530eaa569442f88010b5a48542d38b58874f1bcc8d086f323fe11ec16e83a7163d211637987530ca61cf20e9c1d303e91cf61cf84428a8b06941db451795ea125c569447b86c61bcc3a9865b0cb2194c88c875510da169c4b8851705ee4a6c99e82f5059249e49148183025606342af83bb2baa08f48d1847b18b2288c07780ae8a2f4464379836313aa151401983bb046a446c4b88b530ea61954329886d0e7a2114996842b09ba145c23d484586c644641dd823510da4a1431b8845132127561648ce893a3125c5404875a52a21d48774991810e023415d42dd871e1bcc3aa899122321d4c32984430b4e274419983b705462d6464f82dd15510f5e59d83d7151527461c783b4939f2e741c88afa874f2ecc53a886d17b219e45ef870d2686201c884876f23ca2f5491888d3074e162c5e28de5179927266bd8c84937b1034a2f49b9875606ca4d6c1b52c5a03524d0c08d0112157a4caca6f0722295a4c9d3bf036525f64be8ab093230d8c1da41f1859207c24c6c4bb0972247436183b893130d8c936497d92fa170454f497d92fa4aac556497d8a8e1c84929863292df10ec5cc44fb8e0621fc43592a30c1213ec391454583e20d7c2a2472786721c1439349698d3245ea4b0c3910ed9255e1c390f68c9319246f143c7884a0f1c1f449558b0e044409649518f9e0bdc1648214926324c467a494b81fa4f52493c46707c924560a784110a0a083a0e3c309038e34d45004911829e152c557866a92170394a19478ba86a112c3c54907820a05c247bc5eb0dea1bc23e7c2c705ed003e11187cd0f22031c006800f0f9d23c60b2943691d70c2409b48df820a140c09948d181b256dc70648cf8836525a436c38b26e9216e1ac883c908b0e6c1da483d872e0ed200fc83d0b5a15a4a908ca7108a332c1cb86fb2422169c1c5947b0bb254cc00f4845872e2112404c58f08662022422cc430b1e050c21986fb16c606dc160838102d62026020955d0c8a2022420c38102d6010241ec5ad254920a60ad93f4904b10c45d4859126e508b611695be8fd7509404994da8d934404a1240a18142030a324ca8d147517ee21484c687ff0e840a190df04261aa495683ff059e034cb0345f9805e07ba2eac30b27dd166601b803b007a00e47858e5508da3c1a27bc381128113ce386873a895f163c7a89247172d0e3672f8e910a0a3a2a133c5a72a2d018e2cc826700c612ba170c0f30575018e1338063071a00f427b863d144e234437a862d09e627b42a88711252216fc39d89570bb2177422d83671362162c4c08cb5057e2664170958512a913ce31e84f313b218f44d8803d00724ddc43e885b107a57ac59789ff0b1616ec2ec44f3807a00e429f89d91362132c9bb8df309e50b8601d803906660d8c17089568b474504a9944f78c7a289c3128a3c89eb16942ed445b8e260d6439d86db1bc62a3404085dc84cf099c4f585b3148d099e2cc8a4313a2291c4d682671076) (ReplayFast.packedGroup 6 0x43bc0df8dcb20863c5c00482629fcb155412e86ad26193dae85e8fb89d2b3e6c9638ee29c83013c0248ed89c574e5c9df4d41a46201c4356957899bf3cf47159077201e00249204acd84ba1ab47f242e981ce03a482a425d959a3d0c89b838b1a3e38fc5668f43226e0e2c68f8cdf1fbe393486c8165298a1c4421582e904ba350489581c10f6e289474a8f9b173250ca6a0c165298a1c4428a8e411a8137a61c39152995f013c7b54acd99be43640b28473159a108c9d285670e2232ba6a0c7331a81337e35684bd0d5a433c86c842702ca159c8a583872a660444087915303ea4cb2174d1530a3204fc17982e90de2390466f932e9a834cb417485a283eb353c6a08de91b9e05340fa514ba9ae409a507c9c5141e163c4fa512ba4aa50ec29e50d99e8606527d9c1b30a3a06e27a1cfb3034a0ee2743cf431d0e41fa0facced1b0207d46814fb391a60614899818109f243640dd8fb322551b2674a8f411dc63dd43648898a26706841dc4e67a0ba4c4473351318912414a895cf591cfa3c5c7dc9121946634d44ed42ab837e0aac3da822b238e3a047068ecca22f412c7ac8309208544567ac92b71e2d222680c8f591112410a86cc1a90771433e078930a9e3f49040df81571e3d42f699782a515da2b7a85bc7a30f6a490205bc0b7054a38327d9c39b1cd1241e04d890695db2bb42c78af89f3b43647ce4f9f84563aea7ceceb325ba39ba7aed0571f0a3ee478b80ff01d24522749ceb125ba39b2746c42b0e5a158a743c2d9202939a655482a515f527fe4ff90cf1d26112c85e4e659f3e3e741148fb292732c241c88bae859f0b3c924489d913a24e24ffc9ff1d0e112474649ff889a114485b42998ca6196c14c489d9cd227fa131c67904c62274358425d82ae052c7ae425984b209747325101846a4402889c1511e3d444611a938b249224d2880c1f103ed43de952901ea1db0d8c1dd4caf8e6632a61c385a296a72d4c6578ca894e3038405a4763a1da1d8c90692a5010e0e7cb12816114e13c2e11482251fd1353e7858d4ea1e710c402050f18ba612f2877c15102ae3c82876c763255539a622684491cd1145e1248516a1cf06141db47638b821d8c2ae50d99cde3f7c2268fd88ec717043b150bf9c26466c7e8840d1c2d42a606d80e11c9d3aae8258f5920323aac78b47d7830a0ed23b1c7390e1a1f5c35681a90ec51f5e2e087d6a0eb3f147a7830b1f6141ce0c583b68faf1ab4885930b0aba1c3439f86ad21f21f5c9df839f0eba197483981670e6e0d6499481b2a0e70e7c2ae870d0ec743e488589a10ec51f5e2ae870d21f2442c4d08c9b0fae1ab41cf875d250e108c48e87629be737cc7374a498dae1bb43758a48a0cf56ac6784f0b81ce3c2a832c14b02ae3d7a79fc0c10331392e7258f3ea09b0c3418590689ff73d9c7ab83071ebd3dbe1ac83991ff53b7676e905501ba3dba379c6f30ea902b607980aca0932894a224ffb91363fea3ebc7d70b8215723ebc7d702ca1704819c42b0abd402e1cf83b89e73416c78b84ed209d3bde8ce81708faf1c3435690f90b82268488582bb0b82171c38690f90fae4efc77b81948faf17042e3839f0e1a43e43ae81b30ca605842af87d71def01c42d547d783661ab425e90e51a3e434428b87d71bc652d2641d00b1dee3ce22fccc83047217e280bcea703ea398a426d3bf03291f5e42687d7202e4122173c2e724913dbe7b7907320663b74007c14d001d4116a6b9028a08315f42d54439887202ba7b5c04b1ed540a632a866508e1409e32a866508f107c617c81f105e9405e13b90169fe71bb43758ff2a03f042c91f400f8616003a80dc4232a71021e04380830ac540360b08e8e9fdb059c1b44fbd847a27aa426c84d0fad3ba61cf81b69dcf3ba47734fa3883a101a7b2c247276932e62f185e519712186123838310c1320e0e982d111ed17d62fa8c8310dd2ade1c08ab69e9705448cd4efb82a2055c78d4ef785b241ca77acef71df5085e77a82171f653c5678a903f05b23fb253dc6750cf229ea77bcfbd05b23e8a75dc157272139ae027804d00923aea72bc039007a00dc72b4e4d9c9a39aa773cf4b1dce053477b4f5b8d5a58ea726c0e71c9939ae72680eb01c639aa72ac039007600dc72a4f559eaa41947b2830b204d3d568068f5b060e3d52806c309061a406a7ffc30927dd3fee38c88da9fef026cadc4ff3823628c27f7c5ef23a53f96213930c9b9303a4025814b28ca3722750c04b1d413f4601e80e91fa1392e0738e4a859f01dc1674f3f9e7e392a774c1511dd13f8e0a59379037d3e7e113822b1f3d3cfe0758f3e9faf450c8e4942483eb024c8a195d10f6e0a949d141d383a607d42f886f09fa3104c8cd4ea1809a01247504fcd80aa08bc0474fb5a0a613e4922495792ae1b8c93c4fad83463e1278eca9f1e393eae07280e91cdd3e9e04994049d2303a47484f4b82a605440a48f4a93d701444f54eaf9f0a39f44a6904e803300640614df39f8a3f4c6f98f791fb2054c7104eab861a4f4273cd05d0a063d621a3c30b068d399e76292dd1cf9393672680e101d239e2726ce6701ca3ed26a7cd4f1d5603647334e499c9a3abc07280df1c913abe73580d91d5d393607080e901b639327a8c14b11a13ba60ab814b1dd13b0602880ed011d3a4606d8ede9c974b248268ec0879f))) (q (ReplayFast.packedGroup 6 0x50429e425d8b56097425b87a10869074e0609026816f171405b407f84a61c4403f85eb0dd61b9436b8387255e074c6cf42538e7a172450b88e104a6155c2aa8a3a91c301fc39e85c919591cf639e82530aae1554448c3ab2a4e28ea39ec07f04a60eac9468cac8a4b133429241798d16189466284b7018205e2367c68b096e030494386c48cf73c1433d937111851b2616091aa84a7234c129465385860b0458745178cf64802154c67b12f9094e1c380710e22155429f851705521894399873904a60ee41c7837d07ae32cc364865314fa57144be46538d06091c24389d70d9e2ca49058b5e84a7189432f83870d161b143308253078e0fa46f18fee8a2f145c25e865f09260e1c0388555097e4e54078862507ae32cc364865315511b262c98bde8ca70e1c1eb837d2436230c413865316522cc44e98b5e8ca70df490d88bb2212091c341871113ae194c1c781891f65194e123868306fa0b044eb8379071e05ac1dc81950e6e32a228bc5570aaa0aa425b8434893f1894a518cc4886b0e1c21a838f14f510d63188625198a4f148d98bfb12b90aa6656807f871601fa0bcc17908ed0a26a3492df1c1905e621a957c816f134cb1c407f816e0aa41d7807f05124b4435683cd02f214740d385c50b56347c7ba8fdf20fa3e6c81d88e10ba905e6154807f0512234c05b83ab075e4b4435683cd09f205e4715851682f302dc1d5947b070e54cc1d792d10e7a014428c8161033e06542d5817901aa127c56d428980fe0aa405b83ab09f2234c6778fb302ee06140c481810512147468f8ee32192434424086c88a2f3f647b88f5511c23f8a03fc8d300fe127e2aa92b880ff02dc1d783ab00fe1cf4028849f034e067c3299624893f02dc15483ab00fe127c28e80b700a2145c9df865395b6155c95c4517816e0ebc21f851702ca3ef228bc6ad079a13e477385171f56278473092410f6a1edc3d18a251215145e7ec8e5d11c206fa24fc1b702c23ef224dc6610ca6588a03fc49f0a36147421f80b707560ebc15484f900fe06cc77381850312392424d81bf1fb248ec7ce449f893e145a3a5c7170ebd145e05b83ab0375127e15480b70756148c290875f05132d4c602427f84fe0a2433743038cea52343a542a98d5a523c05b414180a605040d58a4484bb094c2d540b784ba062405b41f58d4a08245dc40b784ba064405b94c502ce07d4215825d278e0aa42e2851706050aa605b94c502ce0ee41cd924b03ea09740da82a90606451421e80d486070e2c2d542a9816e53140b3842b03ea4f1c28b41f5860602de12e8191016d03e604d801c816f09740c481f50e72098c12e81f5031e02dc44882a90a42014c39c855708561ab487880f9074e023c10f862d269637cc78140b783ea1ce413180b6855741b479982d9200902de15481f50a4209740c7851d00a61ce42ab842b0d5a43c407c83a7011e39ac10f862d04724d2c8778e551a9e337c24f80b6855307d4290851d087e39fc1548fe11faa39bcaf38eb2855339fc0fa852104ba063c28e87390aae10ac6a7843f00a6393423180b7a1de399c05b82a9054e0aaa05bce5700b206fc8cd87b7144a396c2068ed7016e3a22726d0ef087e162c5a980f91c9a3d141d3808f1ca208e42cc90ef00b2353c6338cde9cff07d40d58a7a9cb73e4ca198e8a9ca308ac65a4e4d9f0a34d63c18e7c94f71ce41dc41f584ba06240fa48899a6a28ca05bc7b50f6e471c51280b685cf08e41734517887e3b9c27c85171f7239bc0718e608a2f145c7ac85f99cfa4e647c2451781ce17e428b81be8bf3039c7758f491cbe39fca1945178f6a1e8c44c81331e860414728449b8f6a1edc3d18a25093651a47a18ea28937396c44c8e5e83eb1ce412e818f1dce06442c586ad09f201c46f1838707720e6c1c781f5097a29ec7b58e4d092e3d6c28b89d7180507d639c8ee70e66155c388872109f210fc72688891a9e07d40da8e61037e14543db85f9144a126c80b88d9285e397a444cee7085603c455683a704723d7444480e713c206fc3da87b70f46289444c8f492866397a726ce4d1ed639840df87b50f6e1e8c512890b1dd63d0c72d490b91323d244858e5e9ed739347b88fd9285e3e52730cf031cde3de47308f4e9ebb3c0c7e28f4f1f5241d416c95b49e8b3a2c96e8eda9cff289473f4f438f6a1edc3d18a2525ca04ca777c1052859398644c91b9286539763da87b70f46289472e88d91e8a22647774e5d9cc239747a0c105276137ae0bc8dea8ea31d4478fcf1d1c7d127e24f919a9e3b38f468f400381ca000a00ec0e900393a560a88fd6859f0b1c16748f982a23c7246fc15911bd23ae0a588ea89bf19e426f410f821e23e209ac1490269249e2108926824b00e40924d1187423442480c0e11201333634a8ccc98b31c6c62c4e2b980a125c5ef4d419cc6096c7be4aed9a3e38fa566ccb317be164c619449b9fe24454b02904284bb09740b394c50e720972174caed15b1098e0d583b884bb09740c58acd1a82098c7a1913709f20ba446983b9073642f424d42e99fbe3d047cd82e921de03fca6281bf02c21ed4b178f748937459c7ae426391a609747158f431fca392c1318fdf1e3e1ed48e3805921a23d0483e905b21de3a5401c822b0936466a131cf431fca3ecc1cd93eb1a8244dc12e80b106fa4cbc7258f6b217a) (q (ReplayFast.packedGroup 6 0x3b767df815302ae3bf2745c417094a46dc7454c458aae15540474add847207ba355c6ab18892b2656e81c515913b1e02780491d8d0c7e20b831e9d17105c2a54b2d8b5e2cb273fc1670abd09ae0f2867f04d527462e589d09437172c50d4e698e0e432a691c247226907363b781cc99174ddc6454303854a0c0a629cd2315152a3e34b8a8e982f1a0c6d6447789661a2c23b4b839706305c0e28c528f172fec1c7878a96ff563464947d18cf20a9412182688d9b178ca1546c783763a3c0dc46af82be4ca22bbc4cb0d5d124613b849086271b2c36386cd062615da324c64906b2378c1cb855b0ab211ec51d46af8582443224ecc1317e207145bc447d8c46023a1fac5e50cea1c048b18b7f11862304440887310d656f430486af29be1c8c11183f5093a11f40ad877711160c7c3e88249049607141024e6785824b3272ac76b172d38ae2dd92568cf7178c33d44fb899e3812182d4df060a13ea6f7c243195113462f384d1114534c6371873a99730c4c2bc4ca9886645846f2443d887a10ec8da8034993b425c7b1850321391926389839706b21cec23d86db0c5e192262dc4cb25e92bee38582c311452b3648e83ba954702c49d947318e620ee2518ce951d05286e4e4909c81bb273c858400f81ba003a4e8c9c92131259e112822b2031255685480d91d6509b620f826d074d1d667e08eff05b23e92041c08b01051cbe3148627011d1bf6113822b14364e2c7fa443988424952127c24f087119c63898d4e879310941d3427d858e0be20eac1d504fa09421d9c0f70d8617ea1a2c7350e5e1bc2126c155024107b6aa7802b298104a607980a0807f07b401f8e1307a21b5c32a87591d7a065c0cc824d205244742028a311cea04a467e8a5f1bea359c6f78d31273e3522126d2d10b96074a0f6ce3d007f07b401f89c9076609320e9c1b9036a0e5c80f403f807e074c84e424d8332065c01f94cf29a2093480f41d38766065c01f8a5f05a6074c390836307923f7486a907b02b2070c3da87b90f461fe41a2834b0602089480f90390a5639521e4c03f0766066452f81d306c610dc33885850b06533c654843d0dfa030c88d83c929751e8640f9576876705dc4e4803f213a0ecc1698177007e074c39083630ce23f7486a907b038605643dc87f9068a0d2c1808225045240e480891290c32446a338d32f070632ca21bc36312ae0eec095862f14750ece0b58a5f16b22aa4160824706f246a446390f519650ec6ac58bea84ff13fc208854a807f00fc0f6c071257100fe2e5803f0ad209fc0bb819703320ec480f843702524ae41b18ca903b60ecc87e92fb09b200d40f68cb318b6327a1d9d2d103660e6c99f8f05097a392c76e96470c2a0e0c7c68fc71ec20ecc82f461594ea2744551443794be3e3484a8fc71ec205640e181050f6a1edc3d187af10264fec098890702e2422c1618ecf002249140d892d1210a420421f841506120f7c6598aa9193a2d621d9c5d5204109fe0bb827f076339fc21b824c84ff065c95c901f1d1509360cc92d1032e0e5c73f81b3087a454caa783b2807f172c73d81971cce407c0cc80b125723a2c126812906c604ac6548acd086e43f479f80bf04fe132437084d918be00d497981cf03da0fac23886150ce200fc1d882a318c632b45ce8ca719721c1ca9786b1058658fa01fc39b155232ccaec8cad15f62e74734803e849b065c80f92b91d160664566843721fa02fc4aa84db09b2022c0b180350f4206cc1d88e2b12ce0a2c1264e8b8332554c9df81b31e0a43b47454f05875a522c2c390fd087a553a745c199032e0eec1b389550f12263a3d0c39b0f4232ca733c5cb072e39ec0cc81971cfe10dc21e92d12a9e399c0d94e7f832e161c582933512a92d5e370948b24f20d9c0964a5f94be0e049de4a5f96ae0e0c52f41d3a2ce20dc0e94e7b82ee172a736c2c1237511be237909e8107020c2624e6b85ae4e4a733c3b11cc30d348a94e5d81b60b5cad84e5ba1ae3dd428290c89cab3e6486a8f731ca2431a36ec6dd0dd20caa728c10527f527164e2830e9c9b454c0d94e2b876237ce079823d05750f2638783c881331c4c46d40978132025c4454d4f827e4d1213fd0fd09b6066405f84d9006a11ac0608197086e1d041dd83b504fe26445178d4f0259259e37791a312ce28ba126c4370e821a3c337812d049a28ba6a7c2c902560bdc11a808e9a77036cadc4d23854a2b7a670cb8b038a31da66fc991261d0aa634182a899530bdc99e86ef12de161a61bc6c307752c3e9dc8cd086ab0d5c1aa808e94f705dc2c34a05825a29324fbce2b195912de25b84b1011d278606d8ff693af03d4050449f8c5e127a0bcc62f02f12716ad48c46931f196433086c492bb348c585490b93ee2b3a470ce1308a21124670489182860e84193473d8d061cf23d0cb5915522e7457d868309c91cf612391ba8d9f103c20990b2886b10d47db80e31cd910d607380e11cf509760b2961e84a7109ca4b41d3a2ce30c20a0c71f227d02de4e28a0507b6263a03fc07104a6199405b807f259e15542ab82530caa19949d2807f04ba0ca427c81410a3a33f40e98d1f1b6635d469d87391fc60c2c6ef41d3a74a409c88e81d3031606147f98435075618fa0a0c55504a64e9432e86eb0caa155c3888c3711223af466286c50d9e390c9ca94870772) (ReplayFast.packedGroup 6 0x157c64d81611491079e7098d7f1c5a367c6908d591bce08a447993f8824b040c00a842b0ab617347de81911c2638b47228d01284e33aa081c11b002a10ac32e86550d8a089c8ca810300fe157a081c11b283600542f685ef0aa24d7cafe81910205046e39c80148207384c01e8d7f1c5a34846ac8ceb02a2388200ac0152b4d02e667c81032bf902de11282231b79006e6b88d051a86352c49d8124802b00540b18319003602e40cc801505da02dc00d801522a614e42028cd91a7233f470983d10cca195405c8479234a046c8728d1f1c6235d4aaa892c8173006c32a80150316252405b80f5234a058c08d8429047e246454a804526c6279c50795548037005405b818d2782063c0b18e13007a17ac2f684292ab6489400d84431b9a1ab405c8db91b06013412c81e71232042c07894871a7233648cd829a84b30134709803d00a6015c69c8cd92336350c669825902010a6e7b987e283cf24640788a448173384c01e8df51a92343466e8d891b7e369c20a825b009a040205bc0152782058c08d8e1307a217ac32a85ed0be217bc0f38181021a55841698353271a0a6c814894902fe02dc71e80351a3e02447148d9b19ca37e46d9844b01710a6e00a818303cf005408d8e1307a2199432a81e708ea0a6c8d2819905da454c69c86f71c2635d47148d5519ca112c3c1429b9c260f44332865503ce11d400a93c10236238414d8d6d1aba334c6b3844b04be29d214dc0152782238432a86d70ea6389408d8e13007a01941b1829b14be369c6868d89009a46f2470c18f0029079e00a811b1c260f4432a818d205246948728aec802b35fc2f580152ab601940f38fe51c2600f42f88ce91b9a0a6c6dc8d8315e2013429c840519b2466a221c0651ac2038c66942fd80ca466a0f3c01502361c840f38f33032a01c407a91a51c260f4468f8a0f223a3fcc0af891883cf046c32e81e703260a6c1ac83a91b82110c4e78d0e83cf005408d8e130bd603d423480b70852247200ac11b1c260f44712801520520bf40f38e0911c22ee4591c4e709da34620f3ce130bd602dc71e87210caa06140f3894901f6347c6968e308def01c468f401582360bf41b180710312061c52f801485fb046c39082fd00e20d8c1d78a5f1b0d0bf607595d31c4a1c8436f823f232a531c93c829b1446374cb098d091b0903ae0328d6d01d6358208dd5a702360bf40b1831986c6558217ecfe505fa384c1e8955b290e584c66c8cfd26a20a6c6c28d831b322c8c6a3411b8dbe1b5c39d82fd0236058c2f585ed085208fc91284bb17b6011418c96350b9e06641768b92863308fc0b1831882371b7c36b873b06c6046a18cc0f50bd617b421492250966006208dc2fd0bd617b408d81950b9e10a411f92250976521ca4480451a7a345208dc2fd01ea374c37586ed0852556c11f80450236521c37b961319b20c642e781b486331c840d98dc51a120c6467b4cd99c32384a17ec6df0dae0bf439d489d9c260f446b68cd3113a35aca578cf085fb0bf466c81830bbd33666ed82fd06c64f040b18e250bda17c48a9812d19fa34e407d8359271a3f3c6f88d99039233643da83ad0f4606cc7de841f1a4e04c46948221061a3632694cdab27f636c2693cd27044234a26f8ce13007a1dd48cd8a251ada350ca2c8cd29bb70bf40c685de9b8f16fc80f4dc599fa34e46ed4d999aba08846af4d699b3e08846dc4d478e42384c01e81c923361ee44298cff1b3208846d84cd99c2600f40e4919b0f6e360c5128cd91b8a25346a34d0d9ace05646fa42fd85fa35a200ace250e42384c6fa8df119ba00546864d2d9a5a346a17ec5df030e1c8470982fd1c6d361e7098df51a1a4edc6a44d859fca1c84709803d2332466c42a8d711a9633fa684ce131b06371c86e8d08844f3f746c282271b0d34e669c8fd69bb71c84709803d233646646b88d7510aa3fba6b1cd631bb635c267cc04f009233e2712ce13082610547124fef89ce33fa7f2d3cd27b538263908e131c6238a468d801519c935a67098e37082a1c847098e371c5a348400a8cea9a97384c1e88d689a1f1c847098e091a1e4edc6a54d6382b605646b14fdd9b0a36f268ac6d70dbe1cec48e8d1513753f5e6b8814f1a493f3e026804b1a51365e6d782211b2d360e11382231b0515762ae803e9f7f197432a8fbe9f8301e403b91869a5f34bc6b1814d1a4934be0a581571a5d3efe6fe86c49f6f185c7cd4f898d7253ca184cffb06123e227d9c14d02ae3d3a7d7c13f0dc60b1c9944cb58a5e407a2bfc7410afd259e4b38cb49f57106c7ce4fa5a05641347b34f9d88d24e527cdd3170d89386620684151c313e6635086389f2704f40d94f478e0a3d1a7c6c039007a3cc27c4c30d20393e0e07494649eff288c44f4955a15225547374f73a0ce35827aec2b71eb93dae2a890009ec301fc8004f5d80a6388c7074f55992e3d527adc65b237d3d5636286a125253d36308951a9dff3bfc0ab91129dff3f040a98efe801f003c7c44f478e022e9a7a2c39703653cfe06f8ea5890a4b1a007cf471d4a3e0c0078f7e9e67384c68d8d55276e38c2782c40d082242ea77ec20918593ac67588faf1e9a3f040078fb69de700e401d8ef29dbb03c489648dd82860e5c0dd426d84da184446e4a9f882e104c7e748f991f22a7c76e421d843a086c015808501a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26209800882833dac7b04125870239b2088c11116ad046e3778dea821f052c0e340d981b21faa081c143028100560a680148203039c49840eb862e043a05cc159125902de37782ca80cb039c7cf401b8b5e2ac200ac225068d002622580e5286a28ac2564003802a3f040048003002a384c1e88065003640a421393c70006006c70983d1223a01948148427001200542b381611d7a3fca032c0030012005470983d10bd617b42f78633003610fc81484b12ab637f419b84031ac602dc352820918562fac70f83bf12be0fdc032939b1ae1006e0018751001300547e08d7f01d602e4a4385d100ca005419b95fd24ca08e410f80890bda17ac3198e430dd61b7c709803d0bc252e400d853d070e454c092919b039210346ca8dd50012344a075c0b9002a4b5412c40b98172000c2ef82fb0972521c075801b0316000c2ec85df290e336400a8e13007a1b7c376955b1bfa0cdc9a884431ac6089c8e695fd04f2371c6b88d6b02363492075ccd900060054709803d0bd617b46ba8e1b1c62019402781592336087c31c40b98006177c17d84b31d7a02e4081956d1afe340469088ff1ab102e60018e3e8037005414d4003802a3f0400d955b000604049ec40038006006c08081e7002a1bb42f585ed25aa18cc6c886ad0652107c11587e90172063417b8a5f01d508ae00a86ed0fd20be412941e78036000c00a86df0bd617b431983ad1c5e4ae2075cd6700ca03aa080c18900361fa40c78003020200548b389c303cd04061d7801a816f02dc6d1822b1b49006e00d8100853737f461b401b831e000c00a801b085649ac8c342539a0e57d200dc101002a19742f586550bda18cc36294870322110c00a85ed0bd618cc7f2865d0caa1b149328239043e0cdc3568e13007a3364afe8dcd29d644e2001c0032ab6005417d8fbf0776063c00185d3002a384c01e8fe505f612e47df9187066e521c10f823919b257f403784430ef21ee41dd80030ba6521c66c8fe50312072400d406f83220eea001c003002a4b5400186550cba00542f585ed262a18ca001c2530006060c12c8e25002a17ac2f686331b221ab4194841f0fd202e40378d63053633f46cc8df080df00546c8841f017217b42f586330fd20ca435685dd1c4a0bf467e8d391be201bc6cc42fd9cc2371a037c0651c260f446f8806f039233543db8221144a335c6a2894d1b5d03ae7128e1307a237b4686806e8007094c00180ea85f700545a5400384a609643f483af1fca389400a8e130bd617b4af48633083e1ab419480b9053635b46698d4b1b32000a14dce1307a201940378cd517aa336a00dc6ed05f6387400d42538b4a06440c681870bd617b42f8825929b24b4412983b5111e33cc0f34253a5a217ac2f894d904a63f947128d7719e6384c01e8d7f1ad20bf2129ccfd0536341c129429b875a06ca13cce13007a0bf212cc0150bda17ac32e86550d8a18ca129ce1307a235fc69093a7024d01be0378d9903921eec40f84ad1b2d01be709803d00de466c41c84ad1ad905ee1c184868237139c51041039646384a075cebd03250056075810302361bb4ac8817b002a008ca99810325b2046c0bd80eb1a0e25140bd8015126e17b44a780570aa2469c49f417b8206046caad80eb04a6570c0bd8e1307a240a432a86d70ea63c7a0bdc1030dae046caad947701d619543a980151c260f44332817b270a11d458e933102c202fc0c38ff282f7040c96c82530dae046caad80eb0caa1d4c00a85ed0be217bc12c855702ca16ac9af817b05350966081811b002a10ac51d947684a7040c08d8015085651dc2ad8a3a820703ac080c3b7073e09e2075ce1307a2040c12c8101002a01fc075825902ca40ca075c0eb2ab617b42f7801500fe4d7c202810304b2059407585591f7a094c44e81810cce19940578e7519fa02e43f487391a5e4b6ca318318880b384c20684131c2d0c66709803d1ad2466a12cc0eb0206005412c955b20890966081801500fe096464d865521ca3c7a12cc01501d6094c08181950ab615647de85ed0bde01fc9af80b90fd2384c01e87392ab6176c44e8e490346049496d94631ad242fa129c5590ab602b4010954e8203062c81340eb81d6040400a40eb802a040c12c842701d601fc64d855f02c2094c70983d1204e061488e8ff284a7005403f80eb0206326c32a90e51e3a094a12cc253020603ac00a8e1307a240a403f807119363c72129c1031c7d03ae00a80eb020306042f685ef00fe4d7c709803d0e724ea4113818b08860e1c8a98d2f275e53fc67b82531ac235ac6a18cd32b82357c206810084a74ebc709803d233610346998dd51a9a17546d540eb8cba005407585d1242a09e2075c1030bb6197432a86c5002a01fc39c9351283617b42f7935f2bfa089c0758253077206a4709803d035e3b9c85f8d6d1a0a350c7298d6a84a717846ba8ddf1a36366c77f806500120722081c18f020501fe2a8807e8207005408185d300fe1b7c1298dfb0631094e08d80150206174c03f93510322062421385d30cca1bac2f0825904a658e44e48d9d1af2378468e881519cd094e2e982530b3e172a18cc5d30bd617b44d09416824b05440ab8d0a8207005409281890205049632e85eb0caa17b43f482390d8a505a081c11b002a040c2f685ef024a01fc9af829b8172079a12cc6df0dca) (ReplayFast.packedGroup 6 0xd9c4c6959919890b76071859b0b4e16942c582dc87fb0e1c21b42dd863e1994266848d0bba12ec25c83fd0cde15fc1be89fd0c3e1d3416e88c12a4257c49398b8a891b0c7c2d6831506fa10dc5e4425994e625f412c8a5c85bb34ac18f8665099a586c16e8ace88ab1a0c3408a7287fb12ec25c8a4315990b765b98be305ba2ca2071c0e318760e4e2d282268597308c18781c5171d09b62f28aa0844f17042d98abd0bba24f432e40e38b36169c0718c950b4e089c0718cce844f038c2d385a50b16312c26682cb04da31e41c9822716da19c466881e70e0608ac66590df182a0fbc00d42278b4e31e41cb85a517d210c4625858b070e262411381e7023a2d74292426d872e16fc45281430e3e116c377853504da0cc21c9c5a716164cd45b682c10b4e312c63c82490d3216945f48677086213345278a4b0b1619c466881e70e064d641c98d5102da05bc1fe43938e06162c0b5818916a220f445783330e510b2e2d285a717d219dc2188c4b099a162c5878bb105960e6c4c48c1515762db434b8497048e1b3466186191996179495a877c8597169c5d882c3161e16945f486770862312c2668a4f1496162c4ae8b0b0d3209241658c790e1655946b7935885974a444438b6d09260b746658c150d9a186466140e38596038c2cd8c908597038c2cd85a517a6309cb2088c310e619d4ac38bf88447166c2c58c2717222dfc1658aef12c2088c5a692910d190b2e2cd8c270b4a2f4c2c5839b13122a745fc8b4d2512572421788bb1912348c30c8c8e84470b0c4b08b4d250a381464740e38b4a038c1118be50d0210c462382cb18ea49fc60842cb872e1becac4884116cd088e33a80e30b4a162c1cb82cb04462f043a288bb230a0e4ca3e848d179622940a1871f0dde135c106833084470e5c33a859b0446543ca8a96410b5a05ac461845b2b1221cca928a552b0e2fd2111c59b0b16276422a845b1892144c60e8223114a050c9e18c428a2713e4a3c88588597162c2d280e3072e19d41658acf049212345e586fb2b122ca40b58124891b19d43a288bb230a37945db43938b5a46345db42cb8b16038c16596411176442446188272a1e16b41cb951502d606dc18093350bba454c2499171292a0f447058d2b03861ed43db880b144a4f2c1818ac507264d0a165c4310b16166c07183970cea2b7ca7c82490e8a0b2c46188bb02d6222c8c295890d9651e48fa44558b5a16fc99a8b3b0d56307218ad61b054f48045db424ba03e0be2071c5a50b16038c623824b073627145da898914ee2f946088ab516ce091c94495c9118632f4ac78619198d092e4e28be5175a2c1c2188681072225841248b67250a0e1c66390ed05465202071c5a70b4a162c37280e3049619d4af0849d0dda2e5a125c39b131219d44fe8d2b0e9a230c45d824b176e29f42198697048e348c2898be10c322f8a125c6750e9a230441f86e7117646144618827099a10c44008cb70b5a05ac0b6816f0bba06e424980c508aa0f541ed83d30496179434a92732c9629ba125c431105e19d4153869718a2123402783fb103a1d9c2f4824b11150a9e3338b3081c70c549f586752bc212743598ed3092e1bc44c28baf2a2a59040b6816f1186209c439937122e21ad41fe8d7d01c60a9cafc46f1858607141c886eb82f62ae2359c60916110c5633a93eb062a2b3c5db86f104924a449428bcb17c6179465443158cea1acc4fe86f7092e0c5451b8acb0e9e19ec12488c3174657ec30c8ba6862b1d4426683150dd51d462668ac507021d3c46188c1104e4ad44e98b030c322bfa37bcad516f2258459846b3a7d64a14337836323ee177415185ad1002217c44088730d66125c56a8b7911da3032378c90b159e1db459446eb92c238145af861916c51b962d2858b0dca1bacaf0867517e22a2c94486ed918621ccac346eb873619d42c5898917e20f5c5458b3b0c32091c93a8c6d18851b965c08adf05861b7e1c8817b151519965c08adf0dae0e44124928506c647dc15186648daf2e0456f896116751abe2d78ba08d570e048fd43118e0a0c42338cbe918961c4c1ac873b0dea0c5466143038d320c0a18ac43107b60c52337c38712ae43b409580808ccf2de460592b50c323032332cbc115be2e046218431290119761cf86c7014a51b479d8ee88cab580c32a8c96862b24cc8e785ad0629195625d84b906a9182656f81c515950296052946c8aff2d6c30f88b88007000c2bf45f180064c722f7c0031f1117b60018fae8bd7000c3574129800604a21a2c00306890bae00182ea8bc3000c33845a38006275a2cfc0031a9d155e00193288a73000c5ec428580060a12050c003014112c600185a288c3000c23044a1800627ba055c0030155121e00191f288f3000c9ff42f180060bc223ac00328b9110e00193828813000c20441158006045221dc0032659101600192f8868f000c8a04337800619ba194c0030de10c7e341868114f90c661af836117b50c5e3808a8e84f30fbc13c4305805a00cc21d88b285fb1aac18742fb95fa379212cc3812b89088e5cb88c110d6230c439867526de4d9466695cb29be013411184a104b10b2e2188675172e209493788c285372e5c460886b0d2a0c149b242798e02094a12cc15b063d094e34a8608845717947334227869a09f20f3ccd12a96312a0e3c6db1a61)) (q (ReplayFast.packedGroup 6 0x163c2f18dee8dcb1b944f1896d1376133470246e58bca1a7c9bb83f710fa212c63884cb11c51b7e490890912261924487447b88f61b5e31285a50c6911ee38986250966197c4078053004e01542d287ef2b261544a2087332a8611ec19683eb058e0dec25883ab2c791b3622687828d9701a40e0469d96aa160a2bbc7b50f6e471c3d1879927c2226400392f10e1615da063d1c70f96583c06346958126038469d91432bb61edc3dc869f144a1fe4a3480b3068610bc1218685044a1f6a319c2752bb51836354914e8b3b0c34b0a94028aff3afc1858ea289c32b24187449182ae278222cc3fd0bb10fd6117857e87631a941d2c20902d9048e07e84ed02450c4651e85de85bf1a0c96094ef04c90b161da83bb071e475a14dc05321fd07d620a80b882df05b41048aae82db30cc1628c2d03ea2cd40b688d30ec64a020b6c16d2406359456c82df185505b61628c2d0c6630c414d8695183e2ee40b78ba922de05b216fc2c5185a0b7c5be8391040623b4441877110f62a1a16fc1f5266a2cd2162c2c5186659245be82c3073e234c4ad8dfb110a306460f86ff17d6554c61584cf07ee2b64101869d0c190b160fa8387166907d661988d3183207d4616964916fa138461587090bca0b04a66895b183e2fac2678a870d3616720fad4cd03ea01c48918c3115b24aa40fa912315b21a64124807118620e04160838f110a4a3461585ad0b8e17245f58c1f18321c1c24841f585821a9416f838f110a30ac2f2870107ea2df41c88ad9241a480c2e382c50c6630645d981f518610b7e16f83f516f90b7e35282df15b20b0419c84e124ee30aa16fc2c121f2480c44d86ff0e2a30645be8c2b0bca0c449bb8bea853730642e3817705364aac352429b8b8e1c8414d8b7d074a0fd48c18efc8537171c1cf85471032298c14d8efc858b1a941048247150d07d6a6688c30e8a20442c584cf2bae307a0b7c6a5041218cc61886a504121a540fa88250d96133c1d88c1924062b620b6c6a5041205b40b7863318620b1422c8b34858b1a9410483f516fa0b0c38294cd137e270c796838109ca0ce446088bb15b21f9c435920305be1c9c60c81550246133c2688797058a1d9222cc6a5041218cc618816b0ad253341c3869503ea391c2d58431033202c422c849717d51a56352820907ea2df416194cd2c1a307c54386cd048e0e0c615874723761a5446188c10ade49ca1d8c2490d4a08241fa8b7d299a21c41d8880487eb1a9410494cd0c6630c41fa88370e8d0fd6352820907ea30645f588c311024ddc3668c2a87eb1a94104863318622fac34b89bf138613e46b286fb185657d41c083f48c671ab4270838b223218ca14dc58b053630aa366c4e1257117162e285bf0b92321460286cd0d4a16b40388cb31866163c8ec876f118a4a2455446cd8b7e08242e48c328d6b19dcac346ab8d3617942198683048e3d946919359117615b4944467189a625bc8a2466f8b4e07d2333cbc5179617042a392a5178e1d8c11346658b824a3232ecb3d0b36136c582812d24b5194e5ed8a3b0d8912461fb85e5099e10cc6c5860d26b220b4248910e8c9317943838c5b26ed0c4644088b511061fcc43e833906222e546c5422b8e0208aa192c325196915fe99f89508aa722140d7925288cb1a5c8bd445d88ca117419b414f829e03f444c84e925cd14d62a785531475144e1c1859685330ad464b839504260a62278c1a507690c56a2083ba84b30c5412c80e30ab615642e683971bc64a9c7de81890371123656d89a8862b18f42c5825901c617342d2859b091a144c18a84f1184e2f0456f84310d320e445458383104646c4b25880489e3162c12c80e30b4a166c2e6848d0a26154424683150d1a0b0c29a84f115d60e440bd8a9689e30c54278838f0722242c4c48ac50702314456a44f18e160b0c29f817b2ade0e0453e955f172e230441f88a324e213c229ac2c315de0e440bd8a9c8a272dcc5c884310aa22e2c3a183151596144c1c78989146e31445bc45138d3229bc1c192892362592c46143158ab615441cd83150d8d12365d685510ab612341c783910d8e0c54583448d858605ec55a43158ab22844068891c84b3187c12c401b87ee006a12cc48d0b9a156c2ac855114761ce41dd837d07720e3c31294d30b1616942cd91f70c920f5c3a18259062a096426682a90e9a2304a9089fd02f649cc537448d8c920ff218ac31f17920c5221bc69b26b10ff60718b0104450b763868cbe84b3194c0bd82588447169c11180e305ba0ff458742dd8b4e088c58785a704462db407185a7044610dc4ae8abb17f6189466142238a262e04071848d0446162c16182dd070e554c36f86b285bb169424e8bc10d02162c36b8b3b2aa60e040c48c5105ba3072292caff0c2e2c0a289c0e3091a088c2d385a50b16578424e84310d02144c2928535070e554c3598a6f04920e0c944867b11862e8cac78617174d14d6af086810862127426689fd163228dc3a7920118a2010446085ad171605ac95185dd05ba2e9c25d84b90d661db41c787df08f914960e285138b4a088c07195e10d02123424e859b0b16144caa9837d0312480416e95248a272ebc16189390dd512362cd822308ab2dfc61342dd8736580c2df85dd036e08fc711422381c6166c2d2843705ba11541114437aaa6580c1cd82b50322) (q (ReplayFast.packedGroup 6 0x3ee4074814f0b16052c6e58f1701fa07a473e81c122921ed43db87bb238e1e8c5128799103e4ec49e9800709960c0438582bf24321f04408889510760f74762805107fa14fc277841308964f5c6e184ad0cf256ba1eed4691c1a50940498441089e36b405941e99e2e03f47dc80e9029e162c6e583e720b2173482e83dd29ca56c43da942f121a4fbc8a491c70a0e142c82982bf083a1f0441d84ef1b92087c19a904302ce3b040f443dd87ba053a1f3cfb9029e0a541eec1871f090a5629f8f1701fa03a4a17914909f2141436f8e1083d33a94762414fa0b63ee40f483e70ba20a5482c904f0b7e49141ee90531e2e14140a743e7897a177a14ac03d03d23ee40a5804b20b6174482c84e7082a0a5476280db283e0704523919b1e2e1edc3dc8505043e0f9c42990531cfa33fc02b841b01ea05fc89d8f8520860cec9f7429583d2174482c8fb9025e373c0d380f11f0a096c7198e7d09f2141404e93bf20a606c4a5b86a9052a3aac1468538852b062ca7641e99f72052c025905b20ba17642ed82950ada3b1407881e9209e00f42ca8f1702ca05fc0c08aad1cfa087c07089db08a2466c3db840d144a414c94b8c5f142516560a59617024507a637681e90b0f070c4448f1683d315b4762814b20b605940bf8aad1cfa03844ed858720a614240f48f428b0f453c30e93a08adb052c82d80db26561ed43db91c7144a143473e809328d25094a07843f091214be827943b20a514360a5932b0f6a1e8c06d817f1e2e507c44c8f390a12527482944bd9f72052c82d90570bb638043da87b70f4628943cc84bd1f0a069c762946b1cfa05fc0c28f17208e03f444c93d509f2510482144bd9f72052c82d90570bb616b4074816b0d9a4fbc25e8e7d0ada14bc074942f27de1c2c0a58e010f6a471c29f8dcb2802143442382c31b1514be76285db025e03b40d8904b222e0c345149018897b3ee40a5905b052a415c70087b710ca1ed43d78f8501d24fbc18086cd1cfa1eec2ed804b120e0004762805101da13748cc821f147e4b442dd85c1087e2dfc2ca42959f0a04147dc905b0ba241742b582951cfa276c04a8ef6852b17440978dcf097a0a3e0db81b5277e0a3c14a8404897b3ee47c2905b0ba2417425e80f50296030c016809128461ec482944bd89f231ec7a043dd8842416c1ee8e7d08ce05fc7c2924520a610442828e330cce164c2c692552a7258242c3923118a90f760ac80b101c2096c0e08f850f6e069c0c08a251d8a024ca3480b3087e4b4c509425ba0b6056407081c10f6e0f9c82787990f6a1e8c01b92c5012a1e0c78b843f04b63d64082942f27f63ed212dcdcf1b8e042c0ae825b097a149c29783dc897b042c0ac81c10f6a471c0d7904b035a0164762919b28064064787904325a62d1a1f3c41509ce50621eec59f0259075e82d905903ae05fc78b83e71d8a036c1ee43e7834e067c82e8f590a06053a1eed05920b6075c0bf8f1709d20614a0f8f59046f06841db41d7a0b641640ac8e7d01c207043da87b7238e289411b81d720ba17641ee8ec501265094a34940f091210fc82784bd20a60f9c30b914e83af06a40eb46f789f2141436fd24520a512861778a1287bb1ee4429819f1eb2245428190531e8610fc4674237a0b2056482d80e103821edc51290570bbe105ca3580b91d8a069c0cf8e7883af416482d8e7d01c20edc0c08f1709d2507c7ac81a30bb205b2063c167084e031c06b80e101b61b7c5168e7d1d8a08dc80c817f030a067c0d28ff11e2e411c7ac904b05b60f72063c42702e6373c37b8f590342068c0cf904b20ba3b140e187b5238e075c80c940304ee024c0668e7d091203d4829804505fe087c18080c683af3c3c18e932303ae128237bc16702e604b4378c14b1e2e1bac82e941f03823ce43da87a314661bb627c850912b2414a375c4270ba21b9e92086e59cb21ed236fc0e901b6415c5568ec48daf061c73e41f3806607ca2fdc43f08964b4c82744fb9e2e05fc73e44dd882e103c209905920a6413c28d924487db036c188c1ad1d89096e20a8411209e414c1e192e883d310fc11e81e9209e11449688e7c83d310fc046825b03d217cc1f6425b847a08fc82182391fe202240428077011a162c3e387c90f3a0fb4397825b06223c5c16c93f9000e3e140cf8f58862308f411f8089264a00c48fb812c84b708f411f904302ae08e47f8803b04664064026821f010a416418885fb20ae105c074877683d308f411f904304723fc411990190396087c044808503d207ac16982d925a23c5c12d8e7c8513062c1dd425b8512096c1e48425016201447de960114263ee480c90430302055c7c29153025a3d6401880fb06160f94990843f0f022362144c3c901623ea47f480e109ba284c7f88181031e350480982891d720144b008ff90baa454c7a9428989ba3fc41e48fe904e625ec14491c7089a1ed48078dd11ff22e4c48c44dd847a2e4c8cf449f8b9a0ff223dc6c30bbd10ee2c9874e8553200442e883f26da0b6c65d429b8b7e0a6c318861f0aa2177445c8bda853715442df829a82f312cc443865f242e12cc30f86310c5e11ec36b82dd0fde156c29f86250d161694060957302f2504c24f9593004e137423885ad087610b415e926714a21b7c15489651356269427d89a285530aa434f86e513d2273450e89f911de) (ReplayFast.packedGroup 6 0x3c5c2b389a109f201fc0a792b68467002c00080c70a422682005c06f087e1104199821f20b2056c1198f591f72097473e800b20b6096c3db8799258a0a2478b425d8f063ee2005c43f08d211b40c69057209e384478b80e90952002a12dcfb904c624a2119cfb918f611040828a01061608cc80c420588d211b482b8f83209d01be0008441010a02340638fb902ae097473e820520ba01bc46790570f06112c12d406f9f7202540638ec5003a01ba102c20504ba39f47dc8001043e031c46781ad20ae3d6426e9460840b3ee412e8e7d01c200dc2208157043e01648cd8ec51f72021404680c7228627843db8a25097e081446c425d88823ee40ab8001043e0234063939520ae03a470087bb25a20164a32825ba876413a102c49520ad00067dc9053009e110410f8157000239f401b80e1040a319c82b4205811a01dc0428089043e11048298205000239f402780c7098e1cbc12d8411081a4164ad1904e84b7038401b92fc80df12fc82b400180021104199806e800311040ab820520a600041b8825c800311040ab825b1f0a0814829804f043e02340638569272a415c20780e91c02466c3da87af00010dc610f8085011a48c4a618371051e413a12ed05b018e347a12dc4410666096c73e81850775096e1c49053040a113c7ac8fb902ee075c12d905b0112021404680c701c21144226904f20ae1bc4263825d03024dd468f4389889e414c0c38fb91cfa3d6406380e1097a41740d48389095912f60708f590a1212b40d28ec5091250943c887a71466060c78b44ad88823d6419991171fc512863fe82d30685113e22083332265081682984410666081422791331f09113e7dc844102ae10fc199821f04c63ee43c181c11cfa1ed43dd91c7103e0a3c82783dd20ae5004a088ec5035a4172147c04f007a10348cd42639f72036c1318ec4840b081421f90530882373c7ac814d1f72096c7c2844f20ba1e0c4868e7d01d20a3c82b444f88820ccc21f8fb904b63e142278ec503620ee2227cf5901b650bc7ac80c7071313e428289a120b1096e7dc8f5908820ccc10f8089011a031c0eb825b20ba069c0d48ec5222e036c75d8fe30e4213e42b2425b9f72075c220814d0a12096c76281a5209631ec475425b8112023406380db26561b947a184fa840b3ee41028e7d006e10fc829804f0882087c0ab80e104b6415c231904f081a24047c281831e963c5a12dc0e1006e414c027840f12023e14a9b905316de11fc12d4205887e11a42369057209e3ee410282391fe10816829803d0826013c220821f01120214046815701d21da43e583a72032072c1c48b6f277e09bc1024389809e104c01e821f2a6d0816220821f071208147ac83070356412a220c23f20850fb60bf8f8487bb031c540431b920a414a188c5031f0a096e0d3905c840f1c4439d90e3113d053e16b9046818f031c0a7905902b23ee20a7c0c7029e3d646e78fb902ae05448218f170216081c0638fb902ae410c0a78f5902a23c5c0858147028a22ac9109152840f148c0f4c51905e1031e0f4814f1eb2373c12d905902c23ee41038f85034641742ed819f1d8a036c99587b50f6e471c3cc81a120960c44747831b0912414c7d194230e3a0f2c2cf80c707710c6e0669425019209dc73e800d203205fc0c2831d1e2e411c9ea90428623053c7ac82071f0a06847dc825b20b2068c82e819f1d8a4cac3da91c719de414c244942521ce39f2103cfb9040e27841888ec4840f081c188c14f1eb2096c82c8311035603c40b0805312320ee2103c1e920b6096c82c83110ba241742b5816b1f72053c7ac8ec50372026c99584890f6a414c3d787cb0a423e8c17f81710c0e0c04190831b002640644b38206862307a47dc825b20b2053c7ac90570bb603a4700851d0f6a471c18881af035a412c7628b6f27c2508c137827700663d3480c431183d23ee482b8e010f6a471c07485db029e3d64963831084b73ee40f4814f1eb214fc2ec83dd1e2e177c0ae81a3035e06b47c2904b1d8a096ca658e7d04ee03d480c8429074d0f7629f81e920b6053c7ac84e91f7217641f6914901fe3eb21eac7b9067e15320f4c1e91f710dc607080db1cfa4b4476241e98b4a053c7ac8dcf03d2067c0d58f8520960f7478b803902a203fc220837d032239f407080951bb21e0cad891490d0a0b4c1b882c107720ccc0af91e303c2077c1ea804f009a414c80c943b26460c7470885510e621cdc2ab43d583821edc8cd876708160f541de83e5209d11060a78f5903d20f9e0d583b687bb053c7ac81e9035608de0c783b683d3053c7ac80531d8a036c0f48f85046e05748a982d307ba415c2e785d30372038c1fe8bdb06020c6c10f934f20850f760c68e7d029e3d648a9818f01360f742e6905d003a12140ab80d90942410a1eece7d20b20564af987830bf6284a11bcec503d23e1406d85a51e2e2f5c0a881c10f6a471c963823720ae12145b7905d287617347084237829e3d6402985cf0ba641741fe8e110912050c36f41e9829e3d640c4823681f3054407c414f829e07a482b85d320b2173c82e85031f72161c0c1818d0bf107a60f4814f031a39f40f48fb901d2052c0a781c10f6a1edc3d18a2507ce50d405a904f087e50ec829844120ba24341ee4441829e060c2e68f851ca241621f3c14f012a0f760c18f8483d3)))) (q (q (ReplayFast.packedGroup 6 0x52c06380c91cfa4e643c184f9089623c482740c980de3d640248ec51f7200040768ec1181e108c829904f0a1250744108f4080df0124762800100de3c5c0ae80c901d603e62158ec081d70124762819f1f0a06ac0378f1701923ee40ae8001155a415c11b905b1cfa113482488d88193012476281ad20ba067c7c28fb9018e41640ac80c901d6415c20b80f91cfa1e0c05c843f089613fc29740f9a0b203ac82b84170192012476281ad1f7201bc78b8051018e063405c84f921ee062c01f40eb8192012476281ad20ba3ee40378f1702ba014400080c701e2023c205841b20a6036627f80b8819301247628fb900de3c5c0ae80510002031c06b80e901c2023c82b8e7d08420634827905b09ce05b2037cfb903863ee40a8811d00923b140d6905d033e3e1406387b70f721e6442980a300de416470892c50412416c13f9053287610fc2368d3480df0124762819f1f0a3ee43cc80a3144a047400080c702c22ab482b82090d4a01bc03f855f08463abc062c1911e7101be02483e71d89012603780491f0a3ee406d80c7018a06840d48f5920ba03240c48181030a3c5c73e941f1d2a3ce48b3848900fe1b7a064cfb900923e1406281a11eb2052c0d4905d00de036c06380c90306061c78b8e7d01fa024c00e9057084e03640b386e681b3411c7dc80db1cd6410a064d0471f7201247c280c503423d640a581a920ba01bc06d80c726561ed43db87a30f320324286817f20ae3c5c3c9894b1466414c82184f9083a39fa064cfb900923e1406281a920ba06847ac814b20b64cac3db8a250f6a471c03780db1cfa06740498c1b284a503c05a80c920ae1224827843f084e414c28f912a818b01247c280c503020eda062c0491f0a03147ac81a320ba01bc7dc8f17022e1edc51283b701b606240c2905b1cfa024ca078e95209e122418d40c5818a04bc0dd8fb9029601bc0248f8501b606fc3db8a2507720edc0c081670312061478b86eb20b639f4a3590568193031c0c1817f11e2416c73e904f0126503a037c0491f0a3ee406d905903ae0564037905d03463d6406484f90306022478b40c980923e147dc81d7030e39f4049806f20ba06a482581a31eb215f482c815901b6031c0c181891e2e411c07e859d2bb64e4c80c826f05b6172c7f88885045901be7dc905902b201247c281d726561ed48e3806f1f4e1b5a037cfb920b2056499587b910a61edc51287b5238e01247c281d70b16036c0638dcb20ae061c73e8093016a02cc46894250d0a090c34f848902fa414c20a841b041e13e428184071eb205dc2a989c880933ee40248f59029605ac06281b500de036c06380c9073e06fc2e587b50ad21ebc48340c980923d647dc814b01b613e4777404980de01247dc8dcf021603240ac815720b2410c19181e91155032603781af20ba01240858dcf22a604fc064818f031a39f4075931905ca22ac509840922620362075c0490192063473e818f22a60b4c03781af20ba042c0ae838f1f72373c6e5904329c6278434a87b709120c045129053028a4f2c294853105d6284a064c04922a6026c7dc806f035e417400e905702ba014c0b58001018e416c19e932b0f6e2784512848920a6106c047869d01ea347c7388e7c80df0124037816b018a373c82581b9036609dc80c83b9064a042c12e40499f72036c78b8f291e2e3ee40a889e11f723c5c06d924100de1a7c78b8fb9014605440b595b300923d6407f809b018a372c3da87b70f5e28940b88569099a03241c781b90b5a03ac5b790572812416470892c507ba460473e885f11b2462c9e540eb818e14b42e592450aa63e8c70840c981363c5c07f87b50f5e05c4219806f04921edc512869f00923d647dc80c71b96412c0d7905d01f212242b5905720a6416c7d58e7d11b24f2c342915f2685012678b80ff1f72054401c816b00de026c06d8049018a372c09781b3071e053c3da87b70f76471c3d1879901923d04005869f0e1615dc16180eb0492260c3ee414f9e2e045e7dc80db248103ae27c81fd0402466400b840b07e60ef4200905280df3ee44bd806f1eb2052c8e387b5265501be0a78fb912f6471c3da8dcf04b601bc131904301d6045c82c81592655045e085896b022e0c8c1944263a38e1ed4a718fb880df096c0a78fb912f6471c3da816b01b603140dc806f064a042c6e7825d81d63c3c29389230651096e7dc897b238e1ed406d825a829f0314a55814e8467104405c415b8616002a0a7cfb912f6471c3da815b1f72036c4bd901904663fc43c8825d238e1ed43e280c704c6053c169813f257a284c0c6905b0eaa24a41749059228e5102131c16b018a0bb41d48e4c84bb471c3da825b1f7108ce7dc897b238e1ed406d823304b7490478b42339f7225ec8e387b501b6053c177815ba9c6410a0a7cfb922a60236a728f5880df410c0ab81be8017052c9654001800243ec220400180de3c5c220800120b2056c0058f85034206a40d28fb91eb24174762850301b6022669f8a3280df00040058f851f72060c0eb400180163e1422080011cfa0614acf40018002110403785211eb20534000806f0a3641742908f5909f2002c7c280c71f72038425681a51d8a024c00e905701c202140469143294a3d0a037c0c71341002e7dc806f087e11040ab8d350016110419982331eb20a24044808d018e) (ReplayFast.packedGroup 6 0x43a42e08c3b0d4611643b1830e817f2dac05f93ad158102fe5b580bf11a62cb45a040bf96d61a9461d85c1073e2c541c890b08177115c28840a781c6175a051c5810e8d023605f824e81131a0487940218c020f1c175401982160514a5e81e8802b00540108ed0802b3acc0128077002a031c00a80531d46052c02b8edb00aa3afc03a80770076088400c8ed7011a2e4c74f80890f3a0f3c4a98ede811b015475f801500a63a8c727825f1d86031200cc0551d7e088401d80531d46052c02b8edb00b2103400c8e4f2152097c45f87751d8611445128e9f1dc64f2c0c18ea68033006474f80151725006602a8ebf044200ec0298ea30296015c76d807500e601dc03c80890f3a00644a9843f011a3b7a00ac0571db6014c751807500e601dc03c80a31d3e00548548e91079e029c00c408d88d20232053c43f08d23b5c046c9431dc5005616980531d46028c74f80070f3a205c00a8ecd00ae3b6c03a8073004e01dc03c80a71d7202ec9798ed7077e03242f983e107be023421f8edf0032112c72740c9804a514205dc0571db6009c20680c8814f0b4c0298ea301463a7c003879d0f8e00e40a580571db6015475f807500ee016411081cb0f7a07ac4a991991c9e17cc76f840d29423b5a051c2d300a63a8c0a580151d9a015c76d80551d7e009c03c82ef1d72028c0538e4f04be1ef41ec87c5081a1e1476b94570175029e05180551d7e005476682ef1d72088401d80531d46052c02b8edb004e01646338edf124e26f476b40a3a152039c0bf8001002a3b341d6863e80433acc00a8ecd00aa3afc0298ea307520ebc76a81010001005602a80531d4615fc00a8021014e028c74f40a78042005402a80530afe3afc1128ea3029a029c0bf8eb31d4e4fcc7a04021804a01dc1698021018f07bc75c40a79d66005402a80530afe3a8c8548fe2804300540298ea305b20b5474f8ed10316060475990a9285e3a9a00ac0531d46015c76d807500f213e428285091dc23b948b4801500a63a8c02b8edb0a0a3b8427c80550afe3afc112814d00ea01e406387fb0ac61c841a4401580a63a8c02b8edb0a0a3b8427c8c81014e005416980270e421c4c5c98e9f05b2008475c80c9a5e63b5a00ac0a70192014c75180571db6141477084f900aa3afc05380c70ff600543908c80818f015c76d8edf00aa014c2bf88cd1d463afc112814d018d03260298ea300ae3b6c2828ee109f23b7c64080571db6014c02a83331d463afc112814d0e421c4c00a832d0ff60b1c46580c680433b7c02980551d46015c76d8ebf044a053401e8021002a1fec063c9531d650086029833300aa0cb41638021004e031c16a82cf1d71031e76880c705ce3ae2063c2d9018b2e4c74f40a780ae3b6c0298ea30a0a3b8403c807509f214248b48ee48147319409a408d89d613b47708ee302ce1ce42e994c481130b6c003406fa49601fc885406d8892370a024c7ad0f46215c3da86cb041d00060638fb900923b140378f59000241640368e7d01c2023482b80891f0a069c0eb905d0a06028c467846303ea413a051c00120b201bc7ac80491d8a02247c281a720ba140c7dc806d1cfa0384063823320a502260248ec5011a415c7dc806d1cfa03840448a25000241640378f590296031c08288d9087e233c8298d3f27f502360368089144a000482c806f1eb23ee4063808d1f0a3abc37b8910811b000482c84171f7201b473e80e100de3d640248ec5018e069c82e8503017101b6036808d20ad01b60248ec500da13e4000905900de3d642829053248a413c0448813018e233c2349443087e416c1de84e70e49023603680491d8a000482c806f1eb2140c82e81b12096069c7c28fb9052a062c1b5904680db3ee40378f59029602343d187b5018a0124762806d011a1eb442b800120b201bc7ac80c7119e2454829406d811a1eb442b800120b23ee40378f590296031c0368f851222415c1ee904f082a083a036c08d0f5a215c3d4800120b23ee40378f590296012c06381d7040a01b4107408d80de3d640518fb8811301bc7ac8fb90f4a022404680a391323d041f68f16811b1e94046904b00de3d64051830d203202243db800120b23ee40a580491d8a031c6e7850520a64efc1468293014e03167009056814f101446740a3800241647dc806f1eb2052c0248ec500160c4409b408d800241640378f5900923b147dc81a503623e1446f905c81133ee473e80e10f6e01bc046400180de3d640248ec50002031c6e7808920ae2ab40b281671e2e410c051804327a6412c18590190522029c44c81b120a6142482e40a781e2233c76e868b014d028e0378f591e2e03f48218fb90f4a1e8c3cc87b527aa411c06480e11cfa0f740c28f85018a028a064c06f1eb253947dc40899f7201bc7ac814b01d2032478b808900de3d640648f1701fa3ee407480491d8a045c0d2904b021e410c0b380eb20ba052c063850920a6070420e86e4822f03ac82e806f1eb23ee407480c71f0a4fbc486942f0602414c27c841d1cfe410c2ea852b203103ae0378f5901923c5c7dc80e900923b140d381b11f0a412cad88fff27de0b4c8218301289503267dc80e900de3d640a580491d8a031c064905d034e06c47c2904b020a043c82188e703821edc51290731d5d03260248ec501923e140c08544819305947dc806f1eb2)) (q (ReplayFast.packedGroup 6 0x78c50a801710aa083c0fbc50129ed078e1b58fc310ee210c4cb886f0b1a13340aa8869118224cc90584311a6e124c20b853f0b5a039401b867d0bc6078c0fb9275246a293c1228db483ef3f0c43b8843132e21bc8c28cb70b1a13340aa920b086234dc20b80e5006e4f243c288fb0ef1078e1ed836b03c6087c2f981f72696400a122c4310711005e0728037103e1e1c25580b3090611fc8bd83c1048a005a1b5c5e316522cec218858d0cfa13345ac836b0b5a265c7e1920b1a6e039443788770a7e105c2499185108632dc65d8155012a56cc3ce881f0f0e02cc1b884ab0713120c123917a86e31ab40534155899a16341ed8cbb02aa13ba1b5c933167501562c685d90bb614fc249805484bb1c4412e435d899617943838a0686ab1b4ca3a42938a220ec2113cbc1044e234c333422785262f0427c87630d5a05b461d822685272f045de8b0102d909760bb82e6810b1884350825d010a0a4a1a4c383048e0b7a19ec2590bb61764213804704410cb60b6832d184e2e7c5bd8a85184e0cf41a48c24865b309c19e832d18762dea19ec38b066305b46138331184a0cf45bd8a8506930e0c96088bb22122af44118ad6867b30ec6134331866217f4610833d16662a14169837f03ca2112198c16d184e0cc41a2c5b318761d8c14a432d984e2ccc612816d065a43ac54243319602308a196c391157a2b5a192c5bf072e050c46e85db01e2434a191c5bd24a50c6e0638f9a846f034411b4319857207a2188c16103e903161248124802b005406240a7802a029a186c015093d0c1600a845885db00541ff42e7802a19c2111c01504450b9600a865485b7005424642cf802a0c6214fc0150a69038e00a80e2852b00541fe4293802a194a12cc01504b10a4600a8304851b00542ae4263802a311212ec01508f9096e00a8b8c807f005401f424f802a12da11bc01506a9046e00a811a84670054a8c40ad802a02b205bc015016d088600a8a10840b005422d4201802a247a0fac015141107be00a891883d3005466241cb802a38e20bec0151c1d053e00a835c829b00546fb4137802a368209ac0151a21048600a8c388203005461440c7802a2f6a061c01516c9020600a8080811f00548cf407d802a135a03cc01515b501de00a8a3e80eb00544814073802a22da02bc0151475014e00a913a806b005401a4051802a023a023c0151239009e15f86aa8047030c0ca4015808e008c00a4025a04a0c2c83140238c7a2c04039807700462af415d402380f2009403984c10b82402c2d285d900ee4a947f68387073e0eda00ac0470046009402380150ba2173c52889df00a2267c2c985bf004e27ca028c025008e00542d684b3136e16ec0a7401594a2277c023805700a2014c00a8cb1036a280c0b5858f2a2a267c2d289b72192122486d40558cfa031a023c02500e601e450b84c5259e0ec2013c05700a6396a011c07500e6008c1c585a70f7e381c5024025804e07bc0a6802500a2005402b923d1d22052c0df87b5238e1e8c02381f5072e0e6c4c3830b03ae0eb40008273125d011e186829f2805009e4db8025804a011c4d34025804a009c02b8051002a0e7c0fa4047873e25e433281e8804f1a9c03b8079004e1c8431d4027808e0e3c01389250cca246a013c391071e5504013838f0cca1a9c02980771ede25ca023c38f0d4e01dc03c807d2951009e0f486a4804b04040128027136e38bc38c813712ca0e444844027820200940be8201230608140138e2f0e321b84371873f0d5a01d402b8055008e014402980151ece429481590a301be103c0e584a71e5e20d401c80fd02921e6c3bc8121044a0b4c09a9068840b16e44d34027a30616b4a4980271345080601289b68397037c25388311066471c51292c728d23e440bf8e8482fb009408089af0d124a8403a805500a601dc038838b231e1b4c36d833106d20ed2012c14d00a2005402b810103ea09dc0e5817d125601c401241ef80a2005402b805303dd072e08081ca83df4d747b641cb829a014400a805703ea09dc5a985ad03de05f448981cb122e18fc21984cf11ae05ac2bc876f118a22c20f7c14d00a2005402b81f504ee05f40f7891a83eb429424090a283df05f4039805321a507a603a80790b82158c2ee410182020e7c52889b7004a099c50b414d80a2005402b80552062120481a4101871e0e7c1cd83970201009e028805710b226945a985c113e9009634492a1004a1ffc03c802707d2008c03a812d00a2005402b8055008e014c0a680df09022d3c7b69031216a40240a480fd082608843bd84eb09da431498090c8829b05340f74025a542009401392310df216a4a8e414d80a2005403a805700ee01e40a686a1128e0da42b181d703d243320f7c07700f218e20f4c05700aa014c8618f71206a1414a8541d7a0ee120483841cb82ee18fa0bec05500a24382080c92f130e23f416186830201053e5208a5114062aac4ef414d80ae015435094c8826f592435186a700a201dc15a839d244504d61a290aa822f134c3a0871111ed043e0cc95cf0339030e07a80c282030e0c05140eb918e3cb2064c393223d02fe52c8383162d02ee35280bf01762da2063c4cd0862490a05fc0bf16921a942dd960b167a166cb0e8177164a136c2ec837d1672176c2c286810b2654cc21d8493085a065455188c2818b) (q (ReplayFast.packedGroup 6 0x426c0c1818714623c920f7c4f90a42082c84740ed9f9607bc7928151008a03b42ee8521211e424c27c820b881e020c7e58e011b861ed421f881b28ce50c484483bd264907be0769093008a1774290908f081e013c28c85231f9603a42ed8e0302160bc48a9818d0286418c1758e8300323ff401b953481db01140768143060903b67e582770ba6426c066c16109f2050c066801982c23f2c701815702a2418c00c8f24819b020c7e58045213a07043da91c710ce16c42b58f8f0342067c8418ed1019a09d404090468107011484e81ef0106082c076823b0a42174c84784891da2067c0cb423b9f9603b413b81ef041613e40418045212e0c142ec80e30e3e1fbc25c93572112588420a8a468417020c7e581ef1e4a0544022909d047606840cf90831da2036c24284892126423c922841b080e4cac84487b5238e0c7480685d32136529c006819d280603d4812820b17990c7618285d901c604ec31180c68477020c7e581ef1e4a011484e8f8f01fe03b413b9149032e174cb1081930b4a4914968908f09123b42076c083008a427484985dd08fe12148478ed100b60bfc0d592a6810707bc7928fcb008a427411d80831f1e064c0cb80ff063a424c074847f090a45248478ed1248a03b4b1089a117990c76792827715023e748a484272c41020e11d8045213a0684089819f02ee3b4450d8485254a460c8498083028908ee0a1813d03de011484e816d04121a9418e85210476423c768847f212603c40f490ce863b1c4479290972c4213a484d831d274218648a7431da13a423c299847f09aa4f8c84942779c06039c07080db208e3a0c76892d1277e117c235847884df03a413741ef82ba042c7e58045213a380c8a9813f04ee425c145901f060a0ec4388873b05e214a4847847f01b2424c06b81ee851701140a1929d076217742ec80e3097612e40638f0704721f3a13bd15302ba011484e8e0304ee423c23f848921263b440d58aad076a0d3c00c42778a42016ca1182ff07961782137c159082e24b211dc045213a122417f908e824f4914b10411d887e52b2022c11d1f9601148478127034606bc7c79083047606b4768826f02a23c9480f915306a6016a137d4cb04ee409418e82fe84773f2c08e812703463e3c0d790830516425c0ac81c10f6a471c0d68ed10136532c67d940304de411c812823b063a4da47874127835e0ed2022c04503463e3c0b0811d035e06b48418ed12882026c7e5906302ae2784aed8633090209dc823909306d64092022cfcb0516425c0ac804502ba06bc0d181ad21063e3c0e08ed10f6a532c8e382752802411c0409092808b425c2088fcb009e0a2c792812703463e3c07f81af229258847e5828b212e05640d18f8f03821ed48e39083035a3b44a008cfb2126011482341279e4a00e47e5909702b2049cb10919b078f418c11483c687ab1ab407141279f9600e40ac919b20c63f2c0ac81c907aa049a1e3c3e71ff904767e5811d0517036c0d68ed0823b147484b852d211e10447e584f90b7e02e206cc41101b1027e07185d8813b036c76892d101b63b4404e80e7208e03a484980d71c06117c23583c68087047483181571c060b4c8ef83e92106010c3d187b529ca450c06b80e901ce036c7419093208e3b4404f828b050214e21f4c26f02ae4e2c812830b044a1f343dc94e501b6069476843e7a0c6089451c902487c3491484743df8822105484783c321110f7621f92d287b30f64196859319190f662c6859118810f3e11c860129324bca1e3c47901a90f06387871b0ac50ea61808fe2873b328c2af40458476108407b8044872708f40474021884a1f3c01082390c021c4ca274389889620321b8c42725dd0dae11781f483c716cc3b181e284a71c0433b82532a5a561a00ac5b300290d1603a80e300ed078e2e083450bb1047e00b836b0b4a078c259868b023e17cc28892672b02177c31a85ad0a7e10ac1b8833d131e08fc23883bb07720f441be838f07122aec28b8a828713133433f959710ee210c277858f16da17d458543718b4a12cc2ef842b24ce4efc0bc805702c2594c0c289b886d7078c00b872b023e078c1b58cb3155227045ac436b8b16163c95c951719650cf60bc8f9906f5078e08f801703c62d9c7038a65048e19cc2f18bc916da163c3a688bb16620916219846483c7047c0f18ab5048a47f466741e3802e0dac90886730582047c5e4878b1576163c3a688bb230a44240f1816b06e22a5c2df83890eda295c1cd958903720cf453743898b7e0e3cac481b914de265419ec0d1038a0cf455c4371abd62a0a1b5c11f048a32cc8fe8aa8848b381c00b41e3ab0601020aac2c1070247aa00bc15506d6005c4378b2714f9005e0aa836b002e078c0fbc433176d078e5e084cd0ce61ab42f985e303c62f9c9a48b73058225a43e08acf0e021c0c5f18bcb0fe2084c44841e3978201c4122415586d6178c08f84cd0b1a24cc7e1920b10de07dc08f858d086234dc24980170d5a1334905853f126616b40aa80a70411055626689330b1a482c2188d37082e3f0c43b884302aa125c2a5884f10ce16d200bc017023f17cc1eb4017823e005c0f1836b048b2fa42c789c114f9078e6718be4823f2f7c00bc4cd06d6178c21883db0b1a19f44cb89331f86482c69b886f10ee105c8c28843196e32ec0aa8095023e) (ReplayFast.packedGroup 6 0x109c00980431f3a064a021c0130022065a009c04309f2004479280051ec63f2c971804500263a0c0c38467213613b48444045808613e40028f6300223c9407e814902661e8c3da8fcb084e4e549278e8280873f2c04e8427004b39fc83180051ec6004479280fd272653948ef80430f6a1e8c9e9830106164cfc8124013800a3d8c00891211e49004600880051ec63f2c0a5804b0026425c0128f8f008a0274a1793ef038213e428283010f6e1ee43dd908f061a289440988532136177c922841b211210542738fef12c64f9419d8e83043e418c07a8052808b3f2c00885ad002600947c7804921360634741809501c200dc02480051ec6041484b814b009605b43c194e127324fbc0e084fd0a8201143da919b21121ebc22283d302e21d942b88247058607ec0ee81cc809300147b19097029605b42739089008a01247a04045a12e00147b184f90a0a0f82012c0111f9600940c1909b02da459c0bf86f31d0603840028f63029607040bb81a70f6e347c08e8ed0804b060c7e5809d0026425c00880051ec6052c6ff909b0bbe069c76881c10f6a1edc40d91c70f4628940bf8e8328d23d440499425087e114422984470d3e02cc8448243084250ec1f2877d211e0ef41ef850527f63f8c1fd8109020e49ca009c0132112108c7e5809d02ca00147b1814b1c0600947c7942f038213e43dc85630ff21c8402294410e66418c1e384b105a60d2a022c09d000a3d8ca1784f91d19004e7e5809d000a3d8c00984f9285e3e3c012c17f0049004e00880130ba2424c2e6909b0892104c7e5809d02ca00147b1814b004a05fc7c793ef1b86372410f8019211e120407c8ed0804b004400985d12126173484d8fcb013a3a0c0cc80051ec6052c0e087b7144a51ac0d38ed0802705940028f631f96052c0098183031a3e3c74180e12732070427c87b711e20dc45129089129a424a009c16520663f2c009909301d2426c0028f6309f250bc7c7817f1d06113402d401382da459c1048165002200147b18fcb0296380c213855f073a13e428a801320c60094a99810d1f1e09dca17402582ca0b4c175808100022d1c073938e802711d417840119f964274009801102da0824352802521361bcc02284f9228e347c21f809d00b700147b1814b038250bc7a18f8f02fe3a0a022c025213605940028f630296157c478840b083a109c844908f212611fc0364025800a3d8c0c18f8f031a3a0c0709399121a4fbc27c802480273f2c04e80051ec642740a581c10f6a1edc3d18a25002613e4284908f008a4fbc0988f8f001a060c0bf909b0bb63a0ca07895921110116008801309f242740028f630a1200968478019860200147b194410a560092009c0051ec63f2c0a5809d03821ee43fc87b7144a1ed43d1801102ca50bc7f193b11f1e03ec0068013030605fc84d85db1d06503c2138f43211210fc992812d0872540416980192882158c83183c70e420d2a00cc43f2876568c88c85f3264a00cc3db87c3000a14f42a8871b07b200640f5944d1ff90066180821f03fe08648124011800a3d8c7e58c9d00220c1404e83a88023001464e90971f9600147b1814b04de0124849866b1e8200347c7818302fe426c74189db01c21edc7a180b9144a10fc22883df01664224a0383b3142500160088005203e057408580190516454a002c0311e4a3f2c00c909702b2001404180451da24cac3c69148808b3f2c0028f25006259140cf8f8e806302747e54019800a00447e58019203e4034792964d1f1d006600280ed02d900160088005212e05848198005212e058400880831f96006420e805b0e420bfc180944125c2011483190892126055c03284131b86411c22580ad1d0500667e5809d000a425c0b080110106423c02780cd2126103c076901f201a051400c8f251f1e00c46e1803913c210fc8cd8ed1264a087c844844b01f23a0a076c161002250fc1808fcb013a058400887210ab25104831815700ca070482387b51f7a02b48e381ef1d0503360029097008b058400894b90e423f2c7019441010204548318001028a0c0403240058022020c7e58045213a14fc0ac80cd0bba0c142ec80e304ee12ec25c831d0276070420380510f76423c10f841109fe0012066cfcb02b214fc0088083008a427410483b101863c94b1084e921364914847841109fe09fc42788551036207c1fc83bd27c6033484940c3a03e4a748a940119c0603b40618011211e14c429480f104160824b1091530d4a042c09f82f10e75082e076816c83df020ca128ed081e3004484785290a6201147e580c3212e03b427c80831c0603c421f81ef2126119c2318199033a044c0b6916705e2081a0f7c15901d215241048e8a81e30044a1d908e80233f2c061909702b203b427c80830822083c4278851103628944bf83f921120ef400880f1212610841f28fcb087e119c5388e8281e313e404180c3212e10447e5815901da083c427881b07f20ef44bf908910aa207c066c0e9094a10fcaab40c3819a030a04ec0e1013a3a0a066c1430031030e076816d04121a942aa80831f9607bc849820b1f1e278476880f103560334073904701860ed2066c1ef212605840418fcb041603b4290908f02da08247c789e11da22ab410f80f10d4a0334147909b2112118c0f48b0c841707bc84980831f96067c76880db019a))))) (q (q (q (ReplayFast.packedGroup 6 0x6360d3816f091e0f5c02a838b031a02fc0388a6512fa05c416085e32afe0ec443788a90b6e2a5c38192ba831b05bc0d380bf031a0e2c2478b67156a0dfc12382c1188e047465e8da90b424dec437887922121f643f6837904d6066c171418d80e21a241494061823e01845a6417192fa047c54e416f8f7e05ba05fc0bf031a381c0e6838b223205c459041cd80aa38eca48897716e20714113418d9c0e2f7c70380bf0efe2f8205fc5f300aa069c0c680bf292208241eb40bf954a069c5e9818d00e257841c58071002e1bec05f828c831b06340d3ca0d02dd063690887bf14fa1e2c594405580e21a941c580710b4e069c02a818d1511069e1c585a700e2069a02ac38b0b4e51fc16080710eae0c3c55291191c0e01544be8c87048e2bdc218858d2ae237fc7e3816b038606643da80b125a2471c3e9897b1d9d01561c585a728fe1d5c55291191c0e01c41ed81cd1536163402a85ad22ca0aa429f90852c1203e20e6c3db0716169ca3f82c1048e2bdc50f953d10e9069e7038a79031b2bdc002417180c225f20aacecb1d3a0b6475b4149887a162204cc099049504c6123897c824f1544182406186fe001202fc55100a5017614a85de807b00e401e8f8d00760f3c786403d806e017c01e82d302623a041d2805d1cdd00f601d803700be39cc01e89d51d11017e0a482d30262049c079803d02560ec4390839320d63f4c02ec05d00be01849c74131826205b410483630d4904c6098814983160ec4002818d0de613dc5054131806e00ec01e8e891ce633b447382ef11ea4c641d881310c060d1c38889e4826313e48a992450719049e093894107760ee41c5838f11ca43ac5054127851200dc01d8e7305e60eea091c1f3280d0476648811f197904562c98591065900fe0c1803e821f058cab0410d82ca10ac02b410b96fe0cc2084c02d0761041e01683b881f3038c2ef40f1802e2f82076c0f10b16545c07692cf189503b607c804501e205e41138591065a16ec076830481f303c40bc82270b220cb42c5962881e3162c07885d90bb603b625d80ec81eb0a6c1b38365018e510406640f18b16545c0bc85bb05ba03c4afb8be881e316342c98c9481db156c0f440e784ce09642e694d30b1614fc0bc829b01ce166c64a8c4b17d231e426691f522ca217466188490c2e30547348cca81cf09642e694d3053631e42cd8b5d192903362ef80c3808a0a5202dc6830249014e2df809e809f4a743128030808f178c16084cb0f820552022cde3005b4b3c0164043809e0134818402d808a0ae402182b7008e01c4016858b056a273c0294045870e0adc022805a8043008413e40bf8b5219ba00ac63d002902860a48122813b192c18940998dd217b2041c6251f6d01b61318f7e80cb05e4b29405b80da04ac18c405399662aa44fe817a809315fc766402d85720adc0218045008e00b415a80710092016c1da8083021e019430f8053149a065c345831909e206840a38ea124b606a445389c90132119c0b68a5f13a23c8c27690868133297c4e490911e463f248309023211a03a401c822518cd020e022805b056e0124029806d8c4a07c202dc04900b6058418c405b856a016c02283ab0fae264a032c61f2249016e024802d0086016c0ca900d07560ae415b8047056a39ec58d405b8092014e0b2831880930ae415b8043008a011c15a89cf0d7e07a435c802d007e0eaca45865f009205a40b68053032a028487e93bf0b9606e2029c1a302ee272445e40498756197c15a815d0302121c0d9404780ea088c23d404580860adc15c8045008e01d414a8076808f0d8c1d7807114be0012022c367075a0ebc01680430cbe0adc15a8071018e07d436086bb049e121c2d18047008a1b1a023c03f0306030c0d9402d857200b43178046808b064c820819c805b0adc15c826303d200b41da804503022cba022c02d05720ad435f81e90d72197c2438f92805b0ae415b826303d200b409e9000805b0ae415b826303d2522c01681af111900b632f82b50c3e18bc2019127005a00cc12885ee80870e5c1ac82b7056a0ae40f4861f02760262018ccc3023e3252012c0250e860e0405f402594da0dfc58b4019a0fe0c1c81e401386123e92008c16529b9001e388807f0e7500160188007212e00147b180111e4a03f40a48dff002600642718025211e1044021879b0f4e214c12692f7115a152a021c0111e4a00147b181490f7207047e540258026004400380192c42425c79284e9213650ec23190931f9616941374019800a3d8c00892e31e49004e7e58013000a3d8c008941f1e49004e0039097000a3d8c282908f09f200440934007800a3d8c0088f2502923f2c04e801303821ed43db87a30f3222649e9800709f20cd4a2090628027004c7e5809d000a3d8c0088f2501fa05240128019212617442e9909d21360704a5387b521121e8c44c84f90a12256484740199f9602740028f6300223c940a4840f211e07043da87a311324f4c27c8018804b3f2c04e80051ec60044792814900725032009c42b0026424c0028f6300223c940a48fcb01d2010c7c78e010f6a1e8c44c84f90049010e7e580111e4a004c84980e9000a3d8c07e8149008613e485b813280873f2c009909301d200147b18e7f27de00147b18fcb00223c9484980e920c60c2c81295b105a64e2c8ef40138022) (ReplayFast.packedGroup 6 0x28c01f816880db0eac03f806d01bb04f40db406d875601fc0dc80ef075e0ec411e806c80ff01fc051c19f008501fe1d781410761010e1d581b9030a044c0aa83af070e06240bb818100fe010c4e483a5073a0372021c387075606e40c0811302ee06140c4807f02aa0ebc15a82b100860acc051938b03a20a844e4849b024627fc5ef42b38d8e022c2ff40a396b227244b880a280870acc15a818503120ebc09d82db076202e404089350856498402183c908e50e960848b59014610fc66f897082ab0eac90683948033006458840a382aa21b4780904928d101fe0cf81a3027a23741d883af075601fc051439da2220ec21cac8d30a8e4a9451786c6871b37fc561436b9342086a0e0c15903821e843dd42918c2e33220e5cc49051a2ae4341824707064b0445d910906d602ec9a18125071e05ac6098291037206dc8a981ca85230a342d685bb1742324a0e5cc1311764614461828d15721a0c1c58c930b1e133408f91812bf63304a928cc903960c3c0c686a9035a050c09e83050a9e0a7c148438b8b3655ccab6436b851a2ae41c1836a86ff132cb2143758b3606f42dd80e686270e0c39e42918c2e18a418d42858fde0a5468b418d8b7e06da05cc42b038d010e36c809f0172092ca78865903121b54330818d031e064437a83c51cae05b43368291054604fc36d83ab075e06e49a688f9090e0a140ec843d28f604e4a1e80790816066c705804301d21854b1d834f233607841a440b9813e1b64984831302da04fc7ef90d121b6435c07480d9082e02e486484f90a0649147ba91532c550dc62898352866b08949a7420586fe0cd20f9c5e303e5078e2dd80450242176caf6802b28da130a093c551040a049a014c0290d4a078c55c43238d5a3f147668e8103864194854809304be1edc69d8ff9144a08d405a82bb092e03dc83b4029864600a4146838322c6230c43984de86472c24014c39f00521a920e5c1cb0d2e359460941cb8d4a0c8c45d887318260c8c1b881cb0d6a2f9a1b8d1091612208c5d781cd0df602ea0e5c247245616fc19191090cf20bb45d78c9322ba21841c78cc1171251eca3e81ca843b087463b436b870e001210ec6a503d70e7c05240d387061aaa052cabd005325e42e0875f230630ec332888506d60c3c04f80290a7e174c7d184e103d602940698b76814b07ac10180a5038a2fba052cb53043a02920f5cba5038a30fa069c58b0dc230ec5c3801b167a07aa052d03d206211fc81a4029813e176c01480d30d8d00a6052946d036e00a4a5e436b92f21d8c2e0809e86cf4cd45c882c326a6093a12dcbbf179e164c196420784b62932096c42b02ce0142051c8d30e2249e41dc889f040e1f5c0968081047a288c4cd816d139e028a090c5bb0241015602a8a60809f0154027436580aa4ce2018c0550061009602a802485fb015417e41e780aa079a1b1c05512b90d4e02a8b0e869f0154b23434780aa297a174c05505d10cd602a8ab68663015452d431d80aa2f2218cc055146d0c4e02a8d1e8613015452742f380aa330a178c05514950bbe02a8ae885c7015465542dd80aa312a166c05517350b2e02a8ca485530154659429380aa2ec2147c05518c10a3602a8cd0851701545ee428980aa300a13fc05515f109f602a8b0a84f7015463c427780aa332a13ac05518e509be02a8baa84d7015460a426780aa2fa2131c055199d094602a8aba849f015464a424d80aa2db2125c0550b5508ee02a8bd083eb015455340a3814607d485084e91e4d07d627584e71e55028e23790a6802b032416083810996005438181c503ea028c11d877306e907d6322864d0ac1028e1c780a3076213e40fa40a38146005438180c905820e04265824b0c82228c46087490b1e2dfa125c015019248b499940a3802a07142a187030762032426584f904961704051424b802a071411dc6830431028e92982c107024ccc2b088bb0c9a179471a910906ea1d8c1c79183174900561d8801501920b041c084f901462ebc3858b7f2a4a190a051cbaf076203241608381099613e438581f5071e0e6c88780a3161107d63a085bb026e166c59e957302ee00bc07386d90dc206dc0dc81fb028a17ac06885dd0116580c26040c981760e9405d81f5160208ec05d824b038a07d4589876301922c42125c0bb03ea1c5c13d95f4847702ec0fa839f0762078c2e09183166d07d658c81c5167506762ec81f50bb5043e087819c844710cc93a88c311762f0c60b421f86b249841ca8354843329bc5348219160229aa10cc1e314d1034e0b081ba80fb0e8429d820d00fa05d40699106841f047c5af420b8c0a189ca9c41ff899605b20fdc1610aad07ce2658afa83e3348c45d41efa0fa41dc2268e8083d71c3438c82ca83d317943808436811b05d4069808c83bb0bb44d941cd848e0b049a18379071e571a073c1b70372454c42640c381ce030a00dc7070035038e2e680e2829b0d34163871d072a55ea08cc6ef059a04640a641a78d02514c3a6419b9e7a42e427590cc831b06d4881848680b7091c02d401f803e2e82053c42b0852029a0b7c417296501d603a85d8817f0544856403f830200fa038c5e304861df4030c869164d01560c681a702de123c1eb838b017e10fc02a8071048e2a941d885a700c232249fb8b5f05820dfcab8816b0332065c96891531e89)) (q (ReplayFast.packedGroup 6 0xec0ab83ab075a0bd48cd840b025601e2048c0a1050e069406b8397035606c40488215005626b2048c0a103560a1c0d280e90012003411483ab000a0b54a4f81571ee23e5404890348143038c74840538f1208bc8e8844305c100763e18a2505aa097c89780b2801b0e5c1cd80d91fd200247858157075600141d6800d1ea60c2c01282d305ea02841a1817f034a1fe48548cf4801b00344c8800902ae0eac00281a1035606bc7be80531d72074c80a809b13c20074244900f0bfe40242908304801b00241d5800505720adc00681a1035606bc05c400d81b23fa400483ab000a0e7c7a9830b004a0b4c05081a50352003206cc3ab05060eb41fa8005073e0c7205cc1571d723df40299015013627840ae801d09120144807841b201100360ab80051ea63ae480a80db001a539480487b90ff202e47858fe906160d0c16983188173184410d40a182ae3c2c7a98f7d1fd2024618593f302b5014e7be8eb91cba3c32008c721019100261d68fc500123a0400881a503520684766907f20ca3d7c06d81bf0f6a1edc3d18799001a41c40298a3302fe3c82029c4f902fe061c790907d01420242006c0db037e1ed43d184890a1234ec00693b080230e5c1d68fc51f1600447af81ab035e3b3483f80db00a602e45f692c68173122417f907080a70eb47c580111ebe06ac766809b1f8a036c0d7907f01720e5c0048e8120f20c140ac916701b20074b22907120ee3c8412a841b02ba015a008c3ad1f1602e41cb8fc5075600141cf838f054604bc025814b00a606c476680db299627840df93ef0d3e1ed43dd87a30f5e3d0448384f90e1615a4161836f0b961f7418681fd032e004483c924d27ca0246922906a8023174400890771fa241aa029c3ad025e0024a688e8080130eb47e280e101620eac002839b01c6070c83b87b50f6e471c51280fb04be3fe411a809100120eac00283ad0d5a10641914009875a3f14071907703861ed48e380910f6e28943d1839b073e002407782b91d9a3e9ca128103195a41fc0eb851b00a502460d581af1d9a3e9c83f40099f8a03840588f5f0012003408280fd016a3e2c790818303dd00267af8fc520ca41dc07080b1026613e40818ecd034a06c406a8f8b20fe02443c1890d001210fca1d9070820741dc0588093284a002492281d681c70e6ca4f40b9875a3f141cd83ab000a0e7c01680b903863f1474080e10f6a1edc8e38a2501f6097c51789911ff208d404089eb20ee3b34a348fa7087e07bc83f80e313ed03ee9e480b31f16024c0d28ecc817308f41cd802d05c1028e11a82e08117198c32d8467025100fe22e913c804f029444291db0e1a52a40458095004e1d8c5738c6b012e0d645c3836b04060e448154027a3b6022c04a8027014a3172013c70d24f2025404594a9110a02940518001007e51c404b83b706660df401382a514ce262c549402785de2b945688ae1157e2b1c5298709004d028e05280130e1a52a49539279012a022c1478ae3167e184c5c24097876a004c1dc4095814a221404a91db0e1a4a342d694710596328433a8bfd18fa2e840b64095812a476c052809705c60a249bb887f112e137c0fa40978116221498380a5110a476c94685ad0e1a1d743498097014602e439f816d0996163c07d83f7163e192427482bd0e6a3cdc088832881f74a3405285c717ed02e638385e50e1a1cfc0e384f3291623dc0b6813f2976454426580b907ee2ffc59586750ac102e6265884b09ce13a485a8f3712ea023a051c08b251a16b48ed80a50a7e1d8c5ff81ff163d025e04a808b0e1a1d7434991db110a029404b90af0e0e4c1c86483f717fe028c305827122d5025e052809702d9028e72a887c812f0254386928d23b6029439f809717fe2e5c461888111da00fc5ba4097a6ee0bec43e876b24b219245cb82bd18fe32642bd88f6812b1c34a548885014a025413f8af315a619d49bb887d0ed61d1438680a529524a342e382e8812b1c34a5491db014a2bd201fc0a5254e00fc6f1408b8b924a3203ec2c70206050c38f853b00fa08c41a881bb0a7a14dc0688c0e80133a04004906a80ff0bcc12881e5049901be04b80b48027042400983b080db178c88287d90da1004e01f801306fa32b42e28c6315520e1c5ac82c105520a8c0219163193e230430c8ca700b757c40b6404383ca0d2201fc109075622141d783b12246264411e863705761bd403784f280331184aa740138756004c3a58547241a4a9458d8395145e03bc53f40138212006403683af07560df41c380130146010c1e6803f076224d405c8fbc807f0f341518145203e00bc07d94c1007e2e745ac803d05823a1c55482a9048e1a0c87a82df1186230450a8c6303be4784385826909a235ec04a87b2807f3e047c58ef11f223df411283072a8d004e1c383af075606ec0db83cd02d60c9c00982cd1622016c53440198032058403683ab06fa06dc0b5817713920aa40b68aa90ae6321200cc3b101160ebc1d58107038e0904517803f036e057409c83ab03720a0403683af020e0f340e3948b05460df400c90b11392160c0a4858b03b2076c1548aa90d06486c46191e1048e099200cc3ab037217fc140806d079a0a8c554807f075606e41e683af070e00640b690c1079e3a1a03fc9c924ba16240a4953902da07640ed819b06920d3a01fc06d075e) (q (ReplayFast.packedGroup 6 0xcdc001842d2036082c31c860f06560af400e8b99044e199c2658703197208ec1898a728043004c0c486c30bb616b41c38181002e0a7c0b58009014a0df415a802d06c605dc00a857508a900765cc8be6802b089c333801504cd00660b081a30339005e00983af056e17642ef80c7034605a2008c2b70572002409683b4801b0ad40048b1a8017315c00b8c6880130e5c005800d07560eb400e816100120264008814480130084005800d046a007418881af035600241d580050a422d4c012801906620ce410240258012002c0d081ab035e003411a801d062214845a980370a32148c1d5839b05d6064c051817d004900de6818d810922356a012c3b100430eac00581a1035e00740068235073600b417082bb0326066480f85230a32049c8a982e705d6092c1e786570cd24e1200ec00b035e0c141d58005003a0d1c00581af060a0eac1d682f9203e4a0c1d8401d801606bc18283ad038e0ec2008c02f2981002e004800b00223d5c112804d1e9e007472f80e1006e0e6c7d9800d046a0eac00281bf2cb21edc2058a250f320e5c0108ea3012634eca348495293e3dc2010c1a513d606c47a489831dd60594182812b068d00461cd80110019002e1cd800d001600461cb933e80170024005822500ce00441cd801d001a39dca4f903500423afca7280930f6e2894a1a80b507ba40b2010c009001608941cd8dbb001a08d407782bb29621ae4243400b802200740048fb3001a0eac1d680212396446c880800b061639dc07080371b6e012c0068235075600141d694e52cb21ed43db840b238e28940128ebf01263834a1294690166098434f842f04ae19443b882c4804b04ac4f5402180220e6c0048fb3001a08d41d5800500420aec06b80f7007a53943dc87f9004900f60258fb306020c2c99f90351fa2180481640218022012c1cd801d00123ecc00682350756001415c800b06020c2c99f8e77006e0384a7296590f6e102c3cc805112963c4c0b29037082e527c81a400b802200740048fb300162554a7a83ab00420012005c009075600140d2800b004b0d0c010c2d300330e5c012400b8fea1fe43d187b90016450c7314011873600740048fb3001a08d41d58005075a004401080ef034a0aec7bc810500320e5c500802509421eaa00cc2250032446c7d840219cde3604006800907560eb44aa949f1fb200f41128fb1039e4cfc9c5911b1e9a00842f98fd5247a3f4c1df8388807b39bc4aa949f1fb23acc049804b001a002401e840f08263f547e983c325e500f601b877527ea2894169943513aa3f4a00ec39b003a003400483ab000a0eb405193bf00a600fc180933f0092527c06d8301005a01a4185903529ca1edc3dc879912963c4c086805d206e00f4352833b02dd01a602c8fb31eae08947b88fd10c023da201fc00d01464efc029802d003a00241d5800500d23a8c06d8617045a3d5c112934f05a60b5c0f68eeb021a00fa034c00d01460074004805300d205fca4f8fb30c2e08b4748804b017e53947f18e9f1e263cf43da87bb09f20894a3294851e62363c5a740698146527c74893ef00d202fc0868ef080d33a449f78f9501461ab403482d31f2e07b421f81c080d33a4430b93ef045a0cd47c04053805a0eac1d6910129b20434015954f007f1fbc1d8401d80123ecc00683ad1e9e00441cd80a3277e3acc00e817f1ef2041450087ab0ffa00fc8e5911b05a63ec41128342807f002450087a9001a0064300949f1fa6272c7ec401d801a028c00483ab000a0eb4781910101fa0a7400cc2251f62185c11640118602313c83a400d80120eac002839f075a00346c08fa905aa08a4008806900d6007473780911e060e5c01f80791e9e03f43cf9075045e0a0c10a91d10436014c170802b0d423f6400c84131fa500fe00683ab073e0024008806900d6007473780f31b023f6c20b841508223f647e98fd50f12527c04585f10c1a00fa03cc009075600341cf801100d201ac00e8e6f01e6102c0b0807881230e5c00683ad07560e7c004801100d201ac00e8e6f01e6102c6c08091014241d41178283042a474410d80531f9a0b8401586a11fb2059400c8a9e81430eac0028025001a0eac1cf8009002201a4035801d1cde03cc205812b00f1024600683ab073e0024008806900d6007473780f30816057403cc23d00a100767d48229000a0b5412f801d0fee0d0c1a583010e42165c1a9401180220eb41d58005001200347d482f50f9e0bdc16495d500f241d40d7839b03423de40d58eb31fc2057411e80811fb2037c79f84850f1e1e5400e88391cde12ac35682e080f300341d583ad00221f3c17b82c92baa3ec402686ef05ea56540048fa90452001416a803b043204ac12f8e6f01e608f40408a23072601447ec8a3508563acc7ed80df1051004600483ab000a00347d482d5073e29940088009075600140068fa905aa0e7c126401187560e0c002400d80120eac002800d05aa01e404883970452055c0df87b90ff200441a5407981220e5c006800907560eb417b82f50592575403c80a1081604ac02b407987560e5c1d682f7059257540488009001a08a400282d502ae01e44c881bf0f6e1ee43e1801d0ff20d2c05c8df31ced02e639093ed0be652fa050c157037e1eec114803b23360cbc026805903563d5a03cc28700b20244004800d0452) (ReplayFast.packedGroup 6 0x14400840a3931e0042050c6ad145d027e356899081330dcc008409586f60042049d603002102463f780108117325c00840898c2e0042042c0c700210126024801080e701cc008407d8cbe004203cc625002101c630f801080db1af400840698d6e0042033c6a100210196345801080bf1a1c00840598c62004202bc4b30021015625d801080a71b14008405180063d52026c0031bad012eafb80548093000c1dc40478b7e049a01fc119023500f611f812c805b000c18a4021a1ea4dac45d4011804200440f58c46804f132c9b54019877600241da4017872e00142dd8177036e005c32e9209069a06f200bc1771bd20e2a008c02100321d840f589c503d64cd45b382c100220e041cb8c91004e16945f280892c3605acac48016804f0e5c18781eb0022009c0b5958918ea1c0c32185ad2bda012c04f402783d600444048c10803307ac008825900be004c0168b67023a0e0416086f5007a1c4c1ac83971bc6009c930862d0c3218ac374855b044202b446d84b10032065201ec1eb192231d40088bad0e16005c321402d80264e0409085bb02ee0e6c1cb802b005e30d404f946d2bca06d2013cde3072e0d643898013151a4b5ca39822f22a602040ce8345034603cc0ca4025873e009a010ccad0762009c1cf8cac803b07940234017aa463042008c01105c500562df83a100f900460088015138e098a00ac0110b7e004417e8551013d00460088262800b16ec0024011802209bc1cc80a505c50046008826280271a440048988802309d41cf8301012a0bf2005c40f20de401c16c8f348007000c016800b0b4a0ec2005c0030d160ad401682b705720024005837d075e004c1c380a5096613d4715817d0bbe4a3c2d680d50a7e10ac02b8161036605ac0c28173263e11cc31a84770466185c1f1842d25e6004446d83270dfe07e430b837d002e00742f280210d36182c43e801515d631c454b402195062fe42b98bf0803b323c55985731885005e13d826b04ee00569618b1e802310b494981d9057a0d4c064801106ee201c3b7880310d620144408015043a4dfc6458bf8802b3d1c391401186262652005c003005a01941d8400582ee06e2001c02d0762001400182b7053e002c063817c800b00b41d8800500060ae400483b5002a081c25c80110bbd00560018009076a029415a82b9002a4b4406a817503260c74910901f061a2c6a00ac009014a00540af831d24420c3436340158012029415a8b1b061a0d3418e400580060012006c43103ed002e00483b522fa058c1424003802e0df41d78013070e000c00e82a3001200b400a8049014a002c127832d153a324cae480250c2e3222005c009002602941c3802d002e0df41d78003003a0084151801500920b0401f800b04f6079c16e80310b5e0d7401e400b8012004c0528387005a0df41d78003002e007401082a3056a0054024803f085e0c7c2c8803718a21d34a3c8aeb19c2002c461800d04921a1cac7813b010a31ba024c02100060e1c00982b500120122025c161036d01262cd80e6807f0024052802d058209ac5418bf5093a2fc421d95c91182302caf88687181a003409d8084802b02941138015176e029453e82c1048e199c26580a517ce150c381806d17c200fc2d7837517a500fe1ae861717c5008600e80170012004c052837d005a0a8c2d680210a7e00fc02482270cce29f45db82c1048e132c381835d00da2f8c30b8be080930ad40048013014a005c00e85ad004214fc024827b04d609f416e8251085e0b0434f868500e20d7401e82f280930df40048013014a00742d68037009216ec5fc4049856a002400980a50092295c124804a80930ad41be80130012029400e80170b5a008429f80370092013456f82c12b920d74292404d8486012e34f802d06fa002400980a5002e00742d680210a7e174401f831f006e012438185cd00060ebc160804b0b760cb2025c593099610ec3ad837f118237746b98e271aa6212424c8fff0a1d01262dd8c56807f08746248be718260a3455c95c9058233041ae8290804300740048013014a0e1c1be802d0d86177c2c5859b004200fc64940218012004c361805d075e0ad415c8021035a4f9c06a86dd015217ba010c3870012004c052801d0d86177c2cd858b06fa00b4010803f8b5a00fc18f8037054e089a01fc27b03ce09ac018801b007b185c13b4037a3f6586c60e4021802601740048003036604ec1d785df031e064400e8021002d009654e824f17a6315c961831f17f2323c1608247085e07a2010c5df0b360cb402b840b05721ab41c98e571c9223e470580590392466c3da833f238e3a040818ecc803b000c00980091eba063200bc0030012004c1c3802d019256241c3802d0012004c052837d056a007400b8b4d168a2ca46288b30802f0e1c00b80c8803b0e1c0048013014a093200bc59b03c5000e0048013014a0e1c1d7802d056e06240c0801700321b0c35c86bf0bb6007406486dd064e0d54055938b03aa0cdc001820b041e2d3200ec6c3030a004c0c485db0b5a0ebc0c08387002e0a7c0b58009014a0df401680250042005400e83530aea05dc5c19227065900760528177003a0f3c50c825b06a500963618185002606242ed85ad070e060400b842b0d7e1ae41d782b700320a7c0b58009014a0df401686dd064e0d54055938b03aa)))) (q (q (ReplayFast.packedGroup 6 0x21cc8c2947d28f60c5ca94816102d61aa40dc80dd014e2e2406883a718b1057e0c884330d2e03a433a816902ca0b0c0d180df22c6091c18988c31ade222a0aec0290012065c0c880170cea05740e28391065a06cc603415d805200240cb8191002e19d40ae815f025a05a4b13858f118622ec9b891851ade55720d5c12d0266139409a418f831e0cb20cfc19f012d00a600481ab005106de00b800881db04540c34025804a03b2074c02501d10276012809c805f009401741b5804a314a01bc025006d0036012800c836700942fb407f804a01fa0d6c0250d6506ae01281ca834b00941b341a3804a0dc20d0c025041d067e0128ce082e300940b8419d804a4fda085c0250215012e012804a809f0094027419b804a0d92018c0250061047e012811e832f00943044195804a0c7a0c9c02503cd0646012849c831f00945bf4187804a0d4a0c1c02507ad060601289fc82ff0094a3c417d804a0c720bdc02527d505e6012868c82ef00949614173804a26c20b7c025136905b601282f282d300945c04165804a27720b1c025163105860128ba682bf00944c2415d804a26020adc02517e905660128aea82ab00945a2414d804a27c20a5c02513d905260128b78828b00946064141804a2b5209ec025182504e60128c92826f00945c54135804a2d32099c02515dd04c60128c56825f0094647412d804a2e42095c02517f104a601282dc824f00941494125804a0a32091c02504f90486012827a823b009413b411b804a09aa08cc02504a1045e012824e822700941264111804a2cc2086c02516c504260128a64820f009452b4105804a2a0a081c025153904060128a9681fb009455940fb804a302a07cc02515fd03de0128c8881eb00945af40f3804a3122078c025167503ae0128c3c81bf009454540d3804a2fc204bc0251839023e0128c4280b7009456f4009804a0024642816d004a0aa4012916700b6047c06f8c0510c22aa2004c02501de2aa4012808f173a009402d816d0012025c0f98c62812f2304458400980b6134c62691470022162c1d8816d07b60974012805b0be6002202dc05b011f0ec41cb809680b70ec4077801301e200945ac8aa900f2016c9a191a901d5016e01280f316b20afc554805b071e273c2e2808f190a301430c8ca70e12034a047d47b0dea045c617817705a219640dc80dd0c5a1814068808e80b700945ce80251552009403c8c050d2e318c3858b59070a0afc33a8619194e17940698247190a016c9a1837902d603d4460877d251210b42c58a7b0b0a132460440f590fe4dda02dc05b100503ce0128b9c81e3009464f40ef804a0aa204bc359012d00ee01c803b1e1103b61969479006d03a625789d8813b2b7c3578aea808310cc33a858f2c4e0104461816b0166592a00ac02506ca009400a82a9004a0a4c1618017049e0b741a9804b099a011c009827b0062186413b927310ba37941354015802200941548017002a03a416e804b01da0b7413e8249002e093c33b816b2a9a027437d831c81d3009400a827d04920aa413d80e902d64cd412682dd05820e5c00b824f0022012c65b957110ba0df441f886b254e0a341b6956281d3009413d8015002209f412482a9002e093c2188677266a093416080e905ba00c430c82770bca57c43be40e985820aa400b824f099e10c417883090cee0a34381935901cf17a42f385c31aad02ce2f485e71aa62a646b94015804a0aa400880e7002a09ec13580e901660534146825304ed039e01282a90742009400b824f0022039c0b5958904f609ac07485af091620ac44986b481cf005c12780e7196e0b72074c3ef07ee437c13b40e790c646a41268251063a498a008c011051600440f5826680230044012c02501d100465ef81eb0022039c16080f081cf039c07795e081e3005c5e98bb701e257dc11340f1870229f418f824702f64a241c788c311820124afd87e706662f8c94a808917c1039e02280db0026008c0738a7d071e05ea008c1eb002e2f4c00880470cce133c0098b2905823cb4460956b17c6004c30c80f0802319d40f5801717a657841cb80ef07020b0407986672b12089c0b58011008103ce0f595e101de3cb446082c117ce19d400b8bd313322674267870309a2228c32685e90b860492077d335165103b61cb958881670d640228de304420334059808081bf000c348403f81be4bfa017cb8b07222baa015c0650115008e06c80d4802f16ec0004005ab8a46c4098875a800348ac00081370056001461a946d2b35001600081772c5900063a080010202166c0bb8b3d0db21bbc37085db0bb2058421381fb29720e8409a820d06b5000600087410b362cf42eb86d90dc2005c0fd40018b3604842ec802b005e0584a368145007e582c0bb800529721614190866d03b208e401180730002544a074c1eb0761039e16089fa81c73a5c4648ef88023193c8dd400985522d645549449193d00061cf8013072e0e6c00480010d6600a462982a5038a0862001c003002101360268010814f1ab405340c38186004206dc0ed0021036607a801081ab041c00840cd8d5a03e2064c0cd0021013e0278010808b011400840c7867a004205fc31b002102e60bc8010816b0a6c00840b38d5a24f2056c2e5002102ae14c8010805b00b400840a9859e0042041c083002102967ad801080a3) (q (ReplayFast.packedGroup 6 0x207c5a784a2804f0024003843f00ca015c015800b0b16000c04a9305277e00640c2818b05a60fac4ea8067229e007c00782171dea39947798e1501c60d0409e401f800e000c01c815305b2007c10b8ef51cca3aa44648fa0803f001c16c81530006392c0e487bb103e007c8078021800e49a200fc00700063dec75a8feb299609cc7f3804d00a1002e00480070032000c169801f0b4a015c015809500ce4c141f593bf031627548a78e411c963bfc2cc87591906364c005919a803f001c0088049071e003c049804d002a1a043b681ac801f001c004800305a61c8406c80b501b602e403e804500f2016403880c301aa4c1c031934d1b26007c02a806900da01cc04285a300ea001c0018435028e06c404981a9035e3904949800f1d6207248cd934b0f6a3c148e38ed920a22d0c817401f800e002406d80c3000603641698079269a364c390807100c602d49838059008a01f405c80c900ee4d2c399872d096207ec06b8eff19061d6465786cf233500760878198803703ec07a822312f90056003801b00f200540c3401b803600a4009801b800e006c090801d016a03ba00ec16d02fa0054093812502260ce415f88a10231006e0be816d0226046400d84cb0251006e0038003002a049c38582bf0bc6228c9b588030fca4a5419983b9071e4d0a00ac129036e00240038003002a04848f3803100be02b41cb8143064a0edc0c4818c802b001c27c80152882013200ac007009e13e40c980070012045c001809123ce012c0188089023a006c08d4007803e004c0038129000e0464123817d004217cc03f8015004e045c089801d024219cc2658a27023a00bc3ea880311aa09949a1926302460a8c1c7816b264e497426d84d9011a00d2017c007022604640308020804f047c010c00702da007c010861902390086003801f0042004c0894021800e046433c8247003a048416081290e0e1794003811b0336132c9ac80090866005c08b401d8066007a003c021013a060c00f8619003a0084047801f06b21bd401080270ad2216c93080070a7e025c0bb80d302fe2c7a00ec09d02fa007c010801d036a016c0b48c010c32023a010c09d004e007433a801f0b1e002412c80410086091c0c08383251222ec884804706f200bc0b5802080870104013858f013a007433a81070212258410c4041803e009c2c7809d0ad219d41ac817d00321d344608041021205c416086f50c32001c07e95f102010106013858f0cea02740be874d1176230c8f08009003e096400e82471bc605ec151809f014209a40588041008635cc1228b611f7a3a4a021c01d001205ec013858f0cea02740be874d1186007c1ac830104b21c840e180e10f6e289475d8ddd16c201ba020c2470cea02740be80270b1e1d3446191e1003e002445d8de3054609941ac8259045207846ee82450221009e0db8041025a00740998391004d010600f81b70012011c098812b008601041964043836e4cd4081801d02660a9402181348083007c99a813505821864324812e804f007433a80810355007600f80330012005c00e809d02fa19d4013874d1176461408081031bca0412013c09d001201040c081b7003a007c12c817d0cea091c3a688bb22120de40b5802702960534098815b01660912013c01f004204d409680270bc6179407b8619025d009e013832c804346142678de502de04440b9814901664daa00ec009002e02740048041014e007c06281790b1e04c409a812d0e16007407b8619025e179401040c5813a002402081810cea007c19680d30306025c0b484cf0d2e10cc30c824704da023a053c1b70206163c06f4043808603da04ec013003d02060d28102805f05540ac802f0ed9010600f835904424e5c10f80cd02760202019c0470011007e019801f030d00ce00f80330226049400a82c1025202740a19367022e1334020811d0456559c29f820910fa09e49024041803e005404e814300820e5c17680090b8a169486984b528f62eec0608473029e0f8c1088200813b007c08c86790066044c0948121099604940c9822b023a0054020868f05820e5c90388e90c8e22d443984df0d62048c151821303ba0a5c30d82372a05010600f803302260b0400a812502da178c0948031240e4d9c0904033803e00a699a8186803f00a40048017014e034445d9109118221ac06e817d003e04d408181cd026223a4196401f81d2002406e817d0052029c06888bb2212230c33a801f0066059402d80df01e21a6406281cd02d615bc04b870301ce1582019c58f003e037408f800902fa00a405380d1117644248c288c1107e230c43991e1072e19d40bd8033026e01040a0811102b61f4418182c10e06134493e80e50711010607486750d5e02740a68a91008216940084137ab1207340b5955d022100ce083810502122fcc3578032803f002405380d1117646141cb8675003e041406f84330d5e54a4019d5c70201007e00480dd02fa029c0748029002e0344460886b11760e5c33a8247026e007c86f821305da53ec20f951f00660f5456e8145012e00940c18703002254349c3414594aa056c0a68697008104de2f287012c32044436480d2803f023c00f814481bb4cd405340d1a2c64cd40be40a78012005c0c7815d07360024014867503221a5c219815f2c4e07145d086af118622ec2d681371102) (ReplayFast.packedGroup 4 0x2c00b816706ae0c142df8009000e005c005835702ce0c1402e85ad012200442498295001e0b4c0cf81150d02063c0bb803722ae0df4058801c802f001c004800b047e0ccc007800305a60da404280170b16166c2d28011002a05f40ca874d072e22ec1db918503125624a2080250bba05e42d691f5027204c43818543034d005e0048007001e002c169823f06d202142ef801700be022c01e8325010d005e0038009036e0b4c007800b047e0da404285df0856176c2d68003018e4eac00880ab002a05f400b95c50305005e00a80f701f2164400d400b8012005c003804d003e0044005800f01d9007e00480070016162c00c800305a610fc02b802b012a019c98283eb01824efc0c2818b13aa453c725801f0042085c03d8ef51cca3ab47798f771f76128c04d88c91062051c8e383c90746032a010c007004201ac0a88efb1d323c647768481007d008600380031c9607243dd881f004e00848384027800e000c72581c90f761f843dc87b51d8e0b4c764903f1fea3e1c01d82ab0dfa3c6c04d89e1055e03fc3bc81df07e21d9200fc009000e000c02b802b0016162c04a9305277e392c03383eb229e0b4c4ea801903160614032843f003e009c0ab81c90f761f840148f150dfa3a6c1568273009a01447884029800e000c72581c90f76))) (q (ReplayFast.packedGroup 3 0xe1c8f383b7002e166c2d2801107361a040028693021606b400681910492068c1c68dff0eb605a2002c003000e002400a91f70152479c02e842b06be020c00b8387076e0e6c2cd858b0026042c0d68191000a06cc33d80ea800b000c003800923ee02a48f3805d08560d7c0418005027e005c1b08013017e0f0402986570146029401e800f070e00b42d295a3016e0ca426480110b1614fc905819c800b000c0048015002e004c8f38191070e0edc1cd81ad0d3e169400886810b160e3c07981a30009005e0018009000e47dc05485db23ce01741c385bf0059003e05e80cf02ea02ba001c0070005002e0db80150012) (q (ReplayFast.packedGroup 2 0x54006858f0b2604d4008922b0002025404881550b5a019c29f84cb163e0432006c0150012001c002800b001a04d4915800102aa16b42a1817d0212486c460883f109249f473483d1021a0264044801124a203d2006c007000a002c00a81a101120434219817d0212486c34181f0800b000c00480150026) (ReplayFast.packedGroup 1 0x2c00280f1001600140888005001600540038009000202d406d8045004603640aa8163071e00641be956e8003001400580bb000a002c00380090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35829 : (runProg 6 (evenMask 217) (s35829,get4 s35829 0) p35829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h29 h48 h58 h63 h64 h78 h79 h86 h96 h103 h106 h116 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s35829 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R (R Z7538 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z928,(R Z4646 u63 63),Z928,Z928⟩,⟨(R Z1813 u103 103),(R (R Z5735 u48 48) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u116 Z2602 116),(R (R Z6566 u64 64) u128 128),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u68 Z167 68),Z3789,Z7737,(R u68 Z167 68)⟩,⟨Z1158,(R (R (R Z5141 u48 48) u86 86) u103 103),Z1158,Z1158⟩,⟨Z1984,(R Z5820 u48 48),Z1984,Z1984⟩,⟨(R u53 Z2761 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4194,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1341,Z5305,Z1341,Z1341⟩,⟨Z2195,(R (R Z6098 u64 64) u128 128),Z2195,Z2195⟩,⟨(R u57 Z3001 57),(R Z7079 u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4365 u63 63),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u29 Z1507 29),(R (R Z5472 u63 63) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2342,(R (R (R Z6348 u64 64) u80 80) u128 128),Z2342,Z2342⟩,⟨Z3372,(R (R Z7331 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3651,Z7593,(R u65 Z24 65)⟩,⟨(R u4 Z973 4),Z4682,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1857 68),(R Z5762 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2698 116),(R (R Z6652 u64 64) u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u65 Z207 65),Z3835,Z7772,(R u65 Z207 65)⟩,⟨Z1181,(R (R Z5173 u48 48) u86 86),Z1181,Z1181⟩,⟨Z2046,(R Z5843 u48 48),Z2046,Z2046⟩,⟨(R u117 Z2833 117),Z6904,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4236,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1384,Z5357,Z1384,Z1384⟩,⟨Z2224,(R (R Z6166 u64 64) u128 128),Z2224,Z2224⟩,⟨Z3052,(R (R Z7127 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4513 u103 103) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u79 Z1596 79),Z5497,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u78 Z2384 78),(R (R Z6400 u64 64) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3420,(R Z7404 u80 80),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3712,Z7639,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R Z4720 u63 63),Z1023,Z1023⟩,⟨Z1928,(R Z5781 u106 106),Z1928,Z1928⟩,⟨(R u53 Z2722 53),(R (R Z6700 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3876,(R (R Z7816 u64 64) u128 128),(R u78 Z269 78)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5205,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R Z2079 u103 103),(R Z5861 u63 63),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2901,Z6976,Z2901,Z2901⟩⟩,⟨⟨(R u79 Z532 79),(R Z4285 u48 48),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1410,Z5387,Z1410,Z1410⟩,⟨Z2244,(R (R Z6232 u64 64) u128 128),Z2244,Z2244⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7169 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4562 u48 48) u106 106),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1680,(R (R Z5671 u63 63) u106 106),Z1680,Z1680⟩,⟨(R u79 Z2437 79),Z6462,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3485,(R Z7440 u80 80),Z3485,Z3485⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3739,Z7694,(R u4 Z150 4)⟩,⟨Z1096,(R Z5082 u86 86),Z1096,Z1096⟩,⟨Z1957,(R Z5800 u48 48),Z1957,Z1957⟩,⟨(R u117 Z2744 117),Z6773,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4150 u86 86) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1312 u58 58),Z5277,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2138,Z6006,Z2138,Z2138⟩,⟨(R u121 Z2937 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4325 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1432 96),Z5410,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2291 u106 106),(R Z6302 u80 80),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3261 u128 128),Z7253,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z875,Z4589,Z875,Z875⟩,⟨Z1736,(R Z5697 u63 63),Z1736,Z1736⟩,⟨Z2507,Z6522,Z2507,Z2507⟩,⟨Z3548,(R (R (R Z7487 u64 64) u80 80) u128 128),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R (R Z7551 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z950,(R Z4662 u48 48),Z950,Z950⟩,⟨(R Z1817 u103 103),(R Z5741 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2634 u52 52),Z6582,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u68 Z171 68),Z3805,(R (R Z7747 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1164,(R (R Z5154 u86 86) u106 106),Z1164,Z1164⟩,⟨Z1995,(R Z5827 u63 63),Z1995,Z1995⟩,⟨(R u117 Z2781 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4212 u103 103),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1347,(R Z5311 u63 63),Z1347,Z1347⟩,⟨Z2207,Z6122,Z2207,Z2207⟩,⟨(R u57 Z3014 57),Z7089,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4473 u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 Z1539 96),Z5479,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2347,Z6362,Z2347,Z2347⟩,⟨Z3378,Z7349,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,Z7601,(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R Z4690 u63 63),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u116 (R u68 Z1863 68) 116),(R (R Z5768 u48 48) u106 106),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u116 Z2705 116),Z6658,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u65 Z214 65),Z3841,Z7788,(R u65 Z214 65)⟩,⟨Z1195,(R (R (R Z5177 u48 48) u63 63) u86 86),Z1195,Z1195⟩,⟨(R Z2054 u48 48),(R Z5847 u48 48),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u117 Z2845 117),(R Z6932 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4246,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1389,(R Z5362 u63 63),Z1389,Z1389⟩,⟨Z2230,Z6182,Z2230,Z2230⟩,⟨(R (R Z3076 u52 52) u58 58),Z7140,(R (R Z3076 u52 52) u58 58),(R (R Z3076 u52 52) u58 58)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4530 u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u96 Z1633 96),Z5503,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u78 Z2394 78),Z6414,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3427,(R (R (R Z7410 u64 64) u80 80) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3719,Z7656,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R Z4726 u63 63),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z1935,(R (R Z5787 u63 63) u106 106),Z1935,Z1935⟩,⟨(R u53 Z2728 53),(R Z6716 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3881,(R (R Z7829 u64 64) u128 128),(R Z303 u15 15)⟩,⟨(R u121 Z1270 121),Z5218,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,(R Z5867 u63 63),Z2083,Z2083⟩,⟨(R u57 Z2921 57),Z6986,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4292,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1419 u32 32),Z5394,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2264 u48 48),Z6254,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z7187 u64 64) u128 128),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4569 u106 106),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u65 Z1698 65),Z5678,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u79 Z2446 79),Z6484,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3495,(R Z7450 u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3756,(R (R Z7704 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1100,(R (R Z5095 u48 48) u86 86),Z1100,Z1100⟩,⟨Z1965,(R Z5806 u63 63),Z1965,Z1965⟩,⟨(R u117 Z2749 117),(R Z6785 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4168 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1320,Z5283,Z1320,Z1320⟩,⟨Z2149,Z6020,Z2149,Z2149⟩,⟨(R u121 Z2941 121),Z7042,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z595 u80 80),Z4333,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1444,Z5415,Z1444,Z1444⟩,⟨Z2295,(R Z6318 u80 80),Z2295,Z2295⟩,⟨Z3323,(R (R Z7271 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z887,Z4604,Z887,Z887⟩,⟨(R Z1762 u106 106),(R Z5707 u63 63),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6532 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3568,(R (R Z7500 u64 64) u128 128),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3629,Z7561,(R u1 Z14 1)⟩,⟨Z958,(R (R Z4669 u48 48) u63 63),Z958,Z958⟩,⟨(R u4 Z1827 4),(R (R Z5749 u63 63) u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2649 116),Z6613,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z175,Z3823,Z7756,Z175⟩,⟨Z1172,(R Z5159 u86 86),Z1172,Z1172⟩,⟨Z2003,(R Z5834 u63 63),Z2003,Z2003⟩,⟨(R u117 Z2787 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4217,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1364,(R Z5320 u48 48),Z1364,Z1364⟩,⟨Z2213,Z6140,Z2213,Z2213⟩,⟨(R u121 Z3028 121),Z7101,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4490,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u29 Z1564 29),(R Z5487 u63 63),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2356,Z6370,Z2356,Z2356⟩,⟨Z3385,(R (R Z7369 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R (R Z7617 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),Z4702,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),(R (R Z5772 u48 48) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u116 Z2710 116),Z6674,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨Z228,Z3860,(R (R Z7795 u64 64) u128 128),Z228⟩,⟨(R u96 Z1213 96),(R (R Z5182 u63 63) u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2068,(R (R Z5851 u48 48) u63 63),Z2068,Z2068⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z6942 u80 80),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R Z514 u15 15),Z4254,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1393,(R (R Z5372 u63 63) u103 103),Z1393,Z1393⟩,⟨Z2235,Z6194,Z2235,Z2235⟩,⟨Z3088,(R (R Z7151 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4549 u63 63) u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z5508 u63 63),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6430,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3445,(R (R (R Z7422 u64 64) u80 80) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3726,Z7669,(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z4732 u63 63),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z1942,Z5792,Z1942,Z1942⟩,⟨(R (R u53 Z2736 53) u61 61),Z6732,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u79 Z315 79),(R Z3970 u63 63),(R (R Z7839 u64 64) u128 128),(R u79 Z315 79)⟩,⟨(R Z1282 u93 93),(R Z5259 u103 103),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u57 Z2097 57),(R Z5872 u63 63),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R Z7000 u64 64) u128 128),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u4 Z557 4),Z4301,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1423,(R Z5398 u48 48),Z1423,Z1423⟩,⟨Z2274,Z6273,Z2274,Z2274⟩,⟨(R Z3205 u128 128),Z7205,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4577 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5685,Z1712,Z1712⟩,⟨Z2485,Z6494,Z2485,Z2485⟩,⟨Z3505,(R Z7464 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3776,(R (R Z7717 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1134,(R Z5129 u86 86),Z1134,Z1134⟩,⟨Z1971,Z5811,Z1971,Z1971⟩,⟨Z2753,Z6803,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z367 68),(R Z4177 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1330,(R Z5292 u48 48),Z1330,Z1330⟩,⟨(R Z2159 u58 58),(R Z6042 u80 80),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z2945 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4338,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u29 Z1461 29),Z5448,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R Z2316 u61 61),(R Z6330 u80 80),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3339,(R (R Z7282 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R Z913 u86 86),(R Z4619 u63 63),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1766,(R (R (R Z5716 u63 63) u103 103) u106 106),Z1766,Z1766⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6546,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3577,(R (R Z7511 u64 64) u128 128),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R (R Z7577 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z967,Z4673,Z967,Z967⟩,⟨(R u68 Z1848 68),(R (R Z5754 u48 48) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u116 Z2694 116),Z6634,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u1 Z182 1),Z3829,Z7763,(R u1 Z182 1)⟩,⟨Z1177,(R (R Z5165 u48 48) u86 86),Z1177,Z1177⟩,⟨Z2034,(R Z5839 u48 48),Z2034,Z2034⟩,⟨(R u53 Z2810 53),Z6890,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4226 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,(R Z5326 u63 63),Z1372,Z1372⟩,⟨Z2219,Z6150,Z2219,Z2219⟩,⟨(R u121 Z3038 121),Z7121,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4509 u63 63),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u96 Z1586 96),(R Z5491 u48 48),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2377,Z6382,Z2377,Z2377⟩,⟨Z3413,Z7392,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3696,Z7627,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z4713,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u117 Z1907 117),(R Z5776 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u116 Z2716 116),(R (R Z6688 u64 64) u128 128),(R u116 Z2716 116),(R u116 Z2716 116)⟩⟩,⟨⟨(R Z253 u14 14),Z3868,(R (R Z7807 u64 64) u128 128),(R Z253 u14 14)⟩,⟨(R u96 Z1228 96),(R (R Z5191 u63 63) u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2073,(R Z5856 u63 63),Z2073,Z2073⟩,⟨(R u116 Z2892 116),(R (R Z6958 u64 64) u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4274 u106 106),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1398,(R Z5379 u106 106),Z1398,Z1398⟩,⟨Z2239,Z6214,Z2239,Z2239⟩,⟨(R u116 Z3098 116),Z7159,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R Z4553 u106 106),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z5665 u48 48) u106 106),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2430,(R (R Z6446 u64 64) u128 128),Z2430,Z2430⟩,⟨Z3471,(R (R (R Z7433 u64 64) u80 80) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3733,(R (R Z7681 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1087,(R Z5073 u86 86),Z1087,Z1087⟩,⟨Z1948,(R Z5796 u48 48),Z1948,Z1948⟩,⟨(R u117 Z2740 117),Z6745,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4126 u86 86),(R (R Z7847 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1302,(R (R Z5270 u48 48) u106 106),Z1302,Z1302⟩,⟨(R u121 Z2126 121),Z5982,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2933 121),Z7018,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4310 u63 63),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1427 96),(R (R Z5402 u48 48) u63 63),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2285,(R (R Z6290 u64 64) u128 128),Z2285,Z2285⟩,⟨Z3209,(R (R Z7237 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z859,(R (R Z4585 u63 63) u106 106),Z859,Z859⟩,⟨Z1726,(R Z5689 u48 48),Z1726,Z1726⟩,⟨(R (R Z2503 u80 80) u128 128),Z6510,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3534,(R (R (R Z7478 u64 64) u80 80) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3783,(R (R Z7726 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1151,(R Z5135 u86 86),Z1151,Z1151⟩,⟨Z1975,(R Z5816 u63 63),Z1975,Z1975⟩,⟨(R u53 Z2757 53),Z6823,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4186 u63 63) u86 86),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1337,(R Z5296 u48 48),Z1337,Z1337⟩,⟨Z2189,Z6074,Z2189,Z2189⟩,⟨(R u121 Z2977 121),(R Z7075 u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4354,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u29 Z1472 29) u61 61),(R (R Z5463 u63 63) u103 103),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R Z2321 u61 61),(R Z6338 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3353,(R (R (R Z7306 u64 64) u80 80) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z917,Z4632,Z917,Z917⟩,⟨Z1787,(R (R Z5731 u63 63) u103 103),Z1787,Z1787⟩,⟨(R (R Z2584 u52 52) u58 58),Z6554,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3583,(R (R Z7521 u64 64) u128 128),Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R (R Z7545 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z935,(R Z4648 u63 63),Z935,Z935⟩,⟨(R Z1814 u103 103),(R (R Z5736 u48 48) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2606,(R (R Z6568 u64 64) u128 128),Z2606,Z2606⟩⟩,⟨⟨(R u68 Z168 68),Z3792,(R (R Z7740 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1160,(R (R (R Z5147 u63 63) u86 86) u103 103),Z1160,Z1160⟩,⟨Z1985,(R Z5821 u48 48),Z1985,Z1985⟩,⟨(R u53 Z2762 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4196,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1342,(R Z5306 u63 63),Z1342,Z1342⟩,⟨Z2196,(R (R Z6100 u64 64) u128 128),Z2196,Z2196⟩,⟨(R u57 Z3002 57),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4366 u63 63),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u29 Z1509 29),Z5473,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2344,Z6350,Z2344,Z2344⟩,⟨Z3373,Z7339,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3671,Z7594,(R u65 Z25 65)⟩,⟨(R u4 Z976 4),Z4686,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1859 68),(R Z5764 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u116 Z2699 116),Z6653,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u65 Z208 65),Z3837,(R (R Z7781 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1182,(R (R Z5174 u48 48) u86 86),Z1182,Z1182⟩,⟨(R Z2051 u48 48),(R Z5844 u48 48),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u117 Z2834 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z462 u14 14),Z4242,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1386,Z5358,Z1386,Z1386⟩,⟨Z2225,(R (R Z6168 u64 64) u128 128),Z2225,Z2225⟩,⟨(R (R (R Z3073 u52 52) u58 58) u64 64),Z7134,(R (R (R Z3073 u52 52) u58 58) u64 64),(R (R (R Z3073 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4520 u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1597,(R Z5498 u63 63),Z1597,Z1597⟩,⟨Z2388,Z6402,Z2388,Z2388⟩,⟨Z3422,(R Z7405 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3713,(R (R Z7642 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),Z4721,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1929,(R (R Z5782 u63 63) u106 106),Z1929,Z1929⟩,⟨(R u53 Z2724 53),(R (R Z6705 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3877,(R (R Z7822 u64 64) u128 128),(R Z277 u86 86)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5206,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R Z2080 u103 103),(R Z5862 u63 63),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u116 Z2904 116),Z6978,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4286 u48 48),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1415 u32 32),Z5388,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2245,(R Z6234 u80 80),Z2245,Z2245⟩,⟨Z3158,(R (R Z7171 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R Z4563 u48 48) u106 106),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u65 Z1689 65),Z5672,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2439,Z6468,Z2439,Z2439⟩,⟨Z3489,(R Z7441 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3741,(R (R Z7696 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1097,(R Z5085 u86 86),Z1097,Z1097⟩,⟨Z1961,(R (R Z5801 u48 48) u63 63),Z1961,Z1961⟩,⟨(R u117 Z2745 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4152 u86 86) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1313 u58 58),(R Z5278 u48 48),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2140,Z6013,Z2140,Z2140⟩,⟨(R u121 Z2938 121),(R (R Z7033 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4326 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1433 96),(R Z5411 u63 63),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2292 u106 106),(R Z6306 u80 80),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3263,(R (R Z7256 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z879,Z4592,Z879,Z879⟩,⟨Z1744,(R Z5701 u63 63),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6524,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3550,Z7491,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3606,Z7553,(R u1 Z11 1)⟩,⟨Z952,(R Z4665 u48 48),Z952,Z952⟩,⟨Z1818,(R (R Z5742 u63 63) u103 103),Z1818,Z1818⟩,⟨(R Z2635 u52 52),(R (R Z6597 u64 64) u128 128),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u68 Z172 68),Z3806,Z7750,(R u68 Z172 68)⟩,⟨Z1165,(R (R (R Z5156 u63 63) u86 86) u106 106),Z1165,Z1165⟩,⟨Z1998,Z5829,Z1998,Z1998⟩,⟨(R u117 Z2782 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4213 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1349,(R Z5312 u63 63),Z1349,Z1349⟩,⟨Z2208,Z6126,Z2208,Z2208⟩,⟨(R u57 Z3015 57),Z7091,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4474 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5480 u63 63),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2348,Z6364,Z2348,Z2348⟩,⟨Z3380,(R (R Z7352 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,(R (R Z7604 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R Z4692 u63 63),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u116 (R u68 Z1864 68) 116),(R (R Z5769 u48 48) u106 106),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u116 Z2706 116),(R (R Z6669 u64 64) u128 128),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u65 Z218 65),Z3854,(R (R Z7790 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R Z1203 u32 32),(R Z5179 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2055 u48 48),(R Z5848 u48 48),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2847 117),(R Z6934 u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4248,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1390,(R (R Z5366 u48 48) u103 103),Z1390,Z1390⟩,⟨Z2232,Z6184,Z2232,Z2232⟩,⟨(R (R (R Z3078 u52 52) u58 58) u64 64),Z7141,(R (R (R Z3078 u52 52) u58 58) u64 64),(R (R (R Z3078 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4536 u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u96 Z1634 96),Z5504,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2395 u106 106),Z6422,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3428,(R Z7412 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3721,(R (R Z7659 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 (R u29 Z1041 29) 53),(R Z4729 u63 63),(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨Z1937,(R (R Z5788 u63 63) u106 106),Z1937,Z1937⟩,⟨(R u53 Z2731 53),Z6719,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z304,Z3910,(R (R Z7831 u64 64) u128 128),Z304⟩,⟨(R u121 Z1271 121),(R Z5221 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),(R Z5868 u63 63),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2926 57),Z6989,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4293,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1420 u32 32),Z5395,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2267 u48 48),Z6258,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7191 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4570 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z5679 u63 63),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2448 u103 103),(R (R Z6489 u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3498,(R (R (R Z7452 u64 64) u80 80) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3757,(R (R Z7711 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1101,(R Z5098 u86 86),Z1101,Z1101⟩,⟨Z1966,Z5807,Z1966,Z1966⟩,⟨(R u117 Z2750 117),(R Z6787 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4169 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1322,(R Z5284 u63 63),Z1322,Z1322⟩,⟨Z2151,(R (R Z6026 u64 64) u128 128),Z2151,Z2151⟩,⟨(R u121 Z2942 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z599,Z4334,Z599,Z599⟩,⟨(R u29 Z1450 29),(R Z5416 u63 63),(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨Z2299,(R Z6322 u80 80),Z2299,Z2299⟩,⟨Z3331,Z7274,Z3331,Z3331⟩⟩,⟨⟨Z888,Z4609,Z888,Z888⟩,⟨(R Z1763 u106 106),(R (R (R Z5710 u48 48) u103 103) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6534,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3569,Z7505,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R (R Z7563 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z961,(R (R Z4670 u48 48) u63 63),Z961,Z961⟩,⟨(R u4 Z1831 4),(R (R Z5751 u63 63) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2658,(R (R Z6626 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z176 1),Z3826,(R (R Z7758 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1174,(R Z5160 u86 86),Z1174,Z1174⟩,⟨Z2030,(R Z5836 u63 63),Z2030,Z2030⟩,⟨Z2806,Z6878,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z424 65),Z4220,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1365,Z5323,Z1365,Z1365⟩,⟨Z2215,Z6142,Z2215,Z2215⟩,⟨(R u121 Z3029 121),(R (R Z7106 u64 64) u128 128),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4493,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R (R (R Z1578 u15 15) u32 32) u63 63),(R Z5488 u48 48),(R (R (R Z1578 u15 15) u32 32) u63 63),(R (R (R Z1578 u15 15) u32 32) u63 63)⟩,⟨Z2365,Z6372,Z2365,Z2365⟩,⟨Z3386,(R (R Z7382 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,Z7619,(R u65 Z33 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z4705 u63 63),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u53 Z1885 53),(R (R (R Z5773 u48 48) u63 63) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u116 Z2713 116),Z6678,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R Z249 u14 14),Z3861,Z7799,(R Z249 u14 14)⟩,⟨(R u96 Z1216 96),(R (R Z5186 u63 63) u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2070,(R (R Z5852 u48 48) u63 63),Z2070,Z2070⟩,⟨(R Z2882 u52 52),(R (R (R Z6945 u64 64) u80 80) u128 128),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R Z515 u15 15),Z4266,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1394,(R Z5374 u106 106),Z1394,Z1394⟩,⟨Z2236,Z6206,Z2236,Z2236⟩,⟨(R u116 Z3092 116),Z7152,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R (R Z4550 u63 63) u103 103),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5656 u48 48) u103 103),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R (R Z2424 u15 15) u48 48) u63 63),Z6434,(R (R (R Z2424 u15 15) u48 48) u63 63),(R (R (R Z2424 u15 15) u48 48) u63 63)⟩,⟨Z3446,(R Z7423 u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3727,(R (R Z7672 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1077,(R Z5064 u86 86),Z1077,Z1077⟩,⟨Z1944,Z5793,Z1944,Z1944⟩,⟨(R u117 Z2737 117),(R Z6733 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u79 Z321 79),(R Z3971 u63 63),(R (R Z7841 u64 64) u128 128),(R u79 Z321 79)⟩,⟨Z1288,(R (R Z5261 u48 48) u103 103),Z1288,Z1288⟩,⟨(R u121 Z2121 121),(R Z5970 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2930 121),Z7005,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4302,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1424,(R Z5399 u48 48),Z1424,Z1424⟩,⟨Z2275,Z6277,Z2275,Z2275⟩,⟨(R Z3206 u128 128),(R (R Z7214 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4578 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1717,(R Z5686 u63 63),Z1717,Z1717⟩,⟨Z2491,Z6502,Z2491,Z2491⟩,⟨Z3527,(R (R (R Z7467 u64 64) u80 80) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3778,Z7719,(R u68 Z160 68)⟩,⟨Z1135,(R Z5130 u86 86),Z1135,Z1135⟩,⟨Z1972,Z5812,Z1972,Z1972⟩,⟨(R u53 Z2754 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4178 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1331,(R Z5293 u48 48),Z1331,Z1331⟩,⟨(R Z2160 u58 58),Z6050,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2973 121),(R Z7068 u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4344 u48 48),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u29 Z1464 29),(R Z5453 u63 63),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R Z2318 u61 61),(R Z6333 u80 80),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3341,Z7287,Z3341,Z3341⟩⟩,⟨⟨Z914,(R Z4620 u63 63),Z914,Z914⟩,⟨Z1770,(R (R Z5718 u48 48) u103 103),Z1770,Z1770⟩,⟨Z2560,Z6549,Z2560,Z2560⟩,⟨Z3579,Z7512,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7582,(R u65 Z21 65)⟩,⟨Z968,Z4674,Z968,Z968⟩,⟨(R u68 Z1851 68),(R Z5755 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u116 Z2695 116),Z6638,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u1 Z186 1),Z3830,(R (R Z7765 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1178,(R Z5169 u86 86),Z1178,Z1178⟩,⟨Z2036,(R Z5840 u48 48),Z2036,Z2036⟩,⟨(R u53 Z2818 53),Z6895,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z436,(R Z4228 u48 48),Z436,Z436⟩,⟨Z1373,Z5354,Z1373,Z1373⟩,⟨Z2220,Z6154,Z2220,Z2220⟩,⟨(R u121 Z3039 121),Z7122,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4510 u63 63),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5492 u48 48),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u78 Z2378 78),Z6386,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3415,(R (R Z7394 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3707,(R (R Z7629 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),Z4714,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1914 117),(R Z5777 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u116 Z2717 116),Z6689,(R u116 Z2717 116),(R u116 Z2717 116)⟩⟩,⟨⟨(R Z254 u14 14),Z3873,Z7808,(R Z254 u14 14)⟩,⟨(R Z1231 u86 86),(R (R Z5192 u63 63) u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2076,Z5857,Z2076,Z2076⟩,⟨Z2895,Z6964,Z2895,Z2895⟩⟩,⟨⟨(R u79 Z525 79),(R Z4275 u106 106),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1403,(R (R Z5381 u63 63) u106 106),Z1403,Z1403⟩,⟨Z2240,Z6218,Z2240,Z2240⟩,⟨(R Z3101 u128 128),Z7160,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z4556 u106 106),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z5666 u106 106),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u79 Z2431 79),(R (R Z6448 u64 64) u128 128),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3472,(R Z7437 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3735,(R (R Z7684 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1088,(R (R Z5077 u86 86) u103 103),Z1088,Z1088⟩,⟨Z1949,(R Z5797 u48 48),Z1949,Z1949⟩,⟨(R u117 Z2741 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4130 u86 86),(R (R Z7850 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1305,(R Z5271 u106 106),Z1305,Z1305⟩,⟨(R u121 Z2128 121),Z5986,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2934 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4311 u63 63),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1429,Z5405,Z1429,Z1429⟩,⟨Z2287,(R (R Z6292 u64 64) u128 128),Z2287,Z2287⟩,⟨(R Z3258 u128 128),Z7242,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z864,(R (R Z4586 u63 63) u106 106),Z864,Z864⟩,⟨Z1729,(R Z5690 u48 48),Z1729,Z1729⟩,⟨(R (R Z2504 u80 80) u128 128),Z6514,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3538,(R (R (R Z7482 u64 64) u80 80) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3784,Z7727,(R u68 Z164 68)⟩,⟨Z1155,(R Z5136 u86 86),Z1155,Z1155⟩,⟨Z1976,(R Z5817 u48 48),Z1976,Z1976⟩,⟨(R u53 Z2758 53),Z6825,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z387,(R (R Z4187 u63 63) u86 86),Z387,Z387⟩,⟨Z1338,(R (R Z5297 u48 48) u63 63),Z1338,Z1338⟩,⟨Z2191,Z6076,Z2191,Z2191⟩,⟨(R u121 Z2979 121),(R Z7076 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4358,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z5465 u106 106),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨Z2322,(R Z6340 u80 80),Z2322,Z2322⟩,⟨Z3355,Z7313,Z3355,Z3355⟩⟩,⟨⟨Z919,Z4637,Z919,Z919⟩,⟨Z1789,(R (R Z5732 u48 48) u103 103),Z1789,Z1789⟩,⟨(R Z2585 u58 58),Z6557,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3585,Z7523,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,Z7546,(R u1 Z7 1)⟩,⟨Z938,(R Z4652 u48 48),Z938,Z938⟩,⟨Z1815,(R (R (R Z5737 u48 48) u63 63) u103 103),Z1815,Z1815⟩,⟨Z2611,Z6578,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z169 68),Z3801,Z7744,(R u68 Z169 68)⟩,⟨Z1161,(R (R Z5149 u86 86) u106 106),Z1161,Z1161⟩,⟨Z1986,(R (R Z5822 u48 48) u63 63),Z1986,Z1986⟩,⟨(R u53 Z2763 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4206,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1343,Z5307,Z1343,Z1343⟩,⟨Z2198,(R Z6110 u80 80),Z2198,Z2198⟩,⟨(R u57 Z3003 57),Z7082,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4367 u63 63),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1518,(R Z5474 u48 48),Z1518,Z1518⟩,⟨Z2345,Z6354,Z2345,Z2345⟩,⟨Z3375,(R (R Z7342 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3674,(R (R Z7596 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),Z4688,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z5766 u106 106),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2703 116),Z6654,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u65 Z212 65),Z3839,(R (R Z7786 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1186,(R (R Z5175 u48 48) u86 86),Z1186,Z1186⟩,⟨(R Z2052 u48 48),(R Z5845 u48 48),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2836 117),Z6928,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z464,Z4244,Z464,Z464⟩,⟨Z1387,Z5360,Z1387,Z1387⟩,⟨Z2226,(R Z6174 u80 80),Z2226,Z2226⟩,⟨(R (R (R Z3074 u52 52) u58 58) u64 64),(R (R Z7136 u64 64) u128 128),(R (R (R Z3074 u52 52) u58 58) u64 64),(R (R (R Z3074 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4524 u103 103),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u79 Z1598 79),Z5499,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u78 Z2389 78),Z6406,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3424,(R Z7407 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3716,Z7643,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1030 53),Z4722,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1931,(R Z5784 u106 106),Z1931,Z1931⟩,⟨(R u53 Z2725 53),(R (R Z6706 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z281,Z3878,(R (R Z7826 u64 64) u128 128),Z281⟩,⟨(R u57 Z1250 57),(R Z5207 u63 63),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2081 u103 103),Z5863,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2909 u128 128),(R (R Z6981 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z543,(R Z4288 u48 48),Z543,Z543⟩,⟨(R Z1417 u32 32),(R Z5389 u63 63),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2256,Z6242,Z2256,Z2256⟩,⟨(R (R (R Z3179 u58 58) u61 61) u64 64),Z7182,(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R Z4564 u48 48) u106 106),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u65 Z1692 65),(R Z5673 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u79 Z2440 79),Z6470,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3491,(R (R (R Z7443 u64 64) u80 80) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3743,Z7699,(R u4 Z152 4)⟩,⟨Z1098,(R (R Z5087 u63 63) u86 86),Z1098,Z1098⟩,⟨Z1962,Z5804,Z1962,Z1962⟩,⟨(R u117 Z2747 117),(R Z6779 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4161 u48 48) u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1317,Z5280,Z1317,Z1317⟩,⟨Z2145,Z6014,Z2145,Z2145⟩,⟨(R u121 Z2939 121),(R (R Z7035 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4328 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1438 96),Z5412,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2293,(R Z6309 u80 80),Z2293,Z2293⟩,⟨Z3317,Z7259,Z3317,Z3317⟩⟩,⟨⟨Z882,(R Z4593 u48 48),Z882,Z882⟩,⟨(R Z1760 u106 106),(R Z5704 u63 63),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6529 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3563,Z7493,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,Z7554,(R u1 Z12 1)⟩,⟨Z954,(R Z4667 u48 48),Z954,Z954⟩,⟨(R u4 Z1822 4),(R (R Z5746 u63 63) u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2639,(R (R Z6598 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z173 68),Z3808,Z7751,(R u68 Z173 68)⟩,⟨Z1167,(R Z5157 u86 86),Z1167,Z1167⟩,⟨Z2000,Z5830,Z2000,Z2000⟩,⟨(R u117 Z2784 117),Z6871,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4214 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z5315,Z1358,Z1358⟩,⟨Z2210,Z6130,Z2210,Z2210⟩,⟨(R u121 Z3026 121),(R (R Z7094 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4481,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u78 Z1545 78),(R Z5481 u48 48),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2353,Z6366,Z2353,Z2353⟩,⟨Z3382,Z7358,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,(R (R Z7611 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),Z4698,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,(R (R Z5770 u48 48) u106 106),Z1871,Z1871⟩,⟨(R u116 Z2707 116),(R (R Z6670 u64 64) u128 128),(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u65 Z219 65),Z3858,Z7791,(R u65 Z219 65)⟩,⟨(R Z1207 u32 32),(R Z5180 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2056 u48 48),(R (R Z5849 u48 48) u63 63),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2859,(R Z6935 u80 80),Z2859,Z2859⟩⟩,⟨⟨(R Z490 u106 106),(R Z4250 u63 63),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1391,(R Z5370 u103 103),Z1391,Z1391⟩,⟨Z2233,Z6188,Z2233,Z2233⟩,⟨(R u116 Z3086 116),Z7142,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4541 u103 103),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u96 Z1637 96),(R Z5505 u63 63),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2401,Z6424,Z2401,Z2401⟩,⟨Z3430,(R Z7416 u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3722,Z7662,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4730 u63 63),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1939,(R Z5789 u48 48),Z1939,Z1939⟩,⟨(R u53 Z2732 53),Z6725,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3914,(R (R Z7836 u64 64) u128 128),(R Z306 u15 15)⟩,⟨(R u121 Z1276 121),(R Z5251 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),(R Z5870 u63 63),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2927 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4294,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1421 96),(R Z5396 u63 63),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2268 u48 48),Z6266,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R (R Z3183 u58 58) u61 61),(R Z7198 u80 80),(R (R Z3183 u58 58) u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨Z833,(R Z4572 u106 106),Z833,Z833⟩,⟨(R u65 Z1703 65),(R Z5680 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2481,(R (R Z6490 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3501,(R Z7462 u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3763,Z7712,(R u4 Z157 4)⟩,⟨Z1102,(R Z5100 u86 86),Z1102,Z1102⟩,⟨Z1968,Z5809,Z1968,Z1968⟩,⟨(R u117 Z2751 117),(R Z6789 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4170 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1326,(R Z5285 u48 48),Z1326,Z1326⟩,⟨Z2154,(R (R Z6028 u64 64) u128 128),Z2154,Z2154⟩,⟨(R u121 Z2943 121),Z7057,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u29 Z618 29),Z4336,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u29 Z1453 29),(R Z5417 u63 63),(R u29 Z1453 29),(R u29 Z1453 29)⟩,⟨Z2302,(R Z6326 u80 80),Z2302,Z2302⟩,⟨Z3335,(R (R Z7277 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z899,(R Z4617 u63 63),Z899,Z899⟩,⟨(R Z1764 u106 106),(R (R Z5711 u103 103) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6538,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3570,Z7506,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R (R Z7565 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z964,(R (R Z4671 u48 48) u63 63),Z964,Z964⟩,⟨(R u4 Z1833 4),(R (R Z5752 u63 63) u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2665,(R (R Z6628 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z180 1),Z3827,Z7759,(R u1 Z180 1)⟩,⟨Z1175,(R Z5161 u86 86),Z1175,Z1175⟩,⟨Z2031,(R Z5837 u63 63),Z2031,Z2031⟩,⟨(R u53 Z2807 53),(R (R Z6880 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4221,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1367,Z5324,Z1367,Z1367⟩,⟨Z2216,Z6146,Z2216,Z2216⟩,⟨(R u121 Z3036 121),Z7112,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4501,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u96 Z1584 96),(R Z5489 u48 48),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6374,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3390,(R (R Z7387 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R (R Z7622 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R Z4706 u63 63),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1903 117),(R Z5774 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 Z2714 116),(R (R Z6685 u64 64) u128 128),(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R Z250 u14 14),Z3862,(R (R Z7802 u64 64) u128 128),(R Z250 u14 14)⟩,⟨(R u96 Z1217 96),(R (R Z5189 u63 63) u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2071,Z5854,Z2071,Z2071⟩,⟨(R Z2883 u64 64),Z6952,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z517,(R Z4270 u103 103),Z517,Z517⟩,⟨Z1396,(R (R Z5375 u48 48) u106 106),Z1396,Z1396⟩,⟨Z2237,Z6208,Z2237,Z2237⟩,⟨(R u116 Z3093 116),Z7154,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R (R Z4551 u63 63) u103 103),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z5659 u103 103),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R (R (R Z2426 u15 15) u48 48) u63 63),Z6440,(R (R (R Z2426 u15 15) u48 48) u63 63),(R (R (R Z2426 u15 15) u48 48) u63 63)⟩,⟨Z3469,(R Z7428 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3729,Z7674,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1081,(R (R Z5066 u48 48) u86 86),Z1081,Z1081⟩,⟨Z1945,Z5794,Z1945,Z1945⟩,⟨(R u117 Z2738 117),Z6734,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4122 u86 86),Z7843,(R Z330 u103 103)⟩,⟨Z1299,(R (R Z5267 u63 63) u103 103),Z1299,Z1299⟩,⟨(R u121 Z2123 121),Z5974,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2931 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4306,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1425 96),(R Z5400 u48 48),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2276,Z6278,Z2276,Z2276⟩,⟨(R Z3207 u128 128),Z7221,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4581 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,(R Z5687 u48 48),Z1723,Z1723⟩,⟨(R Z2501 u128 128),Z6506,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3530,(R (R (R Z7473 u64 64) u80 80) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3780,Z7720,(R u68 Z161 68)⟩,⟨Z1137,(R (R Z5131 u48 48) u86 86),Z1137,Z1137⟩,⟨Z1973,(R Z5813 u63 63),Z1973,Z1973⟩,⟨(R u53 Z2755 53),Z6808,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4182 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1335,(R Z5294 u48 48),Z1335,Z1335⟩,⟨(R Z2161 u58 58),Z6052,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z2974 121),(R Z7070 u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4346,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R (R u29 Z1469 29) u61 61),(R (R Z5457 u48 48) u103 103),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R Z2319 u61 61),(R Z6334 u80 80),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3351,(R (R Z7289 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R Z915 u86 86),(R Z4624 u48 48),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1771,(R (R Z5724 u63 63) u103 103),Z1771,Z1771⟩,⟨(R (R Z2581 u52 52) u58 58),Z6550,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3581,Z7516,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R (R Z7587 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z969,Z4676,Z969,Z969⟩,⟨(R u68 Z1853 68),(R (R Z5760 u63 63) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u116 Z2696 116),Z6642,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u65 Z202 65),Z3832,(R (R Z7767 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1179,(R (R Z5171 u63 63) u86 86),Z1179,Z1179⟩,⟨Z2040,(R Z5841 u48 48),Z2040,Z2040⟩,⟨(R u53 Z2819 53),Z6898,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z440,Z4230,Z440,Z440⟩,⟨Z1375,Z5355,Z1375,Z1375⟩,⟨Z2222,Z6158,Z2222,Z2222⟩,⟨(R u121 Z3040 121),Z7123,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4511 u63 63),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u96 Z1588 96),(R (R Z5493 u48 48) u63 63),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2382,Z6390,Z2382,Z2382⟩,⟨Z3417,(R Z7399 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3708,(R (R Z7631 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R Z4717 u63 63),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u117 Z1917 117),(R (R Z5778 u63 63) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u116 Z2718 116),(R (R Z6697 u64 64) u128 128),(R u116 Z2718 116),(R u116 Z2718 116)⟩⟩,⟨⟨(R u78 Z256 78),Z3874,Z7812,(R u78 Z256 78)⟩,⟨Z1235,Z5196,Z1235,Z1235⟩,⟨(R Z2077 u103 103),(R Z5859 u63 63),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u116 Z2897 116),Z6967,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u79 Z526 79),Z4279,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1404,Z5382,Z1404,Z1404⟩,⟨Z2241,Z6222,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7162 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4557 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1659,(R Z5668 u106 106),Z1659,Z1659⟩,⟨Z2433,Z6450,Z2433,Z2433⟩,⟨Z3473,(R Z7438 u80 80),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3737,(R (R Z7686 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1090,(R Z5080 u86 86),Z1090,Z1090⟩,⟨Z1951,(R Z5798 u48 48),Z1951,Z1951⟩,⟨(R u117 Z2742 117),Z6758,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4142 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1310 u58 58),(R Z5273 u106 106),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R Z2131 u106 106),Z5990,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2935 121),Z7023,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4312 u63 63),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1430,Z5406,Z1430,Z1430⟩,⟨(R Z2289 u106 106),(R Z6294 u80 80),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3259 u128 128),Z7244,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z865,(R (R Z4587 u63 63) u106 106),Z865,Z865⟩,⟨Z1734,(R Z5691 u48 48),Z1734,Z1734⟩,⟨(R (R Z2505 u80 80) u128 128),Z6517,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3540,(R Z7483 u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3786,(R (R Z7729 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1156,(R (R Z5137 u63 63) u86 86),Z1156,Z1156⟩,⟨Z1978,(R Z5818 u48 48),Z1978,Z1978⟩,⟨(R u53 Z2759 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4188 u63 63) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1339,Z5300,Z1339,Z1339⟩,⟨Z2193,Z6078,Z2193,Z2193⟩,⟨(R u121 Z2981 121),(R Z7077 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4361,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1500,(R (R Z5466 u48 48) u106 106),Z1500,Z1500⟩,⟨Z2325,(R (R (R Z6345 u64 64) u80 80) u128 128),Z2325,Z2325⟩,⟨Z3357,(R (R Z7319 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z922,Z4641,Z922,Z922⟩,⟨Z1799,(R (R Z5733 u48 48) u103 103),Z1799,Z1799⟩,⟨(R u116 Z2600 116),Z6558,(R u116 Z2600 116),(R u116 Z2600 116)⟩,⟨Z3586,(R (R Z7530 u64 64) u128 128),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,Z7548,(R u1 Z8 1)⟩,⟨Z941,(R Z4653 u48 48),Z941,Z941⟩,⟨(R Z1816 u103 103),(R Z5740 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2613,Z6581,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z170 68),Z3803,Z7745,(R u68 Z170 68)⟩,⟨Z1163,(R (R (R Z5150 u48 48) u86 86) u106 106),Z1163,Z1163⟩,⟨Z1990,Z5825,Z1990,Z1990⟩,⟨(R u117 Z2780 117),Z6860,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4209 u103 103),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1346,(R Z5309 u63 63),Z1346,Z1346⟩,⟨Z2202,Z6114,Z2202,Z2202⟩,⟨(R u57 Z3013 57),Z7087,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4368 u63 63),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5477,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2346,Z6358,Z2346,Z2346⟩,⟨Z3376,Z7347,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3675,Z7599,(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R Z4689 u63 63),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1862 68),(R (R Z5767 u63 63) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u116 Z2704 116),Z6657,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u65 Z213 65),Z3840,Z7787,(R u65 Z213 65)⟩,⟨Z1189,(R (R Z5176 u48 48) u86 86),Z1189,Z1189⟩,⟨Z2053,(R (R Z5846 u48 48) u63 63),Z2053,Z2053⟩,⟨(R u117 Z2843 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z466 u14 14),Z4245,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1388,Z5361,Z1388,Z1388⟩,⟨Z2228,Z6178,Z2228,Z2228⟩,⟨(R (R Z3075 u58 58) u64 64),Z7137,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4528 u48 48) u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u79 Z1599 79),(R Z5502 u63 63),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u78 Z2390 78),Z6410,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3425,(R Z7408 u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z88,Z3718,(R (R Z7651 u64 64) u128 128),Z88⟩,⟨(R u53 (R u29 Z1032 29) 53),(R Z4725 u63 63),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨Z1933,(R (R Z5785 u63 63) u106 106),Z1933,Z1933⟩,⟨(R u53 Z2726 53),(R (R Z6708 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3879,Z7827,(R Z302 u15 15)⟩,⟨(R u121 Z1265 121),Z5213,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2082,(R Z5865 u63 63),Z2082,Z2082⟩,⟨(R u57 Z2920 57),Z6985,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,Z4290,Z546,Z546⟩,⟨Z1418,(R Z5390 u48 48),Z1418,Z1418⟩,⟨Z2258,Z6246,Z2258,Z2258⟩,⟨(R (R (R Z3180 u58 58) u61 61) u64 64),Z7184,(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z4566 u106 106),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u65 Z1694 65),Z5676,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u79 Z2443 79),Z6474,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3493,(R Z7449 u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3750,Z7701,(R u4 Z153 4)⟩,⟨Z1099,(R Z5093 u86 86),Z1099,Z1099⟩,⟨Z1963,Z5805,Z1963,Z1963⟩,⟨(R u117 Z2748 117),(R Z6781 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4166 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1319,Z5281,Z1319,Z1319⟩,⟨Z2147,Z6018,Z2147,Z2147⟩,⟨(R u121 Z2940 121),(R Z7038 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4330 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1439 96),(R Z5414 u63 63),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2294 u106 106),(R Z6310 u80 80),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3319,(R (R Z7264 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z885,(R Z4596 u48 48),Z885,Z885⟩,⟨Z1761,(R Z5706 u63 63),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6530 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3566,Z7494,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,(R (R Z7556 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z956,(R Z4668 u48 48),Z956,Z956⟩,⟨(R u4 Z1825 4),(R Z5747 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2648 116),(R (R Z6600 u64 64) u128 128),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u68 Z174 68),Z3809,(R (R Z7753 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1169,(R (R Z5158 u48 48) u86 86),Z1169,Z1169⟩,⟨Z2001,(R Z5831 u63 63),Z2001,Z2001⟩,⟨(R u117 Z2785 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4216 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1363,Z5319,Z1363,Z1363⟩,⟨Z2212,Z6134,Z2212,Z2212⟩,⟨(R u121 Z3027 121),Z7097,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4488 u48 48),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1553,Z5484,Z1553,Z1553⟩,⟨Z2354,Z6368,Z2354,Z2354⟩,⟨Z3384,(R (R Z7361 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,Z7614,(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),Z4701,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),(R (R Z5771 u48 48) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u116 Z2709 116),(R (R Z6672 u64 64) u128 128),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z225,Z3859,(R (R Z7793 u64 64) u128 128),Z225⟩,⟨(R Z1208 u32 32),(R Z5181 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2067,(R Z5850 u48 48),Z2067,Z2067⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z6940 u80 80),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z493,(R Z4252 u63 63),Z493,Z493⟩,⟨Z1392,(R Z5371 u103 103),Z1392,Z1392⟩,⟨Z2234,Z6190,Z2234,Z2234⟩,⟨(R u116 Z3087 116),(R (R Z7144 u64 64) u128 128),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4548 u103 103),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u96 Z1643 96),(R Z5507 u63 63),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2412,Z6426,Z2412,Z2412⟩,⟨Z3441,(R Z7419 u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3725,(R (R Z7666 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4731 u63 63),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1940,Z5791,Z1940,Z1940⟩,⟨(R u53 Z2735 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z309 79),(R Z3934 u106 106),Z7837,(R u79 Z309 79)⟩,⟨(R u121 Z1277 121),(R Z5257 u63 63),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),(R Z5871 u63 63),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),Z6997,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4296,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1422,(R Z5397 u48 48),Z1422,Z1422⟩,⟨Z2273,Z6270,Z2273,Z2273⟩,⟨(R (R Z3184 u58 58) u64 64),(R (R (R Z7201 u64 64) u80 80) u128 128),(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4573 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z5684,Z1706,Z1706⟩,⟨Z2482,(R (R Z6492 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3503,(R Z7463 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3775,Z7714,(R u4 Z158 4)⟩,⟨Z1129,(R (R Z5101 u63 63) u86 86),Z1129,Z1129⟩,⟨Z1969,(R Z5810 u63 63),Z1969,Z1969⟩,⟨(R u117 Z2752 117),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4172 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1328,(R Z5291 u63 63),Z1328,Z1328⟩,⟨(R Z2157 u58 58),Z6036,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z2944 121),Z7062,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u29 Z619 29),Z4337,(R u29 Z619 29),(R u29 Z619 29)⟩,⟨(R u29 Z1455 29),(R Z5447 u48 48),(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨Z2313,(R Z6329 u80 80),Z2313,Z2313⟩,⟨Z3337,Z7279,Z3337,Z3337⟩⟩,⟨⟨(R Z911 u86 86),(R Z4618 u63 63),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1765,(R (R Z5713 u103 103) u106 106),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6542,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3575,Z7508,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,Z7574,(R u1 Z18 1)⟩,⟨Z966,(R (R Z4672 u48 48) u63 63),Z966,Z966⟩,⟨(R u4 Z1836 4),(R Z5753 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u116 Z2693 116),Z6630,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u1 Z181 1),Z3828,(R (R Z7762 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1176,(R (R Z5164 u63 63) u86 86),Z1176,Z1176⟩,⟨Z2033,(R Z5838 u48 48),Z2033,Z2033⟩,⟨(R u53 Z2809 53),(R Z6886 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4224,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,Z5325,Z1369,Z1369⟩,⟨Z2217,Z6149,Z2217,Z2217⟩,⟨(R u121 Z3037 121),(R (R Z7117 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4506,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z5490 u48 48),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2376,Z6378,Z2376,Z2376⟩,⟨Z3412,(R (R Z7391 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3692,(R (R Z7626 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4708 u63 63),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1905 117),(R Z5775 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u116 Z2715 116),(R (R Z6686 u64 64) u128 128),(R u116 Z2715 116),(R u116 Z2715 116)⟩⟩,⟨⟨Z251,Z3866,Z7805,Z251⟩,⟨(R u96 Z1226 96),(R Z5190 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2072,Z5855,Z2072,Z2072⟩,⟨(R u116 Z2891 116),Z6956,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4272 u103 103),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1397,(R Z5378 u106 106),Z1397,Z1397⟩,⟨Z2238,Z6210,Z2238,Z2238⟩,⟨Z3094,(R (R Z7157 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R (R Z4552 u63 63) u103 103),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R Z5662 u63 63) u103 103),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2428,(R (R Z6445 u64 64) u128 128),Z2428,Z2428⟩,⟨Z3470,(R Z7430 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3732,(R (R Z7677 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1084,(R (R Z5072 u63 63) u86 86),Z1084,Z1084⟩,⟨Z1947,(R Z5795 u63 63),Z1947,Z1947⟩,⟨(R u117 Z2739 117),Z6740,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z334,(R Z4124 u86 86),(R (R Z7845 u64 64) u128 128),Z334⟩,⟨Z1300,(R Z5269 u106 106),Z1300,Z1300⟩,⟨(R u121 Z2125 121),Z5978,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4309 u63 63),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1426 96),(R Z5401 u48 48),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2278,(R (R Z6289 u64 64) u128 128),Z2278,Z2278⟩,⟨(R Z3208 u128 128),(R (R Z7226 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4582 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,(R Z5688 u48 48),Z1724,Z1724⟩,⟨(R Z2502 u80 80),Z6508,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3531,(R Z7475 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3782,(R (R Z7722 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1146,(R Z5134 u86 86),Z1146,Z1146⟩,⟨Z1974,(R Z5815 u63 63),Z1974,Z1974⟩,⟨(R u53 Z2756 53),(R (R Z6817 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4185 u63 63) u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1336,(R Z5295 u48 48),Z1336,Z1336⟩,⟨(R Z2162 u58 58),Z6062,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z2976 121),(R Z7071 u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4350,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R (R u29 Z1470 29) u61 61),(R Z5460 u103 103),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨(R Z2320 u61 61),(R Z6337 u80 80),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3352,(R Z7296 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z916 u86 86),Z4629,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1782,(R (R Z5725 u48 48) u103 103),Z1782,Z1782⟩,⟨(R (R Z2582 u52 52) u58 58),Z6553,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3582,Z7518,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,Z7589,(R u65 Z23 65)⟩,⟨Z970,Z4681,Z970,Z970⟩,⟨(R u116 (R u68 Z1854 68) 116),(R (R Z5761 u48 48) u106 106),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2697 116),(R (R Z6650 u64 64) u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u65 Z206 65),Z3833,Z7771,(R u65 Z206 65)⟩,⟨Z1180,(R (R Z5172 u48 48) u86 86),Z1180,Z1180⟩,⟨Z2042,(R (R Z5842 u48 48) u63 63),Z2042,Z2042⟩,⟨(R u53 Z2822 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z450,Z4234,Z450,Z450⟩,⟨Z1381,(R Z5356 u48 48),Z1381,Z1381⟩,⟨Z2223,Z6160,Z2223,Z2223⟩,⟨(R u121 Z3041 121),Z7124,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4512 u63 63),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5496,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u78 Z2383 78),(R (R Z6398 u64 64) u128 128),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3418,(R Z7400 u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3710,Z7637,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R Z4718 u63 63),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1924,(R Z5779 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2721 53),(R (R Z6698 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3875,(R (R Z7814 u64 64) u128 128),(R u78 Z263 78)⟩,⟨(R u57 Z1239 57),Z5199,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2078 u103 103),Z5860,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u116 Z2898 116),(R (R Z6970 u64 64) u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z529,Z4280,Z529,Z529⟩,⟨Z1409,(R Z5383 u48 48),Z1409,Z1409⟩,⟨Z2242,Z6224,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7167,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4561 u48 48) u106 106),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u1 Z1663 1),(R Z5669 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u79 Z2434 79),Z6454,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3475,(R Z7439 u80 80),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3738,Z7693,(R u4 Z149 4)⟩,⟨Z1093,(R (R Z5081 u48 48) u86 86),Z1093,Z1093⟩,⟨Z1954,(R Z5799 u48 48),Z1954,Z1954⟩,⟨(R u117 Z2743 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4149 u86 86) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1311 u58 58),(R (R Z5276 u63 63) u106 106),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2137,Z6000,Z2137,Z2137⟩,⟨(R u121 Z2936 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4322,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1431 96),(R Z5407 u63 63),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2290 u106 106),(R Z6298 u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3260 u128 128),(R (R Z7247 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z869,(R (R Z4588 u63 63) u106 106),Z869,Z869⟩,⟨Z1735,(R (R Z5692 u48 48) u63 63),Z1735,Z1735⟩,⟨(R (R Z2506 u80 80) u128 128),Z6518,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3543,(R (R (R Z7485 u64 64) u80 80) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3787,(R (R Z7731 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1157,(R (R Z5139 u86 86) u103 103),Z1157,Z1157⟩,⟨Z1982,(R Z5819 u48 48),Z1982,Z1982⟩,⟨(R u53 Z2760 53),Z6836,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4190,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1340,(R Z5302 u63 63),Z1340,Z1340⟩,⟨Z2194,Z6092,Z2194,Z2194⟩,⟨Z2999,(R Z7078 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z683 78),Z4362,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u29 Z1505 29),(R Z5467 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2336,(R (R (R Z6346 u64 64) u80 80) u128 128),Z2336,Z2336⟩,⟨Z3359,Z7328,Z3359,Z3359⟩⟩,⟨⟨Z926,(R Z4645 u63 63),Z926,Z926⟩,⟨Z1805,(R (R Z5734 u48 48) u103 103),Z1805,Z1805⟩,⟨(R u116 Z2601 116),(R (R Z6565 u64 64) u128 128),(R u116 Z2601 116),(R u116 Z2601 116)⟩,⟨Z3589,Z7535,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35829 ok35829)
