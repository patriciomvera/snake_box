import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s32266 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3391835) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 1035940071327039564) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 666609714691473420) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 990874387568099350) (lf 1958125) (lf 1958125))) (node (node (lf 13624270987) (lf 126452763508782) (lf 13624270987) (lf 13624270987)) (node (lf 91277957880799342247591950) (lf 126458467762266) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12544308438262509764628) (lf 8191345237617185357836) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 974899) (lf 8191147090228696973344) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 17046683653) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 1130524462279262222) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15034196186) (lf 999877188910514190) (lf 15034196186) (lf 15034196186)) (node (lf 1007675) (lf 8117450194722365145136) (lf 1007675) (lf 1007675))) (node (node (lf 2214780943) (lf 12080234548) (lf 2214780943) (lf 2214780943)) (node (lf 97926681115943859833552900) (lf 124805710282790) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307766132901) (lf 792714902304587796) (lf 130307766132901) (lf 130307766132901)) (lf 3506479))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 9372062994310682837068) (lf 11342766245) (lf 11342766245)) (node (lf 44535523106831) (lf 6493947545257412608012) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194661) (lf 6493974574551758274586) (lf 7584194661) (lf 7584194661))) (node (node (lf 5301739535) (lf 12214919222) (lf 5301739535) (lf 5301739535)) (node (lf 1080961228892078224) (lf 131956697071716) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609976631447) (lf 6493929531958414721038) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056371) (lf 8560226086891635212320) (lf 2056371) (lf 2056371))) (node (node (lf 3825475609) (lf 119858310889516) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124557991190806554) (lf 1022439171136667668) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376087639) (lf 8117504219226196017166) (lf 6376087639) (lf 6376087639)) (node (lf 8523817057) (lf 999907975236206648) (lf 8523817057) (lf 8523817057))) (node (node (lf 10551816850932691550222) (lf 9372026952319524274228) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 127008023044291) (lf 1130525564072607792) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777095) (lf 1044916484390223892) (lf 131407277777095) (lf 131407277777095)) (lf 3277113))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 12550758539) (lf 16107044942) (lf 12550758539) (lf 12550758539)) (node (lf 101553310987325458780586000) (lf 6125057699778824273932) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584210991) (lf 7010555466210603302938) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 117656804573268) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 1022405085738827788) (lf 12550824099) (lf 12550824099)) (node (lf 52233044189211) (lf 7674539167076483022862) (lf 52233044189211) (lf 52233044189211)) (node (lf 2023543) (lf 855774093315112996) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868939) (lf 13690830894) (lf 120409073868939) (lf 120409073868939)) (node (lf 69823216705591) (lf 137999044542490) (lf 69823216705591) (lf 69823216705591)) (node (lf 139652943790294) (lf 8191029990041315360788) (lf 139652943790294) (lf 139652943790294)) (node (lf 3293449) (lf 8191291221909447508030) (lf 3293449) (lf 3293449))) (node (node (lf 12013838499) (lf 125356540198966) (lf 12013838499) (lf 12013838499)) (node (lf 1646791) (lf 122052435230780) (lf 1646791) (lf 1646791)) (node (lf 108807751456828358694338600) (lf 8117261029244364079126) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162439))) (node (node (node (lf 1253521) (lf 3473791) (lf 1253521) (lf 1253521)) (node (lf 130304007577765) (lf 16107044948) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 882782497342423052) (lf 5839167571) (lf 5839167571)) (node (lf 7583965233) (lf 8117504225823265783834) (lf 7583965233) (lf 7583965233))) (node (node (lf 10403094675) (lf 15301640197) (lf 10403094675) (lf 10403094675)) (node (lf 134152566636692) (lf 1130491476929937422) (lf 134152566636692) (lf 134152566636692)) (node (lf 9224371956933029609626) (lf 738668408241160206) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114783959) (lf 999890383050080294) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214764557) (lf 15435874350) (lf 2214764557) (lf 2214764557)) (node (lf 1556640) (lf 1022424878290599968) (lf 1556640) (lf 1556640)) (node (lf 123709890896033) (lf 7674566191972782178324) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260709) (lf 8560289170271767347292) (lf 3260709) (lf 3260709))) (node (node (lf 125905692598437) (lf 8855419042361449857082) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698520779) (lf 5534662810227242549260) (lf 14698520779) (lf 14698520779)) (node (lf 9150666052579048063176) (lf 747680005273993238) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539279)))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1335429) (lf 1335429)) (node (lf 1035927981128999046) (lf 117661435084876) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 121510062301325) (lf 8191020978444014092300) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941675) (lf 8191210135125922136086) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 1089582) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 9372063002007264231514) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672278) (lf 5903624714399380570126) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 679987) (lf 855771894291857440) (lf 679987) (lf 679987))) (node (node (lf 84023517546404981246148614) (lf 11543101484) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107989974220062870) (lf 1044913187130769422) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826911) (lf 999877188910546958) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 8191345257408394657840) (lf 2089087) (lf 2089087))) (node (node (lf 6375612431) (lf 117659824472116) (lf 6375612431) (lf 6375612431)) (node (lf 8412634141899923931268) (lf 1130507971215212582) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134706081079461) (lf 8560081965106489327636) (lf 134706081079461) (lf 134706081079461)) (lf 3309873))) (node (node (node (lf 303109) (lf 3178857) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 688206) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644900102929465414) (lf 8117261023746805940236) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315693613) (lf 7231844337501482516506) (lf 7315693613) (lf 7315693613))) (node (node (lf 79174434898054) (lf 13691314252) (lf 79174434898054) (lf 79174434898054)) (node (lf 3959873587) (lf 131956831289446) (lf 3959873587) (lf 3959873587)) (node (lf 15101255833) (lf 7231799294908138962958) (lf 15101255833) (lf 15101255833)) (node (lf 9224480056518695862450) (lf 747687702123823140) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780629) (lf 9371981911925203976236) (lf 10805780629) (lf 10805780629)) (node (lf 1126004372998078618) (lf 1022408384944848918) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364418639) (lf 8560280120191559106574) (lf 69825364418639) (lf 69825364418639)) (node (lf 1729451534196801632) (lf 936853181466918972) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 10551960982613441822734) (lf 918834384776822838) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1035945575462789254) (lf 16844816440) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8781695141208057757862) (lf 8191246162823429537812) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391803))) (node (node (node (lf 598033) (lf 3506547) (lf 598033) (lf 598033)) (node (lf 33538393350181) (lf 1080981565829988436) (lf 33538393350181) (lf 33538393350181)) (node (lf 132506252353741) (lf 7674584201973245181964) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735119) (lf 8560081968405024210970) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715085) (lf 1008923973335646294) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286613) (lf 1130500272888872972) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584816600607743361050) (lf 6125039686479826386958) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147447) (lf 1044925280483246116) (lf 8121147447) (lf 8121147447))) (node (node (lf 119859250946186) (lf 131948912164910) (lf 119859250946186) (lf 119859250946186)) (node (lf 4228309039) (lf 990876587061379098) (lf 4228309039) (lf 4228309039)) (node (lf 6510321745) (lf 693635710502256660) (lf 6510321745) (lf 6510321745)) (node (lf 3227927) (lf 8191246189211708604484) (lf 3227927) (lf 3227927))) (node (node (lf 1351717) (lf 9372062982216054931510) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 1130525565012131902) (lf 15638012101) (lf 15638012101)) (node (lf 128108608659625) (lf 720658407509721110) (lf 128108608659625) (lf 128108608659625)) (lf 3342663))) (node (node (node (lf 1646745) (lf 3211649) (lf 1646745) (lf 1646745)) (node (lf 1062946280693907620) (lf 8855419057754612645974) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107619411) (lf 882782497342455820) (lf 6107619411) (lf 6107619411)) (node (lf 132507057856689) (lf 8560280126788628873242) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013723795) (lf 1144039658604183652) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 1022413881966198798) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555817045) (lf 747675607495917582) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577650871) (lf 8117504232420335550502) (lf 16577650871) (lf 16577650871))) (node (node (lf 6241394701) (lf 17046683694) (lf 6241394701) (lf 6241394701)) (node (lf 4765294659) (lf 1130525562998865952) (lf 4765294659) (lf 4765294659)) (node (lf 843875) (lf 6125057704176870785044) (lf 843875) (lf 843875)) (lf 3260711)) (node (node (lf 8412490009117514285188) (lf 125356808634426) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679437) (lf 639588116927201292) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 8560036930209727168534) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375445)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 8855464088253328293964) (lf 3288670247) (lf 3288670247)) (node (lf 130306960629901) (lf 6493929530858903093260) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958059) (lf 8191246163922941165590) (lf 1958059) (lf 1958059))) (node (node (lf 112711552835723) (lf 12080685108) (lf 112711552835723) (lf 112711552835723)) (node (lf 11216124826914795094032) (lf 125359358771296) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134471) (lf 666610814203101198) (lf 14430134471) (lf 14430134471)) (node (lf 2007267) (lf 1044923081459990560) (lf 2007267) (lf 2007267))) (node (node (lf 963853893275631750) (lf 9371756731943835041836) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94300641405253634983526424) (lf 1022408384810631188) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332690001999) (lf 8191210130727875624974) (lf 53332690001999) (lf 53332690001999)) (node (lf 140204310257855) (lf 114354578489400) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375563287) (lf 123157382692916) (lf 6375563287) (lf 6375563287)) (node (lf 1630279) (lf 1130525563401519142) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 990873288056438804) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3506485))) (node (node (node (lf 1351813) (lf 3391851) (lf 1351813) (lf 1351813)) (node (lf 3154485291) (lf 14630469710) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644899552838074382) (lf 720652909951582220) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177901) (lf 8191075029336124031002) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731791) (lf 123154362794062) (lf 2214731791) (lf 2214731791)) (node (lf 3959840787) (lf 136355548954736) (lf 3959840787) (lf 3959840787)) (node (lf 16711950489) (lf 8191029986742780477454) (lf 16711950489) (lf 16711950489)) (node (lf 8121131061) (lf 792723698397610020) (lf 8121131061) (lf 8121131061))) (node (node (lf 221203) (lf 819754091852234798) (lf 221203) (lf 221203)) (node (lf 33539064504365) (lf 1022438071759241238) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025195735) (lf 6051207677487115059220) (lf 123710025195735) (lf 123710025195735)) (node (lf 3449251) (lf 990899676335603772) (lf 3449251) (lf 3449251))) (node (node (lf 794657) (lf 1008906378532257846) (lf 794657) (lf 794657)) (node (lf 5436416071) (lf 107758783856700) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243941) (lf 8191345242015231868948) (lf 62129454243941) (lf 62129454243941)) (lf 3522875))) (node (node (node (lf 1187975) (lf 3449251) (lf 1187975) (lf 1187975)) (node (lf 33538124849165) (lf 1026943867054456916) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353681) (lf 792710504258076684) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114734831) (lf 936833390257602586) (lf 17114734831) (lf 17114734831))) (node (node (lf 14027071633) (lf 1144031962157006934) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593337364) (lf 1022431474018287628) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610379350171) (lf 7010483402019495477262) (lf 122610379350171) (lf 122610379350171)) (node (lf 7986798679) (lf 8117360117232259432486) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093911067) (lf 14362001454) (lf 4093911067) (lf 4093911067)) (node (lf 12819325111) (lf 1130525562596212762) (lf 12819325111) (lf 12819325111)) (node (lf 12986944728738600452128) (lf 8191048004439824875540) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408159) (lf 8560280149878373056580) (lf 3408159) (lf 3408159))) (node (node (lf 88255274378863047984037892) (lf 9371864826031473524794) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 1022438074980466758) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 7305631311597431685142) (lf 136904835915977) (lf 136904835915977)) (lf 3440973))) (node (node (node (lf 1812045835) (lf 1089543) (lf 1812045835) (lf 1812045835)) (node (lf 1062946280693858444) (lf 126458199326806) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 999876089398919180) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919587504) (lf 738678303845810208) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1220629) (lf 16107044869) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 1022424877082640398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869909) (lf 7674638246268285353998) (lf 6241869909) (lf 6241869909)) (node (lf 8121032761) (lf 96761050234928) (lf 8121032761) (lf 8121032761))) (node (node (lf 6241624085) (lf 7896044232040197341236) (lf 6241624085) (lf 6241624085)) (node (lf 13624729795) (lf 124805576065060) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 7305649324896429572116) (lf 1892579) (lf 1892579)) (lf 3440941)) (node (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (node (lf 51132727140365) (lf 8117206980551277395980) (lf 51132727140365) (lf 51132727140365)) (node (lf 909411) (lf 8117360108436166410262) (lf 909411) (lf 909411)) (lf 3490133)))) (node (node (node (node (lf 1597579) (lf 3457381) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 9150621000632472748108) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898132620) (lf 7674521151578461880332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056363) (lf 8560226081394077073430) (lf 2056363) (lf 2056363))) (node (node (lf 918828891447050372) (lf 1080963975187660854) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16174686381) (lf 136354475212896) (lf 16174686381) (lf 16174686381)) (node (lf 14967038103) (lf 8191020979543525720078) (lf 14967038103) (lf 14967038103)) (node (lf 2023651) (lf 8560145022098342395936) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 112161729380396) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 124804502355988) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510338127) (lf 8191237152325639897102) (lf 6510338127) (lf 6510338127)) (node (lf 1148555360443547838) (lf 936853181466918968) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 4228046863) (lf 9371972909123995729972) (lf 4228046863) (lf 4228046863)) (node (lf 98531217785703672605851654) (lf 1130511270421233712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798918) (lf 882786895388966932) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506487))) (node (node (node (lf 188423) (lf 3539307) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 1035953265466703950) (lf 11611234467) (lf 11611234467)) (node (lf 44535523155985) (lf 7674566187574735667212) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 747682204565684250) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 1089614) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 1022395190134030348) (lf 12148170899) (lf 12148170899)) (node (lf 136353804779672) (lf 6493947546356924235790) (lf 136353804779672) (lf 136353804779672)) (node (lf 16712114405) (lf 90163980468260) (lf 16712114405) (lf 16712114405))) (node (node (lf 3959644171) (lf 12214255662) (lf 3959644171) (lf 3959644171)) (node (lf 1423171021246464044) (lf 1022405086678351898) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 123160269373654) (lf 7010438369321756573716) (lf 123160269373654) (lf 123160269373654)) (node (lf 3383707) (lf 1044949469739221052) (lf 3383707) (lf 3383707))) (node (node (lf 123156108083344) (lf 119858981978166) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047094345) (lf 114355853721660) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642341) (lf 693636810013884438) (lf 66528037642341) (lf 66528037642341)) (lf 3178821))) (node (node (node (lf 1187973) (lf 3359103) (lf 1187973) (lf 1187973)) (node (lf 97318390292645) (lf 15301640276) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898653840) (lf 8117360102938608271372) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7584194665) (lf 7674701303260138422298) (lf 7584194665) (lf 7584194665))) (node (node (lf 1543675923) (lf 1144034161180262490) (lf 1543675923) (lf 1543675923)) (node (lf 134152566751396) (lf 1022399588314824718) (lf 134152566751396) (lf 134152566751396)) (node (lf 122610245066907) (lf 8117288046444081840142) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712130791) (lf 990883183661088806) (lf 16712130791) (lf 16712130791))) (node (node (lf 6241345557) (lf 1144034160575987758) (lf 6241345557) (lf 6241345557)) (node (lf 139650796044470) (lf 87967574491168) (lf 139650796044470) (lf 139650796044470)) (node (lf 15101321377) (lf 6493974571253223391252) (lf 15101321377) (lf 15101321377)) (node (lf 3522847) (lf 8560280150977884684358) (lf 3522847) (lf 3522847))) (node (node (lf 99517413499043) (lf 1080966172667183162) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107553867) (lf 1022439175968505948) (lf 6107553867) (lf 6107553867)) (node (lf 132506789388457) (lf 8560009908611962896406) (lf 132506789388457) (lf 132506789388457)) (lf 3408207))) (node (node (node (lf 11476770955) (lf 112159112134702) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994319) (lf 139652339056726) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544308438262509879364) (lf 8191237151226128269324) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1085497268139327664) (lf 8560036935707285307424) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 83572884127876) (lf 16643981317) (lf 83572884127876) (lf 83572884127876)) (node (lf 100617327796375) (lf 936826794463068174) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321741) (lf 78069352562702) (lf 6510321741) (lf 6510321741)) (node (lf 136905708437736) (lf 990888681219260464) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 2214813719) (lf 112162266251316) (lf 2214813719) (lf 2214813719)) (node (lf 55531042054213) (lf 1022438072698765348) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 747678906030800916) (lf 57731139018789) (lf 57731139018789)) (lf 3359023)) (node (node (lf 88859811120682653817520134) (lf 1117004865827618892) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939107644646129676) (lf 5903624713299868942348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811083) (lf 936831191234314262) (lf 811083) (lf 811083)) (lf 3473751))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819747502366670982) (lf 1117004865827668044) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 121509793849485) (lf 7010429357724455305228) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941731) (lf 999881586957058070) (lf 1941731) (lf 1941731))) (node (node (lf 11476885643) (lf 126452897726510) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 131956025983066) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 8560280119092047478796) (lf 1761367) (lf 1761367)) (node (lf 1007699) (lf 8560081971703559094304) (lf 1007699) (lf 1007699))) (node (node (lf 3691192343) (lf 17046741118) (lf 3691192343) (lf 3691192343)) (node (lf 1107989974220161190) (lf 1022439170734014478) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123160135155916) (lf 855761998687207438) (lf 123160135155916) (lf 123160135155916)) (node (lf 2089211) (lf 8191237171017337569328) (lf 2089211) (lf 2089211))) (node (node (lf 4228128791) (lf 1144013269854961716) (lf 4228128791) (lf 4228128791)) (node (lf 125907571876035) (lf 91266109374502) (lf 125907571876035) (lf 125907571876035)) (node (lf 134705812644037) (lf 7010555462912068419604) (lf 134705812644037) (lf 134705812644037)) (lf 3522863))) (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (node (lf 11879653543) (lf 139651667968076) (lf 11879653543) (lf 11879653543)) (node (lf 52232238784527) (lf 693631312187310092) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584194637) (lf 720660606532976666) (lf 7584194637) (lf 7584194637))) (node (node (lf 5301985295) (lf 12483338298) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 136354743648356) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 675618013189423118) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859795) (lf 8191345248612301635616) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 123156845821996) (lf 10268893333) (lf 10268893333)) (node (lf 105015911276699) (lf 1044959918052671508) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451407) (lf 8191291195521168441358) (lf 69825364451407) (lf 69825364451407)) (node (lf 8523751521) (lf 990906273405468728) (lf 8523751521) (lf 8523751521))) (node (node (lf 10551960982613844508694) (lf 136351522422836) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 963880284776317062) (lf 1044959919931719728) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131407277777063) (lf 8117423157731438084116) (lf 131407277777063) (lf 131407277777063)) (lf 3309881))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 837764100167843978) (lf 1144046255204073550) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 101553901350691461298454544) (lf 6493992581253686394892) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523735143) (lf 7674638252865355120666) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 1089620) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 1022408384273760268) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961290) (lf 8117261024846317568014) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523817079) (lf 936838887815741476) (lf 8523817079) (lf 8523817079))) (node (node (lf 102264984453258) (lf 117653516173358) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228341807) (lf 855768598240018458) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 5903651739295679725588) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 8191345265104976052286) (lf 3326217) (lf 3326217))) (node (node (lf 11476983971) (lf 126456051843126) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 127550328954940) (lf 15638012103) (lf 15638012103)) (node (lf 108807751488355205487591464) (lf 8191048005539336503318) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3211591))) (node (node (node (lf 1384593) (lf 3506559) (lf 1384593) (lf 1384593)) (node (lf 130304007577741) (lf 16643981396) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 999876089398886412) (lf 6107603027) (lf 6107603027)) (node (lf 111225344864161882050265136) (lf 8191291202118238208026) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12013707411) (lf 15301910628) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1022407284896333838) (lf 1499191) (lf 1499191)) (node (lf 9224362949183415074970) (lf 7674584203072756809742) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114783927) (lf 1044926379994873894) (lf 17114783927) (lf 17114783927))) (node (node (lf 4093911061) (lf 16107044910) (lf 4093911061) (lf 4093911061)) (node (lf 12752126112) (lf 1022438072430329888) (lf 12752126112) (lf 12752126112)) (node (lf 15101206689) (lf 8117288049742616723476) (lf 15101206689) (lf 15101206689)) (lf 3309861)) (node (node (lf 125906229469349) (lf 119859250413626) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980235) (lf 5903597691702104670220) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063144) (lf 747680005542428694) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211601)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 119860458373196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323533) (lf 8559955859918876213260) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958115) (lf 7305793441184017317910) (lf 1958115) (lf 1958115))) (node (node (lf 5167751181) (lf 376839) (lf 5167751181) (lf 5167751181)) (node (lf 26941189365777) (lf 139652607492186) (lf 26941189365777) (lf 26941189365777)) (node (lf 12618104422856248573974) (lf 6051198666989325418510) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 111830139851395718072385586) (lf 936836688792485920) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118209782161559) (lf 6862999537914772619308) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 1022401787740766228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034767) (lf 1044913185855340558) (lf 53332690034767) (lf 53332690034767)) (node (lf 8523604031) (lf 8560280138883256778800) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375858209) (lf 9371909858729212428340) (lf 6375858209) (lf 6375858209)) (node (lf 1026930679425286276) (lf 1022431475763118118) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229124) (lf 81367887446036) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375413))) (node (node (node (lf 565253) (lf 3260777) (lf 565253) (lf 565253)) (node (lf 15637815465) (lf 1080981565829988430) (lf 15637815465) (lf 15637815465)) (node (lf 100949364581849158054887438) (lf 8191048000041778364428) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315497005) (lf 7305631313796454940698) (lf 7315497005) (lf 7315497005))) (node (node (lf 9664848006) (lf 1144026464464650316) (lf 9664848006) (lf 9664848006)) (node (lf 3691405347) (lf 136354877866086) (lf 3691405347) (lf 3691405347)) (node (lf 16711868617) (lf 7305586271203111387150) (lf 16711868617) (lf 16711868617)) (node (lf 2007157) (lf 7231871364596804927524) (lf 2007157) (lf 2007157))) (node (node (lf 1253525) (lf 131952938975276) (lf 1253525) (lf 1253525)) (node (lf 1126004372998013082) (lf 82470016352278) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6376054863) (lf 8560289127390813863950) (lf 6376054863) (lf 6376054863)) (node (lf 3162371) (lf 990896377800671292) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 112162400469046) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 124809334456376) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076843046387410583718) (lf 8117504222524730900500) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440955))) (node (node (node (lf 598057) (lf 3539315) (lf 598057) (lf 598057)) (node (lf 26941055082509) (lf 14362001492) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556881) (lf 8191093036038052151308) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735087) (lf 84666422329370) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 1080981567373705302) (lf 11879456909) (lf 11879456909)) (node (lf 31339638464533) (lf 76972458213388) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825607806998102042) (lf 6493974567954688507918) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523800679) (lf 8117423166527531106340) (lf 8523800679) (lf 8523800679))) (node (node (lf 981886983751221386) (lf 639022) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823216672815) (lf 1022438072027676698) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332555735073) (lf 7010456383720266088468) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293463) (lf 8191291225207982391364) (lf 3293463) (lf 3293463))) (node (node (lf 55528357404707) (lf 139650191573046) (lf 55528357404707) (lf 55528357404707)) (node (lf 1712329) (lf 1022425980218163268) (lf 1712329) (lf 1712329)) (node (lf 136905372803303) (lf 720658407778156566) (lf 136905372803303) (lf 136905372803303)) (lf 3375433))) (node (node (node (lf 1646761) (lf 3277185) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 119861129461846) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698602707) (lf 891789696731414540) (lf 14698602707) (lf 14698602707)) (node (lf 132507057660081) (lf 8560289133987883630618) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161207443) (lf 1080990363466727526) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 124804099670030) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332555817037) (lf 7674593210272011567118) (lf 53332555817037) (lf 53332555817037)) (node (lf 9372063017957162926262) (lf 8191291208715307974694) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 6241624097) (lf 100067638165556) (lf 6241624097) (lf 6241624097)) (node (lf 13356277955) (lf 1044959918857977888) (lf 13356277955) (lf 13356277955)) (node (lf 811075) (lf 6493992585651732906004) (lf 811075) (lf 811075)) (lf 3309863)) (node (node (lf 8412526037914533249156) (lf 126456320278586) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388921925) (lf 7010402336126691033100) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052578913616040) (lf 792716001816215574) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3375461) (lf 1597575) (lf 1597575)) (node (lf 3825541159) (lf 9150611993433217990732) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132676) (lf 675616913946230796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859787) (lf 8560181045397803286550) (lf 1859787) (lf 1859787))) (node (node (lf 774698310208405636) (lf 12080701492) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124826914660876304) (lf 8855473106447699329120) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134423) (lf 7010429358823966933006) (lf 14430134423) (lf 14430134423)) (node (lf 2007251) (lf 7674701306558673305632) (lf 2007251) (lf 2007251))) (node (node (lf 7896026202252887867526) (lf 100067101294636) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11511308765289750265880) (lf 792714904921833492) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 69825498701911) (lf 8560145012202737745934) (lf 69825498701911) (lf 69825498701911)) (node (lf 140203773386943) (lf 120952453562424) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228079631) (lf 9371954894725486215220) (lf 4228079631) (lf 4228079631)) (node (lf 56630151028807) (lf 1044959919260631078) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074083391570215076) (lf 999880487445397524) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408183))) (node (node (node (lf 1613957) (lf 3441003) (lf 1613957) (lf 1613957)) (node (lf 3959791659) (lf 1144034160575987790) (lf 3959791659) (lf 3959791659)) (node (lf 1712209) (lf 720652910220017676) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 8560009910810986151962) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957263) (lf 126452897726542) (lf 5435957263) (lf 5435957263)) (node (lf 12282405043) (lf 139654083887216) (lf 12282405043) (lf 12282405043)) (node (lf 136354475983048) (lf 8559964868217642598414) (lf 136354475983048) (lf 136354475983048)) (node (lf 7852564565) (lf 7010555471708161441828) (lf 7852564565) (lf 7852564565))) (node (node (lf 221195) (lf 837768490630152238) (lf 221195) (lf 221195)) (node (lf 4094124085) (lf 999881587292880918) (lf 4094124085) (lf 4094124085)) (node (lf 140202833862875) (lf 6493929535256949604372) (lf 140202833862875) (lf 140202833862875)) (node (lf 3482023) (lf 990900775847247932) (lf 3482023) (lf 3482023))) (node (node (lf 6509830169) (lf 12214501430) (lf 6509830169) (lf 6509830169)) (node (lf 7047028807) (lf 124807723647036) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 8560280123490093989908) (lf 66527500755045) (lf 66527500755045)) (lf 3244349))) (node (node (node (lf 1253511) (lf 3187075) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 1035951066443415636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1080987069898653896) (lf 7010555458514021908492) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114718439) (lf 990876586591354906) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027202705) (lf 1035947770123173978) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025196665124454420) (lf 1022438071088152588) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510733439131) (lf 7231844330904412749838) (lf 121510733439131) (lf 121510733439131)) (node (lf 7986798647) (lf 8560081975002093977638) (lf 7986798647) (lf 7986798647))) (node (node (lf 6241394715) (lf 1144031961552699438) (lf 6241394715) (lf 6241394715)) (node (lf 17114325179) (lf 1022408385615937568) (lf 17114325179) (lf 17114325179)) (node (lf 15101321437) (lf 8559982885914686996500) (lf 15101321437) (lf 15101321437)) (node (lf 3440927) (lf 8560289157077627813956) (lf 3440927) (lf 3440927))) (node (node (lf 88255274414891845003001860) (lf 1080966172667134010) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302231115) (lf 1022438075651555408) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915945) (lf 7674566193072293806102) (lf 136904835915945) (lf 136904835915945)) (lf 3457357))) (node (node (node (lf 1812062219) (lf 11543814188) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994347) (lf 131955757547606) (lf 34637904994347) (lf 34637904994347)) (node (lf 14698569875) (lf 1044912086343712780) (lf 14698569875) (lf 14698569875)) (node (lf 8892402629997261095088) (lf 747685502832132128) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5704458261) (lf 16107217008) (lf 5704458261) (lf 5704458261)) (node (lf 93696104730988573316399126) (lf 882783600545136654) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241869901) (lf 8117360104038119899150) (lf 6241869901) (lf 6241869901)) (node (lf 13872496543863466164280) (lf 990888681219227696) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6241624077) (lf 8264979113515059462196) (lf 6241624077) (lf 6241624077)) (node (lf 8338874188302428700867) (lf 90166597746724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 7674584206371291693076) (lf 1859779) (lf 1859779)) (lf 3457325)) (node (node (lf 30239724199971) (lf 139650460008506) (lf 30239724199971) (lf 30239724199971)) (node (lf 51132458639373) (lf 8190993956846249820172) (lf 51132458639373) (lf 51132458639373)) (node (lf 1007727) (lf 8191147084731138834454) (lf 1007727) (lf 1007727)) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 126457528238156) (lf 3825606697) (lf 3825606697)) (node (lf 8707854107422429315212) (lf 8117243009348296425484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1663147) (lf 8191345243114743496726) (lf 1663147) (lf 1663147))) (node (node (lf 918828891648401540) (lf 12214255621) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030833297) (lf 139653010145376) (lf 132503030833297) (lf 132503030833297)) (node (lf 16577650887) (lf 5682272792713718054926) (lf 16577650887) (lf 16577650887)) (node (lf 2023635) (lf 8191237162221244547104) (lf 2023635) (lf 2023635))) (node (node (lf 2214797335) (lf 11543363628) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665754) (lf 137998641889300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523620447) (lf 8560172033800502018062) (lf 8523620447) (lf 8523620447)) (node (lf 1148555359906676926) (lf 990896377800671288) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6375530511) (lf 126455917625396) (lf 6375530511) (lf 6375530511)) (node (lf 98531217821732469624815622) (lf 1022431476434206768) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798886) (lf 936830091722719252) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522871))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 1080989262411497550) (lf 12550774955) (lf 12550774955)) (node (lf 53331750412361) (lf 8117288045344570212364) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211047) (lf 7010510430214329516058) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 638983) (lf 3288604689) (lf 3288604689)) (node (lf 12550856883) (lf 1130481581190922252) (lf 12550856883) (lf 12550856883)) (node (lf 1117015867253129368) (lf 693632411967373326) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16712114357) (lf 855774093315080228) (lf 16712114357) (lf 16712114357))) (node (node (lf 6107389979) (lf 1080966172666970158) (lf 6107389979) (lf 6107389979)) (node (lf 1564735) (lf 1130491477735243802) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479638) (lf 7231799298206673846292) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178761) (lf 999920069864292412) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 9371927874227233570870) (lf 2617548835) (lf 2617548835)) (node (lf 12101532530700077023300) (lf 120952923586620) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66527500738633) (lf 7010456384819777716246) (lf 66527500738633) (lf 66527500738633)) (lf 3195205))) (node (node (node (lf 1253509) (lf 3383707) (lf 1253509) (lf 1253509)) (node (lf 97318390292621) (lf 1144039658134208596) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898621072) (lf 8191147079233580695564) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129722499121) (lf 8117423161029972967450) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1812111379) (lf 1035951068658057312) (lf 1812111379) (lf 1812111379)) (node (lf 134152566751380) (lf 1022401787338113038) (lf 134152566751380) (lf 134152566751380)) (node (lf 122610245001371) (lf 8191075022739054264334) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712130775) (lf 855775192826740774) (lf 16712130775) (lf 16712130775))) (node (node (lf 4093861901) (lf 15033172014) (lf 4093861901) (lf 4093861901)) (node (lf 12819243169) (lf 124805307662368) (lf 12819243169) (lf 12819243169)) (node (lf 123710025113761) (lf 720657307998093332) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178789) (lf 8191345275000580702288) (lf 3178789) (lf 3178789))) (node (node (lf 125905692565667) (lf 12482936890) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214667) (lf 1130525567025397852) (lf 5302214667) (lf 5302214667)) (node (lf 136904835899561) (lf 6125057705276382412822) (lf 136904835899561) (lf 136904835899561)) (lf 3440975))) (node (node (node (lf 13624254603) (lf 8926117934) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060943) (lf 123159932829786) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544308438262509879316) (lf 8117504218126684389388) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958515) (lf 792721499374354464) (lf 958515) (lf 958515))) (node (node (lf 810731505810817156) (lf 16644087928) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642742935) (lf 1022431474152505358) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820749) (lf 891790796243009550) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 999895880608219184) (lf 2056315) (lf 2056315))) (node (node (lf 2214813711) (lf 963869282075787316) (lf 2214813711) (lf 2214813711)) (node (lf 55531042086981) (lf 1044959919126413348) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280644) (lf 7010510426915794632724) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408175)) (node (node (lf 100616656707747) (lf 13690847308) (lf 100616656707747) (lf 100616656707747)) (node (lf 100344827939109294114897932) (lf 6051198665889813790732) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811051) (lf 999881586957025302) (lf 811051) (lf 811051)) (lf 3490135))))) (node (node (node (node (node (lf 1138821) (lf 3473755) (lf 1138821) (lf 1138821)) (node (lf 1035920284480454790) (lf 13690896460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301381) (lf 7674512144379207122956) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056429) (lf 7674701301061115166742) (lf 2056429) (lf 2056429))) (node (node (lf 13624369291) (lf 131950455947310) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 9372026973210245202010) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232641372183) (lf 5534689832924518449166) (lf 52232641372183) (lf 52232641372183)) (node (lf 811091) (lf 87964957212704) (lf 811091) (lf 811091))) (node (node (lf 5838675991) (lf 17046683655) (lf 5838675991) (lf 5838675991)) (node (lf 1107989974220161174) (lf 1130525561790906382) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832845004) (lf 936826793187835918) (lf 14832845004) (lf 14832845004)) (node (lf 2056411) (lf 8117504237917893689392) (lf 2056411) (lf 2056411))) (node (node (lf 6375612439) (lf 1008905279020630068) (lf 6375612439) (lf 6375612439)) (node (lf 125907840311491) (lf 124805710315558) (lf 125907840311491) (lf 125907840311491)) (node (lf 134705812644005) (lf 7674638249566820237332) (lf 134705812644005) (lf 134705812644005)) (lf 3244337))) (node (node (node (lf 106501) (lf 3506535) (lf 106501) (lf 106501)) (node (lf 15637749927) (lf 117653516222542) (lf 15637749927) (lf 15637749927)) (node (lf 43435743043599) (lf 693631312455745548) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194605) (lf 720660606801412122) (lf 7584194605) (lf 7584194605))) (node (node (lf 79174434898054) (lf 12483354682) (lf 79174434898054) (lf 79174434898054)) (node (lf 3691421747) (lf 9372063007504822370404) (lf 3691421747) (lf 3691421747)) (node (lf 15101255881) (lf 675618013457858574) (lf 15101255881) (lf 15101255881)) (node (lf 1859763) (lf 8560280130087163756576) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 125355869110316) (lf 10805780631) (lf 10805780631)) (node (lf 105015911211163) (lf 1022401787874983958) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087631) (lf 8560226076996030562318) (lf 6376087631) (lf 6376087631)) (node (lf 8121098337) (lf 999913472794427448) (lf 8121098337) (lf 8121098337))) (node (node (lf 10551960982613844508686) (lf 139650057355316) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1035937878814244998) (lf 6644269112) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266394310) (lf 8191210134026410508308) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3326265))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 16643981390) (lf 1417261) (lf 1417261)) (node (lf 123709085556937) (lf 738667308729532428) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449927759) (lf 8117360110635189665818) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 1106004) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 792710506875322380) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 8191048001141289992206) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147495) (lf 990882084149493796) (lf 8121147495) (lf 8121147495))) (node (node (lf 119857170497674) (lf 119852807864366) (lf 119857170497674) (lf 119857170497674)) (node (lf 69823216705583) (lf 1130507970409906202) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338129) (lf 6493947549655459119124) (lf 6510338129) (lf 6510338129)) (node (lf 3195149) (lf 8560280146579838173246) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 131953610063926) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 127558583386172) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404901) (lf 8559982887014198624278) (lf 132506789404901) (lf 132506789404901)) (lf 3227975))) (node (node (node (lf 1646737) (lf 3539327) (lf 1646737) (lf 1646737)) (node (lf 130303739076749) (lf 1144050653250650196) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933443) (lf 1044912086343680012) (lf 5704933443) (lf 5704933443)) (node (lf 132507192074417) (lf 8560226083593100328986) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161191059) (lf 15301640199) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 1022408384407977998) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956382669815962) (lf 6494001589552452780046) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577781975) (lf 7674701309857208188966) (lf 16577781975) (lf 16577781975))) (node (node (lf 6241394709) (lf 16643981358) (lf 6241394709) (lf 6241394709)) (node (lf 12752126112) (lf 1130524463487221792) (lf 12752126112) (lf 12752126112)) (node (lf 1013431976714698912) (lf 8191075026037589147668) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162407)) (node (node (lf 125906229502117) (lf 123157785346106) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698504387) (lf 6124958620587021942796) (lf 14698504387) (lf 14698504387)) (node (lf 8855486620552901755048) (lf 7010510428015306260502) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244369)))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 123158993305676) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 5682272791614206427148) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056431) (lf 8191237156723686408214) (lf 2056431) (lf 2056431))) (node (node (lf 81000834017446539126980612) (lf 1105966) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688749) (lf 8486529217773582450784) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038389123694614) (lf 6124985643284297842702) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023669) (lf 990879885126238240) (lf 2023669) (lf 2023669))) (node (node (lf 118209782145171) (lf 8264952087519248678956) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524279136309) (lf 1022405086275698708) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825498701915) (lf 7674701296663068655630) (lf 69825498701915) (lf 69825498701915)) (node (lf 115457101795695841518534718) (lf 8560289146082511536176) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1812127759) (lf 119858847760436) (lf 1812127759) (lf 1812127759)) (node (lf 1026932878448541828) (lf 1022438072832983078) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229092) (lf 855765297222058004) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424565))) (node (node (node (lf 1155205) (lf 3309929) (lf 1155205) (lf 1155205)) (node (lf 1044931881915957412) (lf 14362001486) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100949364644900102929465358) (lf 8559982881516640485388) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 7674566195271317061658) (lf 16175177957) (lf 16175177957))) (node (node (lf 9597698182) (lf 117656804573262) (lf 9597698182) (lf 9597698182)) (node (lf 3691405331) (lf 9372063008604333998182) (lf 3691405331) (lf 3691405331)) (node (lf 16711868569) (lf 7674521152677973508110) (lf 16711868569) (lf 16711868569)) (node (lf 8121131109) (lf 7305658340891777351716) (lf 8121131109) (lf 8121131109))) (node (node (lf 1319065) (lf 136350985551916) (lf 1319065) (lf 1319065)) (node (lf 1126002723126591642) (lf 1022424877619511318) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8523604055) (lf 5682272796012252938260) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 999903577189630012) (lf 3195139) (lf 3195139))) (node (node (lf 270361) (lf 9371864823832450269238) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 127558583386168) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 8191291198819703324692) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473723))) (node (node (node (lf 79791760605869320014184452) (lf 3252619) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 1144031961552699476) (lf 33538393350157) (lf 33538393350157)) (node (lf 132505178579089) (lf 747674507984289804) (lf 132505178579089) (lf 132505178579089)) (node (lf 7449731119) (lf 990876586591322138) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940557) (lf 14362386518) (lf 14026940557) (lf 14026940557)) (node (lf 33538661720085) (lf 124803965485068) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610379350227) (lf 720654009463209998) (lf 122610379350227) (lf 122610379350227)) (node (lf 8523800663) (lf 8117504231320823922724) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214813717) (lf 139646433083438) (lf 2214813717) (lf 2214813717)) (node (lf 8523341879) (lf 1130524463084568602) (lf 8523341879) (lf 8523341879)) (node (lf 6510321697) (lf 7674539170375017906196) (lf 6510321697) (lf 6510321697)) (node (lf 3473693) (lf 8560226106682844512324) (lf 3473693) (lf 3473693))) (node (node (lf 55528894341157) (lf 918836583800078394) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 1022438074846249028) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404873) (lf 7010483406417541988374) (lf 132506789404873) (lf 132506789404873)) (lf 3375437))) (node (node (node (lf 7379454317793767374980) (lf 3342721) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062946280693907596) (lf 123159664394326) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 936825693676208140) (lf 14430134467) (lf 14430134467)) (node (lf 132506789224625) (lf 6125057710773940551712) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013756563) (lf 15436128358) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 78071969841166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321755) (lf 792711603769704462) (lf 6510321755) (lf 6510321755)) (node (lf 2039929) (lf 8191345251910836518950) (lf 2039929) (lf 2039929))) (node (node (lf 4093812749) (lf 9371765743541136310324) (lf 4093812749) (lf 4093812749)) (node (lf 13624713411) (lf 1022408385884373028) (lf 13624713411) (lf 13624713411)) (node (lf 811043) (lf 738671706776043540) (lf 811043) (lf 811043)) (lf 3326247)) (node (node (lf 8412526040113556504708) (lf 131953878499386) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 51132727140421) (lf 7231763265011608305676) (lf 51132727140421) (lf 51132727140421)) (node (lf 893003) (lf 7010555464011580047382) (lf 893003) (lf 893003)) (lf 3424597)))) (node (node (node (node (lf 1204363) (lf 3391845) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 125358016593996) (lf 7046766631) (lf 7046766631)) (node (lf 8117504253868195217548) (lf 7010438364923710062604) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859755) (lf 8117504223624242528278) (lf 1859755) (lf 1859755))) (node (node (lf 918813498284261508) (lf 100064618512438) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879686313) (lf 126458870415456) (lf 11879686313) (lf 11879686313)) (node (lf 14967038151) (lf 7674512145478718750734) (lf 14967038151) (lf 14967038151)) (node (lf 2007219) (lf 8117423164328507850784) (lf 2007219) (lf 2007219))) (node (node (lf 963870386017198214) (lf 837764093925867564) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11511308765289616048152) (lf 124804502323220) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510338135) (lf 7305793436785970806798) (lf 6510338135) (lf 6510338135)) (node (lf 1148555360443678942) (lf 122052099407928) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6375563279) (lf 8855464075059188760628) (lf 6375563279) (lf 6375563279)) (node (lf 56630687948871) (lf 96763667513392) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 1044916484390191124) (lf 1892455) (lf 1892455)) (lf 3424567))) (node (node (node (lf 1105927) (lf 3457387) (lf 1105927) (lf 1105927)) (node (lf 3959808043) (lf 15033172046) (lf 3959808043) (lf 3959808043)) (node (lf 53331750412365) (lf 7010483400919983849484) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676909) (lf 738675005310926874) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 131950455947342) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 139654620758136) (lf 12550840499) (lf 12550840499)) (node (lf 123159665246360) (lf 5903651735997144842254) (lf 123159665246360) (lf 123159665246360)) (node (lf 7852564533) (lf 8191147092427720228900) (lf 7852564533) (lf 7852564533))) (node (node (lf 483355) (lf 12080021550) (lf 483355) (lf 483355)) (node (lf 4094124077) (lf 1022439171270885398) (lf 4094124077) (lf 4094124077)) (node (lf 140202833862871) (lf 675621311724306452) (lf 140202833862871) (lf 140202833862871)) (node (lf 3514795) (lf 990906273405468732) (lf 3514795) (lf 3514795))) (node (node (lf 15100813465) (lf 1144014369366638646) (lf 15100813465) (lf 15100813465)) (node (lf 5436416069) (lf 107760394469436) (lf 5436416069) (lf 5436416069)) (node (lf 57731273498665) (lf 5903651740395191353366) (lf 57731273498665) (lf 57731273498665)) (lf 3350935))) (node (node (node (lf 1384583) (lf 3219847) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307651596) (lf 15033172052) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1008921229187940496) (lf 7231916387398939181068) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139654084813030) (lf 999883785980313626) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 7674638256168252850316) (lf 14630821978) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 99517816152213) (lf 1130525561656688652) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510733373595) (lf 7305631307199385174030) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986667575) (lf 91263492096038) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111373) (lf 1008926169741606958) (lf 1812111373) (lf 1812111373)) (node (lf 17114325175) (lf 1130494776672829472) (lf 17114325175) (lf 17114325175)) (node (lf 123710025212065) (lf 6051252713483388846100) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473695) (lf 8117504250012521594950) (lf 3473695) (lf 3473695))) (node (node (lf 95119098552483) (lf 12482887738) (lf 95119098552483) (lf 95119098552483)) (node (lf 6107537483) (lf 1130525566220091472) (lf 6107537483) (lf 6107537483)) (node (lf 136905372803301) (lf 8117288050842128351254) (lf 136905372803301) (lf 136905372803301)) (lf 3490125))) (node (node (node (lf 9597722763) (lf 11543830572) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994343) (lf 9372026971011221946454) (lf 34637904994343) (lf 34637904994343)) (node (lf 46734814781461) (lf 8117423153333391573004) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919390896) (lf 8117315077937450762272) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5704687637) (lf 16107044871) (lf 5704687637) (lf 5704687637)) (node (lf 105015642841255) (lf 1130511268139532302) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332555767885) (lf 8191147080333092323342) (lf 53332555767885) (lf 53332555767885)) (node (lf 16712130793) (lf 855780690384879664) (lf 16712130793) (lf 16712130793))) (node (node (lf 10478164998020239933460) (lf 102266661453876) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 1613893) (lf 124805576097828) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 8117306064141126238228) (lf 1859747) (lf 1859747)) (lf 3506477)) (node (node (lf 56628540203047) (lf 1026932871938031692) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947140) (lf 5534689831825006821388) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909387) (lf 8560081966206000955414) (lf 909387) (lf 909387)) (lf 3408215)))) (node (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 131955086458956) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898083468) (lf 8191029985643268849676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023323630321834) (lf 8560289131788860375062) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1171471) (lf 12214902838) (lf 1171471) (lf 1171471)) (node (lf 16174686377) (lf 126459138850916) (lf 16174686377) (lf 16174686377)) (node (lf 14430036119) (lf 5903633721598635327502) (lf 14430036119) (lf 14430036119)) (node (lf 2023603) (lf 8117504229121800667168) (lf 2023603) (lf 2023603))) (node (node (lf 3825410071) (lf 11543412780) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 1022424877485293588) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909938767) (lf 8117459183229922230286) (lf 52232909938767) (lf 52232909938767)) (node (lf 9408965512754617893054) (lf 936856480001851448) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6375858199) (lf 9371981916323250487348) (lf 6375858199) (lf 6375858199)) (node (lf 98531217821735768159698950) (lf 1022438073504071728) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563297027211302) (lf 990873288056471572) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178809))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (node (lf 11611234443) (lf 15301640270) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192783) (lf 8191075021639542636556) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523751535) (lf 8560036932408750424090) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436088337) (lf 1105998) (lf 5436088337) (lf 5436088337)) (node (lf 12282388643) (lf 1022398488668962828) (lf 12282388643) (lf 12282388643)) (node (lf 136354475868312) (lf 7010456380421731205134) (lf 136354475868312) (lf 136354475868312)) (node (lf 16443547829) (lf 936838887815708708) (lf 16443547829) (lf 16443547829))) (node (node (lf 6107389979) (lf 12482723886) (lf 6107389979) (lf 6107389979)) (node (lf 34638576148527) (lf 84669039607834) (lf 34638576148527) (lf 34638576148527)) (node (lf 139653010940122) (lf 7674521155976508391444) (lf 139653010940122) (lf 139653010940122)) (node (lf 3211529) (lf 1044956066809086012) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 123157516910646) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 124809334456380) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738601) (lf 7305604289999667413014) (lf 66527500738601) (lf 66527500738601)) (lf 3293509))) (node (node (node (lf 1384581) (lf 3408255) (lf 1384581) (lf 1384581)) (node (lf 95119232770189) (lf 15435874388) (lf 95119232770189) (lf 95119232770189)) (node (lf 8855446076609772716176) (lf 8560081960708442816524) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584161873) (lf 8191210137324945391642) (lf 7584161873) (lf 7584161873))) (node (node (lf 1812127763) (lf 15033475168) (lf 1812127763) (lf 1812127763)) (node (lf 1098977826827436180) (lf 1130488178395004942) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029675210) (lf 8560009904213916385294) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130743) (lf 936839987327369254) (lf 16712130743) (lf 16712130743))) (node (node (lf 6241345549) (lf 1144037459110920238) (lf 6241345549) (lf 6241345549)) (node (lf 12752126112) (lf 137999447195680) (lf 12752126112) (lf 12752126112)) (node (lf 15101305041) (lf 720657308266528788) (lf 15101305041) (lf 15101305041)) (node (lf 3195173) (lf 8560280156475442823248) (lf 3195173) (lf 3195173))) (node (node (lf 125906229436579) (lf 8855401027962940342330) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107521035) (lf 1044959922884509788) (lf 6107521035) (lf 6107521035)) (node (lf 136905372803273) (lf 738672806019235862) (lf 136905372803273) (lf 136905372803273)) (lf 3457359))) (node (node (node (lf 10403045515) (lf 117656670355502) (lf 10403045515) (lf 10403045515)) (node (lf 34637770711055) (lf 9371954915616207143002) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308434414017740820) (lf 8191291194421656813580) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974947) (lf 7674638256163890004000) (lf 974947) (lf 974947))) (node (node (lf 98966046916740) (lf 16643981319) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802505322647) (lf 936826796073680910) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709890977997) (lf 936826793187803150) (lf 123709890977997) (lf 123709890977997)) (node (lf 1040507) (lf 1044931877553012784) (lf 1040507) (lf 1040507))) (node (node (lf 4228128795) (lf 981883680853704756) (lf 4228128795) (lf 4228128795)) (node (lf 97926681079912863791333380) (lf 1022413883576811558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 8117315071340380995604) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440943)) (node (node (lf 127004935774371) (lf 1008918473160163404) (lf 127004935774371) (lf 127004935774371)) (node (lf 121510062301387) (lf 6493920523659648335884) (lf 121510062301387) (lf 121510062301387)) (node (lf 614443) (lf 855766396733718550) (lf 614443) (lf 614443)) (lf 3539287))))) (node (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 1144026463994544204) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724033677) (lf 8117234002149041668108) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 8117423158830949711894) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 376837) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 136354072559706) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12618104422856248672326) (lf 5682263785514463297550) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 811059) (lf 999887084515164192) (lf 811059) (lf 811059))) (node (node (lf 5838921751) (lf 17046757502) (lf 5838921751) (lf 5838921751)) (node (lf 1107986125593821334) (lf 1044959917650018318) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15034196172) (lf 990869989521588238) (lf 15034196172) (lf 15034196172)) (node (lf 2056379) (lf 8191291214212866113584) (lf 2056379) (lf 2056379))) (node (node (lf 4228128783) (lf 12080283700) (lf 4228128783) (lf 4228128783)) (node (lf 918844288368394372) (lf 1022421580158320678) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108474179749) (lf 8117360107336654782484) (lf 128108474179749) (lf 128108474179749)) (lf 3260721))) (node (node (node (lf 172037) (lf 3539303) (lf 172037) (lf 172037)) (node (lf 11879653541) (lf 131948912214094) (lf 11879653541) (lf 11879653541)) (node (lf 52232104501263) (lf 7674539165976971395084) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693645) (lf 7010483408616565243930) (lf 7315693645) (lf 7315693645))) (node (node (lf 79174434898054) (lf 13691297868) (lf 79174434898054) (lf 79174434898054)) (node (lf 3959857203) (lf 139653278580836) (lf 3959857203) (lf 3959857203)) (node (lf 16711950551) (lf 7010438366023221690382) (lf 16711950551) (lf 16711950551)) (node (lf 1728691) (lf 8560289137286418513952) (lf 1728691) (lf 1728691))) (node (node (lf 1253527) (lf 126455380754476) (lf 1253527) (lf 1253527)) (node (lf 1126004372998078634) (lf 1022405086409916438) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8523604059) (lf 8191345238716696985614) (lf 8523604059) (lf 8523604059)) (node (lf 211114689167456) (lf 999920069864292408) (lf 211114689167456) (lf 211114689167456))) (node (node (lf 10551960982613844475918) (lf 102266795671606) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 8486466154191170060422) (lf 15234203704) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 8560145015501272629268) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359035))) (node (node (node (lf 335889) (lf 3473779) (lf 335889) (lf 335889)) (node (lf 24741897609229) (lf 17046683726) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579145) (lf 7010501415318493364236) (lf 132505178579145) (lf 132505178579145)) (node (lf 7449927727) (lf 8191147086930162090010) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940559) (lf 139647037456468) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286629) (lf 1022413881831981068) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825608357357895706) (lf 8559982882616152113166) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147479) (lf 999889283538452516) (lf 8121147479) (lf 8121147479))) (node (node (lf 119859250946194) (lf 123151745400878) (lf 119859250946194) (lf 119859250946194)) (node (lf 8523341883) (lf 1022424877887946778) (lf 8523341883) (lf 8523341883)) (node (lf 6510338081) (lf 693635710233821204) (lf 6510338081) (lf 6510338081)) (node (lf 3162391) (lf 7674737355146901635140) (lf 3162391) (lf 3162391))) (node (node (lf 8338730055520019054755) (lf 136351656640566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646789) (lf 990896378270679102) (lf 1646789) (lf 1646789)) (node (lf 136904835916005) (lf 6493974572352735019030) (lf 136904835916005) (lf 136904835916005)) (lf 3293511))) (node (node (node (lf 1384601) (lf 3178881) (lf 1384601) (lf 1384601)) (node (lf 792728653582860428) (lf 17046683732) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933395) (lf 855760899175579660) (lf 5704933395) (lf 5704933395)) (node (lf 132507191877809) (lf 8191345245313766752282) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 15301927012) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 1130494775464869902) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810525) (lf 747675607227482126) (lf 1810525) (lf 1810525)) (node (lf 16577781943) (lf 8560145025396877279270) (lf 16577781943) (lf 16577781943))) (node (node (lf 4093911053) (lf 1144050653250650158) (lf 4093911053) (lf 4093911053)) (node (lf 1441952) (lf 1022439171941974048) (lf 1441952) (lf 1441952)) (node (lf 827491) (lf 8560009907512451268628) (lf 827491) (lf 827491)) (lf 3211559)) (node (node (lf 6641602578041397330052) (lf 9371954898024021098554) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698504331) (lf 6493893502061884063756) (lf 14698504331) (lf 14698504331)) (node (lf 9150634525732254580904) (lf 7674593214670058078230) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260753)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 8486529206778466173004) (lf 2751782949) (lf 2751782949)) (node (lf 130305886822541) (lf 5903633720499123699724) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958091) (lf 8560172038198548529174) (lf 1958091) (lf 1958091))) (node (node (lf 112709673787531) (lf 1080962875676033076) (lf 112709673787531) (lf 112709673787531)) (node (lf 62125695688745) (lf 8855464099248444571744) (lf 62125695688745) (lf 62125695688745)) (node (lf 14967038163) (lf 6493920524759159963662) (lf 14967038163) (lf 14967038163)) (node (lf 2056437) (lf 999887084515196960) (lf 2056437) (lf 2056437))) (node (node (lf 819738705199775878) (lf 98967589650476) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11511025036863824265240) (lf 1022407285298987028) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510338139) (lf 8117423154432903200782) (lf 6510338139) (lf 6510338139)) (node (lf 140204310388927) (lf 104457765879864) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228079639) (lf 9371927873127721943092) (lf 4228079639) (lf 4228079639)) (node (lf 1026932878649892996) (lf 1130524463889874982) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8707908163813707907236) (lf 936830091722686484) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3473717))) (node (node (node (lf 1220741) (lf 3359083) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 1080983764853276750) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 6493974566855176880140) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177933) (lf 8117288053041151606810) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187857) (lf 119855827861582) (lf 1187857) (lf 1187857)) (node (lf 3959840803) (lf 139653412798566) (lf 3959840803) (lf 3959840803)) (node (lf 16711950537) (lf 8117243010447808053262) (lf 16711950537) (lf 16711950537)) (node (lf 8121131093) (lf 792723698129174564) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 139649520484396) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 990874388038123542) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523604047) (lf 5903633724897170210836) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 1044939574134423612) (lf 3416479) (lf 3416479))) (node (node (lf 270353) (lf 12214452278) (lf 270353) (lf 270353)) (node (lf 4899528773) (lf 104460248924220) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 8560226080294565445652) (lf 1908841) (lf 1908841)) (lf 3506491))) (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 59927477755949) (lf 14630469716) (lf 59927477755949) (lf 59927477755949)) (node (lf 132506252353737) (lf 7010510422517748121612) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 855768595756974106) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879587985) (lf 14362402902) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 1022424876948422668) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610379350219) (lf 720654009731645454) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523800631) (lf 8191345250811324891172) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214813709) (lf 688174) (lf 2214813709) (lf 2214813709)) (node (lf 8523341871) (lf 1022439171539320858) (lf 8523341871) (lf 8523341871)) (node (lf 6510223393) (lf 8117261028144852451348) (lf 6510223393) (lf 6510223393)) (node (lf 3490077) (lf 8191345268403510935620) (lf 3490077) (lf 3490077))) (node (node (lf 88253503491431971867082756) (lf 112162668904506) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1908937) (lf 1022439174357893188) (lf 1908937) (lf 1908937)) (node (lf 132506789404841) (lf 7231844335302459260950) (lf 132506789404841) (lf 132506789404841)) (lf 3391821))) (node (node (node (lf 1138699) (lf 1105925) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 125358687682646) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 990868890009960460) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587536) (lf 738678303577374752) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161240211) (lf 15436144742) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 1130507969604599822) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294605) (lf 7010555459613533536270) (lf 51133398294605) (lf 51133398294605)) (node (lf 8121147449) (lf 8560280133385698639910) (lf 8121147449) (lf 8121147449))) (node (node (lf 6241296397) (lf 837768492375031860) (lf 6241296397) (lf 6241296397)) (node (lf 14161584323) (lf 747687706351681572) (lf 14161584323) (lf 14161584323)) (node (lf 1876195) (lf 7010501419716539875348) (lf 1876195) (lf 1876195)) (lf 3375405)) (node (node (lf 8412526040113757855876) (lf 9372026955618059157562) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535388872717) (lf 7674485122781442850828) (lf 44535388872717) (lf 44535388872717)) (node (lf 892971) (lf 7674638250666331865110) (lf 892971) (lf 892971)) (lf 3473749)))) (node (node (node (node (lf 1335435) (lf 3424613) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 8855473095452583051340) (lf 3288670245) (lf 3288670245)) (node (lf 8707800064226900869260) (lf 7231799293808627335180) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056395) (lf 8191291199919214952470) (lf 2056395) (lf 2056395))) (node (node (lf 7527046280383705464964) (lf 1008906381149601846) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 131956428636256) (lf 11879686289) (lf 11879686289)) (node (lf 16577716439) (lf 8117234003248553295886) (lf 16577716439) (lf 16577716439)) (node (lf 2056439) (lf 8191210140623480274976) (lf 2056439) (lf 2056439))) (node (node (lf 963870385950048390) (lf 102266124582956) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1531963) (lf 81370504724500) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 7674728318260832927758) (lf 69825498701903) (lf 69825498701903)) (node (lf 1148555360443678910) (lf 127550328635448) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6375858203) (lf 125356405981236) (lf 6375858203) (lf 6375858203)) (node (lf 98530627489893313900199942) (lf 1130507971886301232) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 855765297222090772) (lf 57731273252903) (lf 57731273252903)) (lf 3473719))) (node (node (node (lf 122887) (lf 3506539) (lf 122887) (lf 122887)) (node (lf 3959775267) (lf 1144037459110920270) (lf 3959775267) (lf 3959775267)) (node (lf 62127843434573) (lf 7231844329804901122060) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906480301) (lf 747682204297248794) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473613) (lf 638981) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 16845135932) (lf 12148170915) (lf 12148170915)) (node (lf 136354475983000) (lf 6125012664882062114830) (lf 136354475983000) (lf 136354475983000)) (node (lf 7852433461) (lf 8560081973902582349860) (lf 7852433461) (lf 7852433461))) (node (node (lf 745499) (lf 1008906378532012078) (lf 745499) (lf 745499)) (node (lf 4094074925) (lf 1130525562327777302) (lf 4094074925) (lf 4094074925)) (node (lf 140202699612375) (lf 675621311992741908) (lf 140202699612375) (lf 140202699612375)) (node (lf 3547567) (lf 999913472794427452) (lf 3547567) (lf 3547567))) (node (node (lf 15100813457) (lf 117659958689846) (lf 15100813457) (lf 15100813457)) (node (lf 7047028805) (lf 108858295500860) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642343) (lf 6493947550754970746902) (lf 66528037642343) (lf 66528037642343)) (lf 3547567))) (node (node (node (lf 1646727) (lf 3416479) (lf 1646727) (lf 1646727)) (node (lf 90673421238057828838834188) (lf 1144037459110920276) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1080978823225868432) (lf 7674638245168773726220) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1974385) (lf 1044919782925107226) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 14630838362) (lf 1204243) (lf 1204243)) (node (lf 99517749035156) (lf 1044959917515800588) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610245066955) (lf 7674566188674247294990) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114800375) (lf 936839987327336486) (lf 17114800375) (lf 17114800375))) (node (node (lf 4093861909) (lf 14630469678) (lf 4093861909) (lf 4093861909)) (node (lf 140200551866551) (lf 1130500274231050272) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101321425) (lf 6125039689778361270292) (lf 15101321425) (lf 15101321425)) (node (lf 3490079) (lf 8191345269503022563398) (lf 3490079) (lf 3490079))) (node (node (lf 125905424130211) (lf 1008908577555513402) (lf 125905424130211) (lf 125905424130211)) (node (lf 5302214723) (lf 1044959922079203408) (lf 5302214723) (lf 5302214723)) (node (lf 132506789388489) (lf 8191075027137100775446) (lf 132506789388489) (lf 132506789388489)) (lf 3359055))) (node (node (node (lf 10403029131) (lf 1144008872278605868) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 136353804124246) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132995510293) (lf 8191210129628363997196) (lf 51132995510293) (lf 51132995510293)) (node (lf 1085498367650955440) (lf 8191102054232423186464) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 810731505810817156) (lf 16107233392) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642841239) (lf 1022425976594284558) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321749) (lf 8560081961807954444302) (lf 6510321749) (lf 6510321749)) (node (lf 16712114409) (lf 936845484885508144) (lf 16712114409) (lf 16712114409))) (node (node (lf 10478164998020239933452) (lf 8855355988668131672116) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 55531042021443) (lf 137999715631140) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 8560027921910960783380) (lf 1876069) (lf 1876069)) (lf 3522861)) (node (node (lf 88858040197222780681601030) (lf 1080976068271784012) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947084) (lf 5682263784414951669772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909355) (lf 82467399073814) (lf 909355) (lf 909355)) (lf 3424599)))) (node (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (node (lf 7046897705) (lf 136353133035596) (lf 7046897705) (lf 7046897705)) (node (lf 52232238784583) (lf 5903651734897633214476) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941613) (lf 6051252716781923729434) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 12214255623) (lf 3154255887) (lf 3154255887)) (node (lf 16174686353) (lf 9371981942711529554020) (lf 16174686353) (lf 16174686353)) (node (lf 16577650839) (lf 6124994650483552600078) (lf 16577650839) (lf 16577650839)) (node (lf 2056403) (lf 8191291205416773091360) (lf 2056403) (lf 2056403))) (node (node (lf 3825410069) (lf 117659287601196) (lf 3825410069) (lf 3825410069)) (node (lf 94905178115550791936065562) (lf 1022438071625023508) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364451415) (lf 8191246159524894654478) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523817073) (lf 936857579513495608) (lf 8523817073) (lf 8523817073))) (node (node (lf 6375858191) (lf 131953475846196) (lf 6375858191) (lf 6375858191)) (node (lf 127008023060679) (lf 1130524464560963632) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805726957799) (lf 999880487445430292) (lf 135805726957799) (lf 135805726957799)) (lf 3227961))) (node (node (node (lf 1171591) (lf 3539313) (lf 1171591) (lf 1171591)) (node (lf 12550758563) (lf 15435874382) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192781) (lf 8560009903114404757516) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211023) (lf 792718200839471130) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436219409) (lf 139647037456462) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 1022401787203895308) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 7305604285601620901902) (lf 1794139) (lf 1794139)) (node (lf 136355885383860) (lf 990882084149461028) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 120409073868947) (lf 1144016568389681198) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341815) (lf 124804905009178) (lf 4228341815) (lf 4228341815)) (node (lf 139653010940118) (lf 8117243013746342936596) (lf 139653010940118) (lf 139653010940118)) (node (lf 3260681) (lf 1044957166320730172) (lf 3260681) (lf 3260681))) (node (node (lf 11476967587) (lf 8486529194683838267446) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 138003473989692) (lf 14027399367) (lf 14027399367)) (node (lf 108807456308923179341512744) (lf 7674539171474529533974) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342661))) (node (node (node (lf 1646725) (lf 3441023) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 1144040757645852756) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 76969840934924) (lf 1728595) (lf 1728595)) (node (lf 7584161841) (lf 8191246166121964421146) (lf 7584161841) (lf 7584161841))) (node (node (lf 10134659219) (lf 15033491552) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 1022405085873045518) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029675162) (lf 6125057700878335901710) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783975) (lf 990883183661121574) (lf 17114783975) (lf 17114783975))) (node (node (lf 6241624091) (lf 15301640238) (lf 6241624091) (lf 6241624091)) (node (lf 1556656) (lf 1130507970812559392) (lf 1556656) (lf 1556656)) (node (lf 15101304993) (lf 7010483405318030360596) (lf 15101304993) (lf 15101304993)) (node (lf 3227941) (lf 8560289163674697580624) (lf 3227941) (lf 3227941))) (node (node (lf 99517413531813) (lf 117660227125306) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758980291) (lf 5460875833932270125068) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803241) (lf 738672806287671318) (lf 136905372803241) (lf 136905372803241)) (lf 3490127))) (node (node (node (lf 11476787339) (lf 125353251864622) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 125358956118106) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726246480931749908) (lf 8560226075896518934540) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974931) (lf 8117360113933724549152) (lf 974931) (lf 974931))) (node (node (lf 98966248267908) (lf 16644104312) (lf 98966248267908) (lf 98966248267908)) (node (lf 135801968320663) (lf 1022438071222370318) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160135155916) (lf 990869989521555470) (lf 123160135155916) (lf 123160135155916)) (node (lf 1007707) (lf 7674728336952530599984) (lf 1007707) (lf 1007707))) (node (node (lf 6375612443) (lf 1008905279020580916) (lf 6375612443) (lf 6375612443)) (node (lf 97926681115941660810297348) (lf 1130500274633703462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076771388835266596) (lf 792714902036152340) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457327)) (node (node (lf 127005875314855) (lf 1026932871938080844) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724082829) (lf 666609714423037964) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133264657432618) (lf 936831191234347030) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p32266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41e4382829f210201b283ec6d1090e3fdc2cc50798e061c14545907d0a16291a836cba90e0641ac48384b120cd41ae58d85cb0b5e1a3c2b38ba90e0a41b425884a720d241fc83386cd0df61c1c02188a511de41e4321870d20d622f23a2c8550e8941fe4679066a0d341fc28f9068a0ff29ac2948a30a0db1c148368a7b11ae41fc842c517146141b658d85cb175241b454a9085095a049c536851f0d96190c38389e505121bec35086970532248c4ad8233068a3fcc0f881f5060e26f2842c8df20cd41b658d85cb17521bec35086970e0e41b48338b1b0b961c1c28686970d421bec336906d1752177c83d907d21071c143819081895a14ea83fcba9163619b42ef907b20fa1c14381853b095a419a83ecbd50a9e2da283dc12d019e01b283cc6a10d2e0cec1a08345060624e2836c50d0082010c45288ef060e190c36588a1117a0d041ec870d10ba215c400906d1189265e00985770892155c2ae88a9071222f4462837b0a4613bc7a7468f8d2e1a3c4cb90758baa1be25d4c60d0bba0f2c3374b7781a201b24cbc9970d1e1a5c37c85dd16ee238c473906696ef265c34786970df2177c2ee860d0cea238c473806d01a20d9a4cbcb1b0baa265a58dc6970d1e1be24cbc60d20ea19d402d80670d421c1c34789e902560b6c4cb8299124a07bc1988b7717520b2c58d50778cda0d9a83ac6970d1e1be4336812d06cd41ce3f4847aa0e31d7439e506f9ef21e4a3afc84d0ebd41b623184e9098541ae4309053208d05263828707028f052400a8146a0d3148c5165067853e0a740365065863a1d4c2655063842e073a828c70509c2137c3079050a0c3412c271861d08e611c411e823900411fde16182c120211f6e37f82a9027a3e0426287538f621edc404448b8fb610bc2a7848b034e1fdc42887528fb71f6c42887f70915417e38186df0ca61c5a824c6d52091417642887f6a07340e438b505b90221f7a82cc0d300d9415e3db87b0a0ab1e5c829c83d10453fb638083411fd9414634d871ca09f402c30e47d790b61f5a826c0c5014d412e30986a309c5412608382f2a08f0e542cc504581160dec1fc50438e0e0aec1a8832ea03b2004418901ca02f1c1c7b1832d1ece0b0416190169ec71c1c30d823f04823d8a3cfc84d0f3d410611485e8a07f20c442b87d88f47202c3d1503d88d2122239cc7390edd40ee317866ea0731a741935037906a17fa81ac6510e29404e38386a705820b0c80984e4a0671c1c26f86a7065d40ae81587f68fff216c3ff4f8f8e0e05041f38f8f20631c1c1208141065940be0328069037140b6328871a901f028c68847358e6a203a25bc0e7022d12ce2598069096d40ae428885ea05315a42ce50278dc21c52812cc7702da3cb2811c22504421632810c5710aea081280fc1b506c1407626186850bfd20be39c882f0bfd406e3ea88110ee9201e39a8806a033215c400501787ce404a80ac085027e404e1f28020a0230f8c1ef802088b31164400500f803a0512806d00110bd402e2b9857500411f4e41e87d2a013189421b83d301160fda803c6371f691ea623184ef09851e0e2b786351f691cbe2b485ff10621cbc3bd881f10ba0a1c2ce84270e191cce2b487a90f5a1cbc399877b103e20d4143859d084a17fa39bc7370f0540162cd90038efa400642888209fff08d413f4ffd84620a3413f4ffb8c2218041344ff98c2218341934f6f9ede17fa7fbc823107a1fe27fac4a500d93fce3868fdb04fd3fc62ff8805107a20d27f7c29904d13fb615483189fd708d415483209fd3049c0874fe788c2121a7f2c7ff10b61f32786c6610cba3c327f1c0c701553f8637e870d1fb60a127efc83d0efd3f7637e8235068a0a1c3868fdb8efe20f44304fd9815a02ac00a806102213f5e02182028e7f0c4c02687a110761cfa7eac36b0749168e02185a304090b860188221037a07aa16bc2d70d2a0b827e9c0430446080a7e8c46b09bd038e07280e30d513f3e15a83269f9b043c37481109f970acc1824fc9805e1aec07f4fc78ab619d27e2c48f092e1aa27e1c1bd03d2079c35e82da9f8306f40f44fbb808a3eea7dfcfb50c3a1c140a54fbd844608841344fbb86e20e8a7dcc3250386090a7dbc3bd077e104a7dac7070476187207bc0e101ed3ece1f0861c9f6301141e1806c9d43197c3308ea09f5f024c04a863704d1024e01680928ebb21543ae4fad8086081c004806c9f57010c11182088f83214c3e04fa9888a01b27d3c32103523e963d488570ea13e8e1a180a303493e8637e86cf069a1c327cfc3cd00d93e7642288510f553e6e06f80fc9f331bf41a38f831ef61c32398c4fb06f61acc04585670afe205c39887710fa23ddc2fe83f89f2f018425a4f958faa17fc39a88369f27216c3d34f91857a07ec18144598e5e2172229c45300ca11627c7c6a709c9178e2f184e49f1b1c1c11d832a9eef18ac7bb4f738ace1ad43148f729f170ad416f4f898ade162a7c3c6e90d513e1638283e109c53e0e37e8347026a0cd4119831c9f0304f41904f7f820e068a7bec38500413dee42e8f7990ae1ea27bbc08b04ad3dd615383189ee707342bf4f71879217a27b7c85710613db61b583bd0d720e2a7b5c6ff027a0c7242cc85b10b13da639a88629ecf138c353832c9ecb022c0bb4f6389c6178e2388473004117862f0806b0bc5) (ReplayFast.packedGroup 6 0x23b444e86d30066162c471856711221ad4152868b08ea230a3c7c78f11221aec397478f8dba222402e804f0152172c004820515de16bc019858b11c6159c35a8b8906060a8c15d88a30e0208d45ab88730c520cc42be8813102e206442d8851107a1e9c3b8878f063e095c0aa82d296af016c02c802d00622d5a5c4c88900b200b4002804f00620d6c1a888a304e2029443983311d523ac413b8ce096ff1c0411a833d06312d5e14c826b0c2219d459bc56303712c6e05485cb11da00bc016804f001200c402e8889040a2bbc59b80a90b9623b4017802d00622c6c019858b11c602a42d783670d6a159c144829910e618a4118857d102e21443b8825306620d841a888a2966f224435d872f163722740fa8d69188205847364aef805e00c457782d711212bbe019858b11c600b401881cd10e620c614c82709047184433a477f9fbe1eb23bccf9d0d151cbe017803105660b7237dc6470da607d480282848b3b216c3bc40a981521a4434c86f884070d4418140a9840602a4476872f0d76224446180330b16238c027800b00be03d42ce83a51061167644881cd10e60a642ce468f8ca21c5a2cec02d006219c4308826a840702a4027800900ba0812054c0a9113a1cbc346864f0cde19c42d28695000a013c004800b00be09ec45c83a3094e237410189030a2e1a3c14c861d093a090c212c3510609080e24a903481531cbc346804f00120174171859d11ba02a44768203160102a617188c30d1a00cc2c588e300b6001c027800b00be09ec2ca80a9120640d432885350cde043c45c83a5119a11240838395114e0dec70540a98d762244019858b11c6016402e805b05c6017c2ca8fad000a013c005803111121bec338829910e622e41d280a908491bee444805900ba016c171805f0b2a3eb40168005009e002c018861111720e94054842510e60a641354425846218a40e684248b3b0b8c39786bb11221a34019858b11c6159c02c8005009e0024018805d04f622241018b0111da07d43698647014a0d2458d89030dfa146c3868861107a1dfc4118aef0b3a1bec1c88873046218a40e6842511712c6e01886510ce21c5c14c835310e6228c19881cd1d512c0632785a68e5f1cbc48186d70df11cbe39788b895df190c1448299111221cc1a581f5046209fa397c72f0a2e14a446e84a711991cbe39782990df51cbe019858b11c621cc39788ed0db21be2397c629000a013c02c80a91112002402e8595040a1cbc41a889c8e5f017c005804f0b2a0e9436582310c921bf40168031069607d42128ff30492092c62644258d96192437e834b03ea337c75684250e5d20d636e86f8906300bc0188d771ae2165c6b4458b8ade162a37dc02d006209c2347c8b9086600b4018803307a2186c309858b11c6159c37d85cb0cda09ac43986290c921bf444482310bfe20c442b87d910ba1a3c21446fb8066184c2c588e30ace183c1e886490dfa19c414c8873111218a411885ff106a20dc41e881110c21f7c21483910d1e1b642d2468f9112192437e804f0012017447682050d960e5438688cd06760d141a586db1146227415d83028b171ae42ea858a84f709ec016803100662c6c2e585af0d1e1c1438186fb0c32185c3838aef086619b41358b010892106c273856711aa240c45188ed10e6237445c82330d96190c314850d07b2407442b87d9103e2174216859b0e1a09f44444b018b96159c38287030df61c1c453862711aa240c45188ed10e60f5411986430bfe20d441e88051172230c29187a895eb20f440c4aef84f600b40198b1b0b961a3c38287030df6185c30687070cea105c2b388d51206228c47688a70d96190c14c862707aa21cc4448233068a17fc41a883d10c21c3429188b895cf013483881ce8e8f214c3a34ac9896201b255dc85710861a2a13dcb1b0b96177c2d7868f17521834835827b0ce9265e4cb8abb141a13bc52a4abb89d213ac502499794f6282c27a8a4e90431e7c3c2427b8d2e1a8437d87030e0a421c4cb88211fc609ea410d00d12d2255c4ad89610a1a190c365870d10ba215c400894f09d2118c26183d9129509ee34b8aef0d421bec3818705210e265c410900d0aee09ec55d8ac904ee14f45d04ac98e0a1c0c29e8b04957741e48068705095a01b406680d1089a0e3c27f8abb04ee2d5c5cf8b9915ce2b2255dcae115762c0457a8ae78a8e0fcc5064821a01a1c14381869f0d2e1c1c10482fb040a007c00b801b029614f41d28821094641e2410c7050e0614f45828b37031a2d4213dc6970d421bec3818705210e265c5bf8ae704f620845aac0a3148d208680685670e0a1bec5aa8a7b15021b2c2cd882110a2217c842870c96ab403438286fb17122a542868b91210601b4068844d16aa153427f8b8ea01b12c45cbc45100d92e262b386cb0b362084428885f0a4e1c324cbc5670082010c46b890711de0c1c4cb86430d96223445088df03ea1434806859a95df421c5cb8365025a0344036803f00862bbc5c482771119421e19d9087211601b40968364a1170cec0688364a1130cf44b4508786761c0c35086970e0e01040218907114a0c2c1a088a0a103217c3cac8510f2941fe35a884590a2211434550798e0a1c0c834d0691516291c28e8a78a01b4034386506da0a61eb2835cb1b0bbe19b48358ba90e06241c83d906d1536)) (q (ReplayFast.packedGroup 6 0xb62856c6bb05b51d1e08487470e59413603e904ca15701f405350a981ce050a853c6d70e29429615383209ecb06c47b250a38af611e43f8881aa143031c055509f8fba201284ec4950975426e27e84dca10f089c0f7507d84561792832c46320c70f642615061852e0a54036504788f240e63f68802a06f039c087501d8e7a1e241494ffd8a6211ac26e4ff386f615ea7f5c0cf03713f8611a83209fbb08ac2f44fd9818a02aa7d7c231102d0f761ee809f1f5d3f0e1b583a69f5f1cac39647a987aa1ea2245c51909151cce32687329f4f1c148304f818e0241927bac6fd1fe53da63808fa6814b00fc052426b8ade09aa7b3c56920f91f6e19f87da971f192c7f045e38e0a178a436c0311f85216e0168fae90af0d2484346fb8ad21bea42ac6d1208d214e381903890a3192c7ee484d8e0e3d9a398c62b0e61212e3808f80909315a47b448478dfa4072421c703108521060b28f748f1f058c3c7483d8e022e3a418c6311061080e15d8202907700a483148398c823ff2415c0411fb1207619e8fea8f531bfc3d4431d8e020c722bdc5670af516662b4859883a300a40e841d38052074a0e7c029039d0e06015838086fb00ac1be437f80560dfa046c0250119042601c810883f300ec0fc41f7807607da1ccc03d07310e6e01e839a872f00f41cb439d807a0e722cdc5690b351f3e42b87ce8fd7215c3f5481590ae20523e5c85b0f95204642d881c8fe7216c3f9476990761da23b0c83b0ec11f9e41d882a8f0f20ec3c347c590761f9a3a4c84d0e911ede42687c48f371edc3cd47778f6e1dda3acc7b70eb11fee40887fa8fe320443f847d590221f523abc8110ead1d3e408874e902f20f481b478d90a21e323f6c8510fd91efe42888168f6b1ed43df482d8f6a21b23e4c7b50f91202e405882c8f13202c3c4476b90161daa3b1c80b0ec5000e42a80028f7721543dd472b90a61caa3b2c8530ec91a2e425868a906f21243454833908e1a2a3e5c8410d1517fe41c85fe8e8720dc2ff4741906617fa1ddc7cb077501363a1804c8e7b1d04026473b8e7a0132396c73b0099000e39680028f631ec43db88650e1917de2938347027a0c6c34486fd063a17f434085f70e1a426642e880190ae200426543198e020c62190c70106410c6e380831a863f1c0418f470d8dfa1c32263c6ff098d132e37f84ca89871bfc26144c58dfe1312264c6ff099115f62b3857c8aff159c2bf508f808a423a846c03f21193fa60208fe897531c0c5d4468f8e061a3a826c03f20992c062b88b00973318bc5cc502d8e0640b281ac7032069409e38190269f9b01047e645a38446168a84bc2211fad408e2b790229fab01147ea44b7808212da7e8c7051fa13f3e3838fce9f8308847e04fb981063ee207bc02f01ed08160218204840f010c103420b8086082a1d3c045074d0eae02283aa874b01141d243a3808a0e8a1d4c04507511c6638187188e2f1c0c38b471b8e061c6a38ac7030e291c76381871c8413010c10441e9806207a2270c70509c1137e38284de865f1c1c19744e58e0a139226ec70509b9138e38284e2813300b404c4095805a02520e3c575038d0dce2b9837281fb00bc07e40f9805e03e2056c03f015916b62b885ac9f3700bc7cd411180820442089c0410225045e0208116822b010408a40ab807e02aa053c03f014d025e0168096813700b404d40fb805e03ea087c041021d03fe01780fe8b1b15bc2c645918ade16422d5c5710b5516a62b885a88b4f15c42d345a58ae216920f3c03103cd07be01881ee83d700c40f541ed806207b21c4c03307110e1e0198386871b00cc1c6438b80660e2a1c7c033071d0c9e383832686531c1c194432b8e0e0caa196c7070659163e2b7858e8b2715bc2c94ead80623ab22c5c62d0b15412e382904aa043010c8104f6d80663db281fd03f0bfd42561a981468e571cac00140a5814a01fc040861ca12714cc0a3446f89a2051a236c615048208fc354846d08de0082848c6150c26021c8054f339e66165c76f4f698c86166a3efc6fd0c9210b43868f690fbd423e1b883a4a11b0204053508b8dfe1c044f150878c9614bc0518fa11fb60a1a842c52f0a5a28b2841c629039a094a83cc51b20e3149c53d506b8dfe1bf4545501d8c8e1b2c386426b8aea18540f5826aa01b159c2b48a9ca00b0f4c21a842c8a27401428b85131459401651a852914d93f8e7b08ecf0af23d3a7d6c64b0c8625827cecc751b46058474a4ac9895e2b226b4cd69140a13c45054f75829a05846144eb99d7205940b48c089d7336c40b08c809d5b015400881ea9d5730d46af816f1d2936a66d68c99084236a2754c04100860c2a736ce2f1baa063466c4e0b801a003c0a24d6989f613cc5274c4d8ad2191c36981f50b351e9e08f873e8e731ce43d34c41839a07d47544b898ae22e225d4c6d70d1d2e8675c8ddf05d23aa23b9c83d0ee52e7e34a86f8973300b4019844908392e467108d5902aa30ba5c7c2351ee92e262e586d916012dbe58d81f116af0a2413f4b1b8b962bbe327867090870d5c34747dd907a1f7240cc78f18660554712478f829a0584612447589221aa2054c1071199013e58d80a90b9623b42d780330b16238c2b3802f009e0024018805d111208143238aef0f1e227436981f516de3aac6b4859b103e215c42182d70b96) (ReplayFast.packedGroup 6 0x38c8ec51e58226478e07580e90d51478606180a6a3bf18043078416a27f179489f85ea883b10743038414a3bb1044201861ca3b70b0411f832ca3b304a407c51d78c12186c20c51d58c5a179a8e9c55d0ce947462f480670975473e066845aa39b18043078418a39704b425d51c98dc61c62184c3ff08161872180c3090d3a0c028e3c38f070e12d425c80130bb62b22419d0531065471607686a8a387031c05351c1838207aa8dfc6f5093612e28dec0e101f146ee6af816d1d1146e62c3838aa36f01dc04a51b5810605128d9c7650eb546c617481bb03f13f0e1b58fc30b8e0e2a8d7c075235b030405351ab8d4a1a6418351a980f2033404a51a7844e07aa8d2c6dd0605468e2348461149d3f0e1de8fc2a343097c0f4519f868608d47d18fa50639461e36d9186a33307d442b5197872212328c3c707056a1aec19686150d513e1e38382bb1f0d44be09580fea22b217c8c94949825a12d403281b88237154c08d473585860cb208dc11b09a2467c39a8a730d9a46244e289632326217c82e8107222a298239ac73503622a5a39aca97233e44bc8cf811b09a213342679187231227144a484e70a0e29044b18a6101461cd447b88f30db61c1c1969031229e08ec11f80ad0d761ae44959101133e2a840f691988e6b23dc47986a5056a0b0c160899f0d6e03d48cb91010c6e3ed432a863710c61cd442f87ed0aa212042198375082e024401083a106e5467e8c38ab2a33b032404d519b824a04528ccc1cd19c1465e07a80fd192235748cac0c30155046e08d8a82a3270d3c8c8c64b0e19463e0c68cd0a31b03d416851878236461c2998a82a3170d4c8c2518786a6461c2689184a30f461c29c518985760d4419451878a6e14028c2c32906561a743088716a3070aec1ab8328a303189c8af517f81ea11fa8bec0e702210bbe15282eea2f708c488f51798c220cba8bbc2bb0d5145d603080f89eeb192c7ba517185760d441935169825e08bc1965157839a1ad42be4f6b854a211208dc11b1ed545362fe83209ed7139c09b915693b30acc856428586a20d8208dc4bf13b214f42a08555050a27b447a88f11482046c4b14285897e4534374828515660d3c4b1428586a220147ef8ab31482192410181f106ca258c14480a3050927667b589d8a17716bc2be4f6b85c612fc85d411b9012415c8b68687068608d47b58759100a1f747ef86ff07b2046c88f824f1f5d27664e286e306aa1c5c31c905f22d2139c4ec880510121d6482b917113d945ce3628844a2e31f747ef86ff11ea23c44b18aa914820d0c11a856907b2028c08d8f6b102e093c141516f857a08128b6c34322d708d4425478985660b6208dc343046a04f41ec864d0146443c7d18431223e06a414380bd07620844149811b0f1127668ab813d13b241944e95169938a0d5c37187170c2227148b3c2bb064d459625f8500a2c704dc8b0c4630989457e1bd857ea2bb0ad42368fcea2b70f643268430a2b3194c2d6514da29a271454189ed027a1bfc2738963103a1ebc4039157898e0f64520514d938a42ec8ab8ab3150604dc273914d14c1455e1a987190e36258c34e861106920cbc407d0b7101e29028aac1f52091454e05183d3050e454639b85fea15f1af4857514f88da0cb28a6c463098a201c43189489ff31c6438d869d1ff1452e37286a8a2931af47c450d58d7243528a3c5f90985451636b8718a2870d4c89b871aa28308d488f513f8db216b289dc6432252217c7d050bb950644ec27389c51566290489e83d9217621724a4cfa1227a192c4a4513d8c923e8289dc50109ce271429a8a8314e6290408386d508d20f6426188030f2a41742468391072a2aa436f905f0ca616b419d835303e227b415482f2a273041c24451378c223f3a89ac107072a1232899c123021d44c615a832ca25f1c84558512d83ca1632895c6d303ea313482ad05505d944a62b486d31089449e15a8328a24b0cfc4f74faf8c9a3eba891c24106554486144911f81461934141511d8552412288dc06b00ce12f288cc0a30c9a4012864d0c90911445e08386d5222b118424451138c3609b2888c1070daa40f2887c3d901461934216510d85520c6a885c127022924ee1a4833f127544260648416a20f267c19989eca20b018c03381b8a2071a3434a8ff90e2d44064cf83371255413e0a0813f064a413a410c821052543fe030845ca1fb04d418d50fb856a0b6a87cc125021d43de0f290f58c6a164a879c633071543c6119831ca1df08ec19350ed856a1aa2875c07f015943a611d8fcea1cf01e404950e583b209a284dc3e12135438e27984c6a1ab1b6486a50e18e9e05da86fc36f070d437636f86530e29436e35b8844a05740ac24450d98f6e1f923f9c37b0c4e1acc23084790fde1fa457a87f30af6121c2d790d78722169286ac5c7219d434e40384c4a19f16942d586012046433a868c1c103cd433e7eb81bd0b1943361b583a2a197189c359846109ea0dec23c83f50fa61fba864c7fb106d431e1e785a4a18b08942f550c3844a3f5a860c0e71f99411e1bd9046a177406485d50bf87b211a440f88252032416c3fd84cb0862063424650bda0ba200a3c4c7890e7942ee09b84c6a1730d1c3d885f6a16f01f405650b581c603ea859c73d0f120a42858c5b31fe7189c7f9504789de411c3d450af83ca))) (q (q (ReplayFast.packedGroup 6 0xa82997c0d108b94b3e06692cea047408c102532d856e0082609cc1302de34da995c5e3027e00825bbc12516ed41be15482f320de0c62994c6e10d1d43b638390eca64f0f4c1fa43bf877e0e92984c64105051056984841514a9322e27084e308d614fa20ad30919161052992c71f152d4c8e8c9895aa63f4c7c7bf5321856a42b298fc75910ca3e82985d30b08254c761a99102a58b0aec1a890eea1e711cc26e4d71a1e61062645d30509f629ec1f08a0c882b04b40dc8065097a032406880c312924c1488284e709f629ec506870508d6039420c841509ba180c3198637092a2a441c58923146a007c98781e9258a264407a81cd1ae635c42108c8aa61313dc98444258576109298bd31703494c6e250917d09c54c66235853709b94c5e3ab886281cb04a407c91bd01ca138a987c019003a11c40a184e2a6134c3c53384f9140a4c249828a4f07c2139c9269315825a06e2987c4e7260a293c27c8a0507c24c3c26e853712914c4e064931180ee024a987d305149e11ac4a4530d98ee05bc6d2530589da4c12043c091047a021a985c63701261072984c72314c14c1e0e68eb09ecf0e542d98f66a60b13c452a530380d6019c25a51c581de4712980c25d0c394b6620f92d8a5ff0c2404a52fd801e001c09583cb00d94bee1e0806ca5f31f2402652f7878204b424a855909694bd62af81b8862b0b2c18a52f3802a029a978c55f025a12f2138c3cf25dd099e133860904e14bbe09692a6a5db134428051fd80363f5c10282bf23f94bae2c385e6a5d3005404952e787920e2a972c3bf074549a60f3926903d54b8e064840d01294b860648094a5bf032404952dd86d60ef41c352db878e12d296cc3b1072d4b5e2ea862d0ce14b568f18110a5a70bdc17e86a8a5a30f041d140c180ea030404a52cf880e0252966c0df02213ec61148fb0a5970f2c2b184baa59301dc42d52c781c24a5a962c6bb056a3f12961c007001e01b2960c005001a01b295ad2b501f14afe07180f888830ec420f8440a57b018403284bca5770f2c95cc0d108a90e261b68388a56f03ec95acfc901c54ace1b5849b07454ac603c807b0c394abe24c92aaa55b0f2c0938499096946e61e491b8a4c70884931409780c601ac04b8019070d0a6e318829aa557049c8be52a98182024a953c02d019201b2952c7bb0f854a8e1b7838ca5430184034845b0c5e115294fc58505c14a76093849902214a6e39e87a3061d128625080eb02214a660738fe8a52f04ac07c4f9780ca3e5a866c20f0376074a7cfc3bd21992b360698f9e8f1f1e3c5fb815118012afe566816702a22afa94ac26904de032c04a4b718c2a15bc2ba8b71012a018c06581eb04d14a4e2be8815902a207a7decfbd04092e9e03e900a96e318549494b158082010c8d54b0f961e2dc45d382cd16292bee0588afaa52709bc948826c943316c450c4acd967e053c56652918ade15d48d3528f825612f2946c3c707152c6609180df01f12c3e9468b19058e2c3a946c2c905962dd2573c1bb15cd2c2e946816302a22c2a946cb19029a2cfa568c0b5017a2b4255ecabd159a058458c4abd82c62af293cc00d00a2025255ec167157928ee1e09278944f28ec4fb837b144d4a2e40b87ad063d2a4e13b8b06951f04a407f4a03863605d4500c74f0f5d27fe5018a010b6627fa546ca8f151a16e45494a8f8b6616dc54752899f261e2a943c0150129407605d901ca50b005407d5283879e179a940c5fd099149fe2b78575045207aa851c62706f6428a14dc29b0ce949f62b78573071549ee405873ca4f315c42b98495074d49be017926e96f72dec59182cb175949de42e8f79063549d693a8ad302c22c7a93ac16502d22af2939cbd70cc22e8a938c223040949be0708077201549b61e6866d24d7034c22d512d8d7a44b286cd0d9088149a631a8f88a4cf0f0425c526586d60e2a931c1bd03cd49860658092a4bf0aec3738304a19f1a7434a8f8906d6433a92ec2c1047e0c9a92dc5ad2186169292cc59304523e2292bce35188a05546b652558c6e09ba929c141224547ce09580f68d5b1ab48f952518dae48d2927cc711d8e092c77d510981a24422926c62f089a032420c524b818642aa333c66b0cce1872924c52f0a36251a923c3e109fa1382809c6a72025491630d823f0482178a921c4690995490632785cb0cdd42ee33b81c9217545a68b48816a47f194491a523d86a6417a33cd0670cef19e43008676a47718bc224866e90ab15a442a5239824a044291bc6a7099a13647b1832ea46b0d4c38b52338dc21c62918c5370e3948be1a98718a45b0d4c8a2501389ca0f9c809522b83b247e2914c4d9202d489e31a826ca44b01dc195522386ea15ea910c5cb106945de3839176a43f14c47e8521d840a0c0a90dc5312135486637285a4a42f1714327866ea42b19448135213905e1dba908c53521b9483e57a8804a41b1f5440d520b8a661c52904c22903dd481e1e4838ea40b0a943e55203872a3d9a900c2b30d5147fe1198318a3fb1b9c3544f7f869a3dfa8fdc69d05b147e615a82d8a3ef07948fac63504d147ce2dc857aa3e309c413681d9047a0082896c63522594576383915ca3df31340fa88270f360bca8f5d1eb024e04447f4849305ee47a28f6c2f71fd147ae07480eb23d12cde0688b36a3d31bdc37a86a8a3cf) (ReplayFast.packedGroup 6 0x51361e3838e9f2b3e54993544b9f8a12caa24c12d26ad511e01980310b2551162859064a08f118c823544388c211ea244c46109115106224862f09fa0f8420c51738ad245ca236c6e908d9111620c8445083550fe30986a8a87b4cb4354543b8bf61a1c18c54398af20df2a1bc4b1094e044aa1ac1551875384e2d88e12a8670dec99354318db21692a17c18d1a4d50b63268816a85704ec9fd5429829a11eaa13c043008a16b2a12c13727b1508e2929064a7f7118c9fd483983ea20e2362c12f27b518ee31d85b70d8a166aa10c027005611faa0fc13d27b1507607180fc8f231fc43c8541b886e4c9aa0cc6bb0f11505e314857aa68f193c9a3483788f21fc441b54158ad2191440b486d90da0b5aa09c46b0d51504615f8020a81f1b9c2d546ad86f61ab2a06c38b08391dd600a80f884ab09540bb874f0ee9502e3ff84c8a8131eac26494078bf2211294ac1e527de006494a54058ca61b7c2d3477f8efe447aa01c701100620244229057280317ec19053ff878e0e1a9e4c4ef27914ff636885b1217f0e5485f8854a7f70f6426453f99d4e33740cd8dd8a7ef181c30d826ea7eb00c40168266a7e714cc92353f1803200740a144898d8e1222222c44507154fbe87b912d07920e1a9f6c6230c4228520a5c01d02953ece3178fb29ed71b247b553eb8dca2c029f4c08b0c5609526c1cd831c82055462953e79b3a31bc0b08e8ca7cb447c9ec90190ef5373e315881699a7334c0cd8dcea7c7333c6e5819b1d1d4dae0b6816f1d1937ee66c8dd503363a8a6e4cccd2672380a666c18503023422651cca31d0e37240cd8ccc99474dac6fd818919454f869ee816d27bf34bc6b2819b19114f7661e8be30336303a711c1571c454f6e11d9130a7b3118c29283d909954f5e29287a8a7ab062465053d38b6e1bea809d24520260cb20eec6bd03b94f4655893cf954216cc55453cd8b722aaa207cd871c8a055462c44018802103c30e53c988c64f229e5c16302ce302a9e4c3d509914f1e9588094a78b058c0b38bfea7874a5403b826ea7831f2c40953bf8196026a9dec6012777183c209436d86da0e327ced3bb277a05947ce53a78db2169a2c6cd071d1a060470041dd8c663e240ee858c9cf74efc73d53a1a7424e9c1c3500f8032403a617ce2102b630ba9dfcc51029e38fa7ced3bd02b23882755cf9d1d5605940b48c02a77b35140a98d58a77739fc6c3814d1c894ee602283a10041431e25c9267218d4ede0669310a76b049c08853b38b6e2a7a867c08500ee10622d0d1c502890dc6353869d219e161c9d985a106e21e0a9d9d25b0c1e0dca9d8c2db16323f2a9d7d2dd1f120f0c92c5033a066186c27053ad9fd2128a9d5c2c126fa0cba92cd2590bd23e229d3d3a100d60f249d353a9840a0c029d3c1e70b194e963128254a7471bfc2318aba9efb4914809832e83bb07747be53a18b2649640f3539fa0a640a29cec07701314e6e15a939b01c20b6a9cdc2b523f207a403380f905b54e6614c93978c6219d29cacfdf0f2d47ee34691faa1cb08e4872407fa16e02b403f832ca7270f84317904ea7230a2433b538f87ce00829c6c47107ca1372803c3e1200d3ea62258fa8a7173de4190515187b2454488f53898c624e1e11d8268a70b4df48ed5383846a191c945c7012515420e1189082a7031b5c38b505583ea41549bfc5b31899459e11d916696df2dbc5c453178c9614bc05193170e19486e235921aa34f18dc92a91a704d94df600b801b02894dee37e864b046a0d1440b87ad100a0c8434484c8a4270a34118921304a94de600b823925294dde04583371889489604c807924494a4e31085b125264dda5cbc44f172d4dde2d88c4ca6eb0a9c19990fca3ff0a9c19891fea2a719348a951c7878e471a8a7c707229d413e383904ea17f149485f51398daa44e289dc6fd227511b6383846c9ecb13e47b2531f80c246f28fed02123f948a6296931e96e3180c5b84f7f8a5a3dfa8e8c3cf23a147be36991ee899b133491450b98a4e42e2823c6b3208d09ae301826a90db0884436536f85524dba9b6c65326d92dde0208b76a5670f2c959530f87ca4c3a59bc129166d3f0e1e48fc2a37f0f3c8df411b8a12046a88cc51922314dce1e384b8a5d708a4975534984524d22965c12d2595021e1f18086a59b048c96652ad8aae4ab295dc56325751ab631086ac90ab191442a51ed81d247b290bc62d242d468611391a0a27b14bc89e48498d9621229b8c6dd04052076380881c90871b8c42152a980ea4aa2932c12923790ef61de9264a4fb0f1c93e50f78d7a43da13dc60504f5425e0de90969fab0ef47ea4fc180623f029b7c23306820c629b6c6df24b54dae0c081851a014cb615c932ca6d305846c553679fb6447a9b2c1f10605443e292910ea6c71b5c81a53618276131a429c35310a54d7e0518cbaa6bb0acc857535b8baa1ae441a53598dce16b29abc3cf09794d5611381e6a6a7033404d5351879612e2975c3c925d545260f3914903d14d3e03580650c9e0a829a6c6b90b194d2e06390aaa693161c0f553478c6219ca9a2c0f901fe005496181df01254d0e0659310a68303440dc533f825a2cda99ec01307154bf609592fd01f14cee0f4801f23714ce60c48ca4a66f0db41c353358db6128a566c22b15994cce04280830c394cc6069822b0cda)) (q (ReplayFast.packedGroup 6 0x57c0ab9072a813077c2f34815a6fe20548584ff18d5e3fc29a4c2a908c61bfc36486af12b645b4a4c87ab0a1245cc86e8a94a5470aa437f813d292e4a06a049280a4a718c433851858a12445a881c85f29522aea840c64f29254196a528a6c9e3708e49a4437184fe0dc44de49378d5e510a1b8c93706e209fc357905f1ff246148818509025e4194a318a7b152a1bfc23191610ad2200c78d8f6aa0cb52ec1b84f1b926e0ad416f837111be529c370915c978f018415044c9a032118c26485f927450dc654d8371097e24dc4ad834b260a14045e3906513220c3478d5065a1d20ad47e78329045e419435e82db24ca0d82832c923260a1bfc5488a350c525234832505581ea36c27d6c6e524b50dc653d8a9b04fe24dc82a9081132203d44ad834b13220a9446e88df264a18b492e92532546008407e8d97066e248c877829927120dc4a378faca64b4c9454d52a3858604fc194505594f6420454d86c9126e1c7c5488991152e0c34152895b0696415454a85710c9e4a8ca3485071e354a8e4c88a910e0e401c7d98923047e07340f68ebaa1032a6c49b8fcf045e1b244ad834b1fb60d7a7d6c6c91322256c7d68a95061a0d2c0fa870d21020bb27b8c29927110e0e896929527de43dc0f2823d07063dc47ee806325454f069e086aca29711ac8a554c1a1ee4fbc89681e51ee20064031822b25454dbe19a936ea97f1a3434754bd83ea1eac3ca82eca9730a648af54a38036050a3e5c0f50f96528aa52c52d222d24dea5289e5297209fc49b54b9a94a0cfc4f24937868624da9cfd39f0ff152c623584e529623f42a52d4a5297252eea2e94a6a97309fca5c89bca96b1b24a5a54b993ca2a6c38f8a9705521b24a5c8a9b24ee28d2a5cc33512460a641af54b78f620c82a5ac1f5189a1bc417654b38b6e41b640e906d189952c61f08506a33308c48cc54afa35e4d2c20c54938c5a524aa56c235292152ae11a81f522a5529684594a513ca518c2808bc704fe1abc4de8a7b0d92118c09d884528061eac94054a98be21c32a53c6ed0965529613f89bd05522792940d2810641528e3c582d0a17b041c2908137207a42f42624dcf87a6373a858c6af2161528694c84a2a93f400c143549d844a0822a4dc1f50c75526619f82a90e02118c09e9497099617f42fc87791095525e19f82a9027a500aa4ac527098951ee2fc84c8a8b704a40dc54518dce418e0de9062a80f3f0418353fb8dd20d54a2d539b80ee4b829c8c351273549de3248135068e14bc93b870c87f7022c1bd862915ea1f4c3b98ff307f64fa49b2c5af08664e427c3c46b1f0d4cce9998142a0e71abc23087cb20e5130e42288030985460e23d90390985457e313915f1fe607242d78ffb0ce13fc61bd84789b4f3e4c409474985660c0a158c13d0e0245b4a0187ab280e132a149c7dd0cea10cc887427f85c63fc454d86c30e3e2a5c13f833b06a227944ad864b026a0a4c536852d1f32248c14c836703564c5c51a4293826a256c11a8a9b0c96120c51a946f1b4e028c98b91931f3221440d681af10ba218c10882931ef21d5c3c2832103521d2415881089fb7256c1448da7953628d4a37911f1fb6464a13fcff11536460c13f89e52736264407a86ed0966256c1a7939b0e3e2a5c46f88dd08d6369c3768365082a2a3c81792f11b45369e14e86e927360aec376830506062c6408590211b1a419c7c386f10d7e175c6d3427f9fe22a6c38f8a970d862a6c1a3827f132203d41998361151e365a13fca9b068e0acc1af82890532256c491864b046a3e0c7cc87ad0a5a3f7c536827f0dd24d92991c1891a05460e7f88a9b0d86458e83c9163100e218c9914ff18dc60d54a3a87170e32417c54b86390a122a542db8a351fe25174536846124053fc61aa905f152a15a43718717146a18e4a3a8a9712b629ec37f83d928a227949629183124604bc118862528c63fc49fd545194f61b8c1aa8a3520be2a54a3a8a9728f60acc181946303e25144a15547b862e51eaa49c5c50ce1524632683d3105d523e07882d6a91b2014a16c3d92859522e37194898a721c628b1ca7b20f2518c8b154878c2209b29cdd0e9057652047e7868d0dce4974194939b0c120b6c8118b1906014e3e9c6938f09b921262d98848a90b18c41365483a4ba0812a40d2c505763f2c1818b1910d951fe1538235063d51f61f09318a8f7422c3578a7b13ca264451a8a9508c60a9ca0f9173100551e60678223054151de7f8941ea8eb1b8c1aa868ea8e7283451a8437152d504615e9410a5470254133436d86da4a8c27254658c4e5192a38c60f28d551be54d852f146950ee154911708c250ec3fa546d88c244a689487aaa8d711ac29b84e4a8d313ec5065467a632183ca2b42df806200bc16f52318dc248c2a32c37b0d5e1efc3f6915f03920b5c0788480a29f1a7438e475b8dca453a157c2b1055e1cac3ad81cea05307d481450658a4641928a3d019228d50ee3808f79287550a60a99428a0e31b9c58050638442081222cc45920c528de8388a7d0a4a28daa31d30514f551861e384bca8bf050409f900aa8bb1b84a2dc5370e313dae4c88f6b13794a269449374a8b304d48cf54578a6e409aa1dd43b15753a566878e0703023a52a2ac1f10c75514e0b68c1ea8a32014829863aa40b1b24902544589d25112a27c6530b49) (q (ReplayFast.packedGroup 6 0x1b2423184f125452cbe35782550d920aa4380833f026a458c545921b14f21184597850928012cbe12a833f05521b248b18a8b243629e408384fd0dda0c5c1719247213612dc239814300ee1a2c130943b0a56291a130c4fd24360f840b9817104c203945fa468b820e118435786c905521c045978c1b0d1641cc82b816d21f920ce2308832a9ef08d43bf8b7ea8770cfc35786c9287553d62b49442a9e714cc84d54f189f6288aa00d1170fea3de4a0054ef89e22a2aa76c1c3041553ae380833f2886257aa74c22706cd539e36482a9067a20748b1812f27e629aa09cc31f02721caaa72d2b10532498289cc5152271538e154833f02f20c82a70c963148206c4a6fc0a30a32336aa59d4db296653769448934a9b74a244cd54d9a8ba0cec37682e3143a258c554881525122a844cf914b8d7a452a967c733103947de14c90f703ca47dc7fd8831047a4b3c9cc529586f6535a7b2c5c50b1d280609a90fd14023d927d6d02f25e10e8694a93ef03ca53049bc861107423eb27cac3d31f29535e21a9326a1fb0aa419f90fca93f07d4a4f937ea07f0f4c81f544f8ca6169ca2781f107220a1c21794d5a0b61e02a69ca83150228c44ab80a3293608d40fa949ea9a31c0c37084a3024e478c08752a3867e4a8a5bfc2a916fd533e29a9214a803500455d514d9ef240648a64dcf8c92373aa66c43d1439488e33984130b5e488a8a6d14d099553262b386272855531e52e937f129d51ee307841aa8571c043258235102d458e09d87010d5e118c8b1510d8c5e11241e783c7277648ea22cd4c30a4611621a0c10714d50956390825506e2295212ac71f0682443412a8a83027650ac40e8962a8571c7c364905710ca530c52042558e3e44343908317097e095453051a98a0a1592886d10d299e04ec1a086c9055251ec40e894f12961abc23184f1280650aa886d10d06660cd43908317097e09544c3891d053218c45148649298e21748d483e109fa11249878413273219dc8dc8ffaa35318c43808a0523520f4c0f28a590ace189c7b78235129d531e89e8a28a21b531c886947ba0ae21943d788070f560d0436494cf299213c409d94cd08c651ea886c3412219533e390831704aa293aa66c7210d920aa438083170d5e09542318844a98f1c8418b84bf04aa1b2415494c6a99718c48d454c9949e530c51451a98532099c7fd826923524e62a63d277145153162db8854a9871924291870ca21b04d488654a98c9214a43865289a51251a635782a928d151be9cc86710b9e2e5a9c9c64b294d4d26303860f0ce1438687087aea2071c7c4cf4b33866624d212ac27f04aa2ccca544ff58c22496a130c4fd2136098434986a726912cce1a0870905c60d64599871f1fea0a6448f93930a5a041c8cd85591c112cce171870906b20a2415486c92726466c5998233068225449b783350c961eb46fe8f991fbe066c1414b338ab21bf436486af08c2529429681070fea2ccc55d4ff586820aa437e86c90d5e29cc2968461294a1fd482e910284c34d442b24255a8de09fc38f94a904aa3fd212cc25904c218727fac28906820aa47fa8299121208d409a83210f5a52ee7ef911f12353fd614482a912c608d409a83210f5a3f7c88f8a4084ab091438f921b06821c24171835904aa0a7414f9393036a467419a8c67011622a44538ff484ab08cc144921b143a18ac1b081ab066a022c27d813504a952a638482e32931529e324894aa9330d641af546fa8de278aa4bcfd306cd524e2248676a91b193c2d4547185320d9a419c56910663132a37c3410d924e4c0d5813512ae4c5c51853c9a0a631329c9c70905c64e4a9e0c5cd0dca193c9d7c39f0b494e962248564a7270d641b048378ace0dec41b517b851a45ea1c2c63320220e1401052278476489a9a4c12b05b5044e0918112a503028c2978d10870b0e142095219866e42f6118828d27d109fe13f837113794196051915a85df0c341774fdba8e2515a53ec1372791215e357856727810e0e27884630d9242f211cd29521ee0e0c11c92dd26d91ce611a833501160a3418c873927490dc61b88fdb06e21abc19d86c910ae419453e89e5269229ea53ec9e714fa1c0415484630276458e27894032501452e370853708d6515c90a90dd0c1e4ebca50946aa0cb0dc48328fdb86a63f6a832c37106761bb47ed89e509660aa429b94b121ba04bc4ad881d0f5a1eac8298795296a2a527edc85715353dae2b8914a90af1c2499287090dfa0dc419d827f0d5e215c506895b0c96419451a946f227a028c1e9886110be2bd43ee90530f2a10c41c88fdb1522458c54a8569296a3dac62651638c9e1b942e285a49fb71abc9bf8ff3152a16bc327921890af1b2442b84bf22c5215e38486fd0d920dc419d827f0d5e52343838fdb14f6256c548906510ae51bc54a91930ad2218442f90530f2a52d46268a351ed71a242d791991ed644b449148578ade193c37285c51f6628d4580822f03e2215a7edc371291a1c24364827f11be29ec4ad906528de464c430905326fe2a544ad864b11ba1c1c3178709067615c432786e527263ecc51a946f23b608bc89e80a324b63f6c43083910cea44563ee8433085d41963648a6d20ca14b482e9114a91b1c241b8827f06b151a618682d181ea0ccc1685443846a0aa436486af08c221143d5881d0632) (ReplayFast.packedGroup 6 0x10c23e8c20f15cd1e4608a810f0db6478a07bc12901ed1e1e04c939d04820cb23bcc4192686488a22fc62f08bd1ce61db94388e6305849b545fb847e4eaa233c7051f65119636694a887f71c147b543f78d6646021b8c6b31fe50d06314915684c316bc2d985a5155d08e63178670839705dc11c81cb04c21bb43289457096509861b8857702ee08e40e5865704aa1b2438085430a661c9c86e902d10d20cec3ae826109f60fdc11a83410f22510c2b494db026a041c8fb881d124e1eb419a877320de43347bb434187ee05dc0e5902d067643741b882390ca2515c3bc8a7123ee0d0419a891e87ef05dc0e5902d0676437411c83710ca2515c35785fb29ba0cd48fb890884c305dc0e5902d0676437413082390ca2515c50d856907ed0dc60bb823903961944a2b86ed08ca05dc11c81cb0ca2515c86e902d201a0cec1fb84fb07f653ac53741cb82ee08e437683710396119629984b283970dc40e5817704c21abc37682a921ba119423385fb067a0d04a6d8aa929821ce449345fb85521c044a8896128da43f2233c17721ba0dc40e582610dda1c0419a833308ce0cf42fd94c10ef253d4a6d45fb86e21abc36482a90e0224ac493891f0b6e20ca233c909298224d2232c17721ba0dc4130870114362504a7c8a08874310dc7ca4371839605dc11c82610dda0b8ca2e9457067618043078653229651ac09794b329b1072e13086c905521c041d0846506e21c9427b8a1d1542072c53943a182ee08e429b83a088cb08e40bb87010a66437480683a1067e0fdc27d83fb12be510c53743fb8d920aa4380883708c229c440a895087ef09843808941288628221d0c26102ee437437685e104721b2418b82e328ba515c235833b0c02183c27294d9025e4fc485b93ed071a0e841fb900d0e02257c54e94ab14790fde1bd85b91a363d4c0cd92991c1d0e863808a1b128227ec11a81f5259d072e2308836835f189c94a417784c2095409c8371144605dc0d7813906e21c9412a8ab303962a9c8fb8b2f1349072e15486c904aa04e41b88261144605dc27b872515661c0441b846114f2291c3e88631035f2804497417789ee1c9455986af06660cd44d2892f23ee0fdc553881b06f6189c3ea94d7148d04e613086af04aa1b241548543120a240451184fb0742195c393886710d61e1c19f8135165e26940e590fd0f5a1ebc57a87730e9e0fdc4978233011604e47bb93e902ee2a9c10b8289035e42041488341155d0fde318829923ee457c55341cb84aa2cbc4d281350742098451186af066a24bc318829923ee2a9c5a4915e82730cd411984fb0d5e1c0441b873107f6119c23281cb0f5a04e21d0c25504c2288c27d86af0d920aa43808ab316860e8453c846110ae2a9c3c889a521fa1eac3f6884508f217ec1ba83f721ee24ba3c8c0f528d21e4449b43f78116188c3d687ab0fa61dcc42293e90bf219841fb43a1968609541308a23156613ec37682e321fa2cbc3d689a515ea1f4c3568aa7074224bc8048a4696870954559826114461b241548701062e0b8c1998335134a24bc19f813516fe29e42308857154e4fbc4b4835927e22d0ca214b7f84aa0cd44978333134a098437682e30742095409a826114462acc55386ad1693204c7c9881d12d10e8631a83a08fc33ae47518d6502de30f21a0c6c916fe0d043d686f127911de6597898886830aa4a5e8b7e847342245fa82390fc209842828d69211208e45fa831705c6533c0a38341026a442c6e0423997ea422413082a904722a0c50587250c4609fc3bc868508c229ac29a8a3112ae43741e9813527062a023bcc2610a0a35a411c86af0d920aa43808317028e04d487e8b490ef108e65fa908904c21b24154870105c60ccc19a823908c22a0c535872504fe28c429a863f067e4374a6951638faa506a11cc6ed1ad224844c68a0b106e29fc31a8238a113095454582550d920aa48449162a633515c3078ffc8fc31bb4130837109661944994921528ae28c419d85091416265c4ab8435223208d43f087dd0e6e203488f855125cf0a24944c1ab06cd45ce39b87fc8fa3288c27a86af0c4e4a543e887bf1fe642c42d78aaf0dca45ca41bc6af106d45ce32786710cde169414f839f08a941ce1e5845484c30984597c33f25111a2e2248419083a47341ef92e72475098613086ed17ea1a2c83983710e4a4c644c4833f026a06c459750738d162fd4130870120e626344c4833f0a6643744cd94f512691a2e13082551349098637682a904c20dc4392868b22e64c6419f81b1026a2cbc4a8881d0f5a1eac3d790530f2a1d5ca5a8a7121ba14247d18a2ca6334fcc1f0853728d64c6490a90b71f5a53829f9ca3112ae4a8e0d881350a3220747d28fa2a2e709841b886af0d92118c27492a28d1709843454b2f88c244e408385150ffa1d640d1468b86e2095409a81b112d220743d78757148e14647d1445f889219d2130cb2f17ea41cc130845f08c253cc5354261965e2fd483986af0d920aa438082610a1214cc535833f026a5002130c6af165e2fd483986ed05521c0418b82e321ba539ca7d93f309fa426c09784b70d3611cc38c8143067601dc083868b04c20c6ca1d87ab0a5645cc51f54fb8e022a044ab94f9867e53d2a73c6af05521c044a88a712252539a839d21b299e14d481390dd0c720cfca694bf58d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x7ce35d81050262287c31389650c9606b437e85670d9a14b48c98861102e0f4c52241318d7629142da89f112ca192c0d686930a5e17fc53b8131223e3f7c4308fa102674e444e341318d76486c54c85b513e21a3409886cf142a271a098c1b10a5e1aec4b280a30b6a27c432581ad0dfa298c47e88f9051e04142b386950d1a464c98b886110c62164097813302623f7c3ab93db050e069c49681f1042218a4145881707ae28544e3832d23b646640f981030c222aac395925b27d61cb41c885af06f210ec1dd45ff948a0f8438484830d9a11944308fdf223e0a249449317025e139427184fd0a7d16d635d89650dfa298c08285670d561a5434685b514ee1b34230852d2326217c43188450eae0aa44e381350d0e29122dac6bb035a16d44b28a63026a17fc543921b1532291428d81b1262e3e8c340938b0ea117fe09a852709e24584404880720ae218c4258681232516d635d8965035a298c1478105143e29141edc6270c961bf42b380a307a6524429787431ede204c82d877b06e210b49b2911e855f18c47fd8674835b1aec2da86bb12ca1aec0d68a8714c613c435d82af138e1b3c11a89f121d20cec53181ad150e118c22c8a44855f1aec11a92c513e106b635d868d055e27c450a86bb051e06b41ed8299125906b635d81ad0b6b24b41edc23112c906b635d82af13e21a54117832d064e0cec09789c70d9e17bc53188fd11f223ec47f828f0cae04143558691048a18c49c4826d21ca29140e491af202a44f47da886112ca425c3278af5262e028c555857f0afa06b40fa83790b6a407467242af8d76383a147c6bb0d1a1b1450a89f11c1e0a3c409871d0d762ac431e8f9310b21a343628a1513e20d1c09a83210d021c342978a44851f17fc38e86bb0d1a2ac47a98a870d8a28544f8810514c61c8c54c83470c4223f447c86fd0ace0b14355857b0afa0dc41bb8a1f243629dc52286cd08c21194430885f1fbe21144b28235223e45eca15828f07b60aba2ffc71d0d761a345588f53150e1b1450a89f1020a1c8c54c83470c7a188437e85670cbe259411a8a45223e1cdc43285ff08ca0f4c7c046c58d761c74558872315323d4c54386c514ee486c50f89c7148a0d34367843707a614bc7f9c7df1f9f028c4b246c58e3a1aec4e386cf1562298c37e81050ace1aac2308a450a520d3489e810710c2217c4318fdf108a1d5c15489f112ca028c8bd81a90d8a24b23b0c7610f413ece349868d27593e569cf848c9f03287c90d8a769eef13c48b04f538d76298c38e81050ace1aec34a8ab1148a18847a989f112ca0f6431f86fd069e3ddc9ec812f27b60cb4496822f051a45427bbc6fd100a201c40b8863045e44f48b889c69ea70f6408286210ace1aeca0f88052856259275cc50f222120ae2308f768f9f20ac689471d8f9e3d4c35d8ab11d722a1c7c08a450c7e1c727bbc7010552041c36a90c88e3b1aec3468a450d2653cc54c8a630d2a25940518f7713e22854193832900fe271c30883490e3a13dc2688d0e9eef1aec3468a4501461a4ca798a990a320d0c11a8f77138e3f2c3a4810103e20a1c3c08757026a06a27c0c6bb0d263ae4543835306aa27c44b289c7148a3ddea7992a315313da60838f689d73041431086bb14c6159c34686ff148a18fc1ec89651d720d4c4f8823528ed3ae631f86210ace3ae454c871920be14d455593fd14ed3d3636890be9d7318fc75c47cf8d76259435d81051ea61af45228ab10c82298c50f837b0c4210dc1e980a3124a2a1c3e79119085a2a64284852b14ee437498c84a50aba1784555838f0b623d323e7c7d90f9e13eca0d4925924a4f5a7b5c0d308ad3d4e35d8ab49d731bfc1ec9445100a205c1178fcf13e2383e11a89648bd70f0c11485ea9a370f842724bf5864a413c9e181d920292dfe334861c969320143ee915a94ff405c2aa901294b310cc9cc4a1586a2520232dc651241504e627e8f84820b1af435d868d14b22a8c082827f02722a9c32d868f0e4a2a82492d09f221d238682994548cb70d4c1aa8b4882731af435d8aa314b20414390827e820b1af451e895f0d7a1aec5518105154e1b0c32d89e9068e1924297870d10c61d5c09a8a590272270434a868d0d0f028c42881a903e20404183465b8d7a1aec5518105154e1b0c47388e314b21a54349865b0d0e29fc84d8a152722404c4e0895f025e0d344708925147a4c5c051852f07a606ac3ef843728e22a82472c71f1541238647388e320262854122808b273a257c51e807f014614bc5f946878d8613c4293813722c2201c431919312bd196e28486bd0d762a8c0828aa70d8629649c889c112be464c42f885d20ba406488b8a6f0a6229fca128a3c820b1af435d8aa314b204144f491430a6a14cc5378a7f07064e444e041058d7a296435d8aa3039627044af868d147a1aac082824f86aa1c62082c2350686193405188e111ca142429a853314de29fc23086c70dfe0f6409e941f27ca3e0440288031012500c7ef87dd20ba1d643438287221e10c42448fa3285a08441d88105049e196c80e4b499382072c4f44b4394c2298c2dc8a58965f16dc2d88aa2920b1ae44824ae78baa19da123c24707f1280621a83d32195241636b90748b8749ec2e1490180fa050a434c2992909219e1aa948a90af18bc4e748378446070c7eb48338fba) (ReplayFast.packedGroup 6 0xdc41fb85bb0de213ec2408479148203cc34483d31f5e4c9c17684390fa1091e4b186950d1a486c5418a4108c60f6426580a3086204bc1c8832d23b63fd20d2c1310346216436181a513aa091c4f18463127a0d3c2788458848f068c0d288590262211c13f89d50c921b0c08286bd0d561a5434682470c5e112427e921b07c224f44ef8413232611841ba83bd10be3d9c3f689eb08fa193c2d680f1273221b2123c1a3034a2164098884704fe275432486c3020a1af434989cf06f6091c13989df0a6213941b683e7127a02b40518d1884e7273c09881050d1a09ca123c1a50346273c42c8131108e09fc4ea86490d86041434682470a62277c139c4611ece27ac32784fb0fe5091e09781a3034a216409889d5139e0f4c082837b0c4e192436186fd0ace1af435593f1071a091c48b83d728e20a6440981ab1e0624f44178273262d091e122808b273a31e20d2c131108e216413f86c30dfa04142b386bd0d561a54346939127260a0c430885f10ba2bd40d2905d20320fa4313837b0f5242c41b883f707ae16bc123828b135e28c451f891b294a193c2d28a2d0f0e0ef4298808b18f10a2e3ee83d301463ebc21888fd124d091e37e894b121213ec12342839f42464c49c41a5a72604c4423885904fe1b0c37e81050ace1aac57a8fdf20a606942fb88bb117a22dc45c89fb12960d347d0937f0892217c42e8a3f20ba193c14594a508be17bc9cc85af0b9a0a24518891b282e419c9d1862904620de41bb811905560ab42be8f6f1eea0a0c10783dc834b4e4c9c88131108e216413f86c3063643a49ed823b0c6251c414c833b025e06ac0db826d0e1a4c5c03b809510ba218c49c90190eae3dfc9ec81a51c1e254218dd393272204c4423885904fe1bf408285670d2a0c6c4848941127218a47d0885f10ba417480c94a512a2486c4ab83d922d24f6218dd0530fba4e4c9c88131108e216413f86fd020a159c346834f01460c6c21883910ef221263148fae8ef31b0c489891926fe249c32785ad08be07c41448b8e863704c4361919310be4174051834f1fbe2bd49c8884710b209fc2fe85ed07a20f6488f87791226248448c94a506351de634a807f272204c4423885904fe1de44d58a0b294a28243c3853117e60934684477985121a5403f8131108e216413f81050d5618bc22486770b5e505c2be83750492104c2a98d088bef4e444d745ef8d26041435586910c5e112427e921b07c204e480387790c52247a2dec4611ecd0c6e90d891e8517193c91d42378c622fd20d1c34702621b0c0d193930e19068e0988849068e04d40d1884710b209fc08282c50d56218442f885d10c62bd43e987ed1ef21d5c18e85f71f060c6c11785ef0bfa08dc3448dcf0b7616f4145837b09f60fdc23f942107f20fd40e780f3017205843ae873b006e0692145c105026216e4355890912820a2c4b14dcf862e041435583710afa072434989571212250431b826f0272024416b80e1028521260d181310d86192c11a83450e1a21747bc81350639068e0d183351b9e0a641448131068e1b0c4848235232652ec43041a38262211c42c827f1b9e04141a383170d861c2434a868d209e117c9c9864f0e1a3d4c430886320a61d5c4248367293207c40d583070202068a827c13110b2373c08283470d861aac1b381ab066a04d482793930e1a21844318af50eae0f5c0d28941014627ea827c6c3121224648c984fb28ca217a806c64f0c624fd4a3743db921208d41ed891a9f030cd44894f5382621b0c1b38961035604d498b8a3e9c1f486c51880a312ad373e0988859108e09fc12a86c30d2a1a3438f89c51c1e217c82e8dcf12c629cc2448101060e21460f888511dbf028c52041a3826a068a707c1310d86464c4b14dcf90ba4064430810512c62904a0f8a83243628741e994c899cb0a248a048fd8c9e435a47cc6370825216642c81310d86276c47c891d1f32192c4a748f982622194098885913b60d1c361894f05320d9c51481ab026a4c5a42cc1310d86216487493db067604bc38f8a6128e2253c0d5931714512166098885910cb1c7c5304859820a2474314884714aa04c436186fd0ace253c9c8864b23260d3c11889b310c2205c7ef9053298e193c42c845f224228a242cca0507a628a2423c721026120ae29e8f428e3b483494a46c586860c72343c52f0e1917fe77c8d0704ee3b7a2dac4e50aaa138a123c7d307a6091c6e743d78c6252e21ddc0cb236d0abe988828f80ca018425c428b88920a6485d82ae83e708ec31893c327b506b611a942c826714e481a413182660a3c35d8131156a194453181050ace1aac3469475247e40d4a2b89c713e214244158a7682671aec4b28131156a298c1478a87026627c409e9475138e291440e8753283d04ce35d828f02622ad4346923e82631aec346896502620cec1a58345138e52044f841318d7604c4099892c82631aec4b28a450146298c0d68131150e149c2da89f10c961a5434693db025e4f644028809100e3f7c3ac8863050e06a489e81f102020c1c4e341338d7629140988a870b6a27c44b281ad0dfa04142b38629285a218489e81328263041435d8131035a0a3c0f98a77143e189c4b286fd0ace0a2c409949114890a2e50f862712ca192c37e8a630ace0dc42d78a4507a6454c297881703e221849f588471555)) (q (ReplayFast.packedGroup 6 0x12941cf41a181e602245458525020a411c511817715660f3c91d408981e625a407981771566041412b8131011209fc0f98a230c5e1af435d80a3034213dc0d88283055a3f6405580c306cd0ab67d6836719ba0a74941428387c2322ca578d29289233620d0c0f3014619340bb8ab3020a095c098808904fe07cc51185190d7a1a44346864f08ce06842d68391077a0a04219842f0fba203427b81b10aa10a061f0862f273219d420b807924c107ce313837109ea1c720d0c0f302ee2acc09880890c9a028c32781a103e209fc28c868d045e18240e186710b9e3f5c50a89f306860a1c3bd87811ef21d5c0f981b107b507ce4f983f7125d06860f880f304ae0414348868d05120a64497823105021df43bd87bf1ef20dc45118467106e28541fb89f2811303cc0bb8ab31206241c09881050d7a1a4c348868d011218bc1bc84fd2436426c09c83bd0d1614244b4864d073e193c2d684672476117c11283c904b6032c0368fb9203d02260798257020a159c511862706e2204c04489f312d21c04a56408984ae04140798a2306e2206c3ea881310220f4c1bd862702ee2acc48189070d5613ec8228283055a50cc1fc892f011218c49ed90e9047609b417690b709a207cc31c866512d22abc0518599083e34aa0bbc0f304ae04c408286bd0d2a1a4c346872504fe0f5c3fc83dd02ee1c044f98a1500fe272c4b481a10146288c584837b240e2bca0bbc3dd07ae1fe4098872504fe03cc082862104ae1a4c346817713e628544e581a1144653c41b8837b22c6206a0d0d21b2136461453c417781e604c44b483dd07ae1fbc3d687550e4a09fc08286210d5605dc09a8343046a272c18e83210d1206840b5816308fe24dc1bd8a792436288a0d0c2350686028c07981050ace1a54349868d03423e8c0808509060e426c0f8915314450fde1188135066a1b121eec3d7100a03cc1bb43d787ae041431082570d562bd42bd837501e604c43568a230e4a09fc349909b07ba1a4c09c909b243613f435d8557055e10721fac4fd07c20db420d844b26210f7631b855706d90f5e57a80f306ee200c3f680f31516118c355810504ae18842be81c929de0f5a18fc135063d0f6e11d89f312d204d47d143d7a91e11ea1cfca47155e16f453c43798c5e11241b64377951653bca11436d87c213f4209431b84b64982176cbf521d10a2e7ef8ffe84af04c40798a67051609fc27b825684c327cc0bb89ca84af04c40798a67051609fc346810504c20e442dc8ab30b662abc32785af05da2a2c523850b288a0f64823880504ae1f74317866f086610a4326896885db03cc523813101e6299c145827f0d7a1a340828261077a0e442dc8ab30b5e16cc5578b010c9e0bb41cf831b0cde18bc511837b086a1bc478e431b826203cc533827f0d761a441b6851906350db633892a109790c6e21981f10512034c22a8467045e25a432680a3085e535414042ed8d1a2c0432780f314ce04c4082869114f2144417682570c5e119c33786710386111c41b83a327220a6400c824285db1b1c3f9428b8d1a04c408285b901e62acc2d785b3155e299c176864f051624bc91d86bd04c20ef44b494f10b722acc2d98aaf0c9e16bc91d8a230c4e0c6c40d87d506ee411218dc5b9156616cc557864f0b5e48ec511837b0c4e150c2dd83f706361fbc3e9837707ea0fe405c8251176a0db439384430f8a21aa1bbc3d3148d0c6e18d8a4706db08c4313856707a652443e6904486371a0c7f842ed81e604c408285b9156611245118a4714ce189c21982ed09f650ca176c0f312d219341e9868d0262041413083910f9a1f5c051842a851718c433742618b6616e45598aaf0c9e0982141c10506f6189c1b8881b0faa50cc1e983f907d21af414592070d5604141b8881b0fe20dec1418480855b19fc851428b9ea20ef41c6838f1eb200640328421014e34a2141c16d1e6109ce28c8a3284af08dc0798a22846f04c45028237139e072c4d5824786aa417a11bc0f3247a288a0f9c64f046d03ce09880f30a5e07cc38f8a4083e70ab40f98247020a0a2c31380f30262146c13f852f0dfa159c34689d5117222f49c9894b04aa08d44d7825707a2183c417881306e242c42d78a3f0b4a0e7c141425781e614bc09881f3048e146c13f810505160dec28482730d26426c35e86ab09ca4fc41c682570f5a2bd41b883d70de2246c9ce808b18c1095e079852f03e627544a58257147e193c09882470a3609fc13985090d2613741a3828b020a3e0c1ed94710ac24e6212bc69304e603cc28484e5025e137427383470516091c09881052162095c40986891f263f82156d08501e507ce098871f01e614241398247020a0a2c1bd86930a3609fc84d852f0d7a1a548428a41117222f49c889af1f1e404c4a580ad027e20547d98a3f077a4ee40f9891b0f0e022c5f68189033630dc60b81b5021d07ce0ec81f2851703cc28482730d2604c4123851b04fe426c29789fa85074fac0ff84a9172e19e2139c0f30a4e03cc2978a3084af041409885b3048e1aac851424781e614bc51441a593ae09544d841a384ae02dc12940f382621b0c37e81050ace0b14355884710b209fc0d1871f034a23d447889ed2722258c4e2864b069e464c430885f10ba2bd43e987dd20a61fb43ca905d20324dfca528aa914e6091c50e862706f6) (q (ReplayFast.packedGroup 6 0x1b23e5cf5b1a4e10847ab47c58dc211ac3a847b180ae014c25a47a78ca61b7ca1347798b9650c23b9c0311f610b3e1678759956614bc52041db8c6a076c9bc4755894e2ac23a8c041008a128a3a1c52d0a5e28aa38eca750a56290a362c69d27590b3e38e86c50a12274c29589dd06aa4374813860f28d64fc4167872787820e9238ec3530d891b1e805870501121aa4238922b00411b1636285091ff11b16362945d13b91b1629589d28d7b0d1c8c98f7b1fc11aee1a793168d5b025404d863125611aae17481f88d1b037c8994687808a4bea250c4a109c51a0e7958c7502da368a27ac3350116438412941af89ea06ba2fbd049272a0a1a2f7d46b0c1e48c22bfc2a91ed10b3e370846b2941094e19a90f0834721747bc885f0f1a21843b98af50c5208cc15383310d6a07341a08fed04a60b3c0d182d30afe0edc10e87a687ab0f5487145eb8dfe118c35b87ca8b7b14d438c45bb867e44722ccd2a5073515ee0b08c668aa3029c85591228a2305ec68844cb81ea0dec6cc44c781121c1430983e72879121e382943f09c91206365870c88ff118c86d44798a4a131a225c5710ade179a221d05f040910ee366852d0e1910e61ec8742885708a40f44429858208fc19743f9811247e21eecd37030232421edc2bb02610e8667c81811bed0e7e6ab8d5904ee32221bbc0fd23e61cd2190c65110a50ac607a8d5c855b0ad4857428180ee0082127c705282508de344867f068a1ec47f041ad868e1a1a099c4f120a904c604482d8820b16b42f585a681e70d548e4408982620ac4082832104fe1c9425f81ad09060224079813310ce0f5a099c0890d1a04140d68321097e120c0994105820a28c43468089020a0ac409880f313aa072c4d7835528ea1c6452085330e4a09fa0d3c3551f95041609882b1035a118404481050d1a0a040d3824f04fe1444392837713da0d4c1d041a785020ac409880890d1a08dc13f81a70cb6210c4f1423781121a34347835501121a3491f8131073e19343468089056206b424190350a8614e408284610a120ddc347833b0d8e27ac4d380a3020e44e424587f907221f7488c8236850304c415881ad08c2120c3638089020a1a4434687010396093c13f85110e4a0ddc1d083db206a194429c83dd073e270c051864d046a0ab44d5823708ce0e447cf8487050244543fc43dd835a022434682b10262041413f872508c214441bb835507410f6e1aa89c48743417c3478aa8849f04c415881ad08c20224082868d034e0e841bb8509049d0e861d08533049d0e861238a8086430c840d343778c8a3d9a190c0890d1a0ac40d6846102621b1c08280f328ea0d543a48fcb048e1c6438b81f10202142431c903d0ff21fd4829901906ee0f647b3832113d50dde520863b147d069e044868d056206b42308131020a03cc1cf81a7135e269c295864d046a0d0c7b389c30ca6482c4dc813d05da4b9c9f241a781e60ac40d6846102621aac0e589d50692041c051852b09121fd43fe87eb0eb206a4a1481a6846f022432886910d1a06842d682370386119a0d6c1ad0562022409883a1263a0dda1d0c08907b606b41588131020a1a341fc83dd0e4a09fc29a91430d1a022409882b1035a04141ed83f907ba1c9413f85350e320cec349872504fe14d486e85b90742072c4ea89eb0146526c40a86fb104a273c330905b29e6443c4f143a18c8218842b389a7135e1c0411a831d137253cc98c89ab09ce0dec1d043f98ca2533ca2b827f247e0fe40e5889f113626e40d989ae87f3422c4ea89e3288a0f6440287dd03e6443c52c891687bb0ac40448131263a0f5a1edc1ad073d0dde1bb89b687af27140e589ec873f0ac404481311272072c98e893c86ef072c4ef41ad81120d540d6431d8e020c720d6c08902620ac41bb827f0d1a1c6429985350a121a3c082856712a229ac5398a2d0dfe18840d6939113bd0dde1cf83d706ee0e7c1ed81310e4a29ca1edc08902620f5ca2e872515050f5ea5f8088877b194481d439f86aa02221bbc08906aa02240988725020a1a3434788f111ea258c9c88a41036627b2192c5b310a90c8609e84ca84af095c265431d8a4a06b609e83d9035a1eb44028211842245b2158c0f301121af435d868d13b60c744a782b113660d0c123835528ea3f2c2f091c914522d0c29a80a30f9d0ac607989db0552253c19e81310d9208d418e8089020a1aac3468a290c9a028ca4f8a5d0ca6437490585090a6a293c52591a3056106ce28c81b2863b295407989db011204c4514872514c251d44d992a3129d0ab62b38627207e40120d9c343027a0f6417681b30f5a201415642118d12132a0d9c1b3014619341ec8343046a1c042b38fdf0fba06b40f9911f050e443c310821108764072176c13d07b23e8c3a890191ef20ab626586891fc10a0e192924484af20243ac81a881e74c74044c0f30112299a0d0c64f24b505de05194230a4a2d22044c0f3148e03cc09881050d5605dc559808920d62a2c231852507b2411c511862f12d2068413f84e9288a201440187dd03e61fb4887892f08f210cc9cc83750a024eea0d0c0f312d204140448a8b0a4a411c51183d920d605dc55986bd0d7611241bb8805034207cc49793990532193c33b94091ff507ce2b38848834303cc4b4808915161494082813102ee2acc32681a10c9e) (ReplayFast.packedGroup 6 0xc4693e831095e32d2c0a68b1e95d32ba40a9815117792ba65a5816b167d2b1e05d80b5158d294e05e8afa94a3294c2d98a50930b09fc4c24adfa20a07aa56dc65f0de22ac2567c65d24e529965328a98958704940dc4aad8d32182c1ad87168cdb15bc2b8866d20f92a8e33a85e0951b2ce4560815b16b5282e305856f0c0615c42f08a0b0ce929760cd8b3093a304948be42818082039c1404929961a2d8c0b78ac08ec3155c2aac0d126290c462aa8bcd06222c743b080e1168e057c5d9476186222c7458c8b2d23b224a45b0455586222c7458c89d1168e1d845468b610aaa2f3c0c88b2c93a32a345b0831124ca2c7244dca9514ba13a4540476186222c745468b6102521d8444d8aa309a22d1c0dc80c901862744578818d16592a9606481b895470c4458e8a8d16c2226c30980e4951b0c4458e8b1915192a7e2048506951b2cb4494c311163a05e40c08b4712522bc2535c3cb251d29962b785711519226e532930511351da63ba809283ef047417481f706261da43d0489b913629962808bcc94bf10249a9489b8faa29ea3b0c89b179a297c5a3876102ba2b3a3b0cbcf11362f3452f8b470982184c35184dd06222c7401786990c0615c42ba857314ca00fc03a80c10042104c06f8b2d0ec229ac549c3bf0945299652f8b47179e06545784a5f8c261a8c44d84dd06222c7452f8acf1c1649ba52fc89b179a0c4458e926502d22d82494c03f1251226e1888b1d11362d8452f9265168d297e34c86a30d4a1a4409784870a012746094802f0082037c84880c30371226e5e7889b02fe2d1a44dc311163a00bc0c28189165a2bc4020889a86232744188855f179a05c45d9431186222b3c510c0c926290a062ba8573005a0a024e8cb6102c62eca3b0c4830ae215cc24283ab17950c460b68bb2839f0c443b081ce9393037c8ec49b580ea02bc05349b18d4a1a4416d92908f3b1e7418741f784260ba40fb499d816202ec57448e591ca2a8a49fc225108d0cf62d985b115610b6649f817902f62b62091c2d902460cf416c833b0c2a1a9419342d985b2048e09189ca913f1a642b785710d22227c37c49678ae215d41118206927f2c9c0c68ade925300bc2ba857300fa038401048fd934a0d0619989f285b325a42b885750246082c30586150d4a180c16c834111fa2df45c28367065a24a413680c9236e04b40dc856308be28845c54929a6262b0c0b692c7162123f60fa89d086830b642b8834103ea2aba1a0c5710aea048c10586150d4a2e1c1ad8b85065a2d4c8268ae503022ca40b1868d16210b6616c85710aea048c105893f170e048c1ac42d9862e048ca4c86910d32259c37c83cf11fa15c42ba812304161a942b7907d0532274c16c834103ea26c45b643418ade15c454f8929068226724b3c571024627244b381cb136927262b885750246082c18b8359170d23f62b885750246082c34c86910b5e1be447e8b810de22ad247ec6990d2216bc37c81230ae2259c0e588fc927f27ac0fa893e84c309845334967955a27240fa896694b72a6c27b8a6691fb15bc2b888fd14b528863308ab2940f272c19ec969067a27ca4e8c571155d26d652f81f5136926b64d68a071442072c4e84a59925e0cd44f943418682369c8ff4a43819628ce9608092942b0f3c505c22b0895274e2b78575117526c64e989a4916f18543018fee90cf2c9456d8181167121261e7844a8247048c45b89b110921854352856f0c061a4416c917104d2269443389f293631a6435289b106b60c0a4eec547146d275e5ce8b7904962b4a4d8c5710aea0a7410248b78d4a0d9c478869110920b6445b869110921a9416c89a49093048c2b785751092089c14c81e888f30f6423c484993ae048c3058603136208a442449d793ae048c34c86910df200c458a860b0ade180c2ba85dd0bbe10ac14d867500da049c47849d780622c54091869113ae034409687cd1069275e091869120ee20d22e1c5970b8526c630586030ce123f652f85b314c923c62b8857524e246aa091c6911566048c2d788f0824723f409182c50d321a942b789b1060a0c0c1708f9b16f526c61a889f311fa048c1998bc491fb048c16288fd24fe22de7cd8b0e90cf274c497833116e9048e09189a50d4a23f434889b082472c5435286911206269416d82d913ae077c43388b7052e048c03692cd106a12943fe48678c2a240c58a86990d4a180c2b88575174609b41028969060e219c06f80752015275e34886a505b22acc2b78575125e07a41138ba3051a25a24e9caa7039a24ba478c83511e126de1e7913e93632c6416d48fd91fa46aa48cc4170a0923f6112902091eb15bc2b8806500c61792478c57111e216e42d88aac91e315bc2b893b3154922de30a86030ae215d445b48bb844e07a245bcfbd2355227e1e7907c9137039c5d3486d84460d92435c3cf0bc9219e5498b9290cb0b241658ec48b3316641be48598796116a3f5c7eb1531214e2e693ae909319d4423c3cd0895210e4218ab1165e2aaa421c725279d206e4d280f514cd205630486110ce10b7e04482df22b920464328a62901b1ff44068a990e462ac2406c72126491ff655a87eb0e4a2aca3f9c7210fe309fc52a47eb84fe295a3ebc3cb172e12f23ead30509ee293a3a7c74f02e91f4e19b88908fa307cc40247cf8dae482a3e6c5dd0bbe)))) (q (q (ReplayFast.packedGroup 6 0x16f2429c64f10a5069e37181a6913b022487d4891811243b23c4c0890f110b6e04482da8d7f022435f47c58a6e1f12444c6df289d220637f915090ff0acc9d8468b8c5e1a2a43ec34f25010b4615382d090f71adc8c648798dfe50b243bc6b124090dae1b592e490e700141e7822b20f521c6044929e906f097c9a147f18fe22a62246c469091a456c3ee87f890630014a2f904a902f05ec65747d58e3e2a623e9c2771a511efe0c381991ba51ea6022804108d64cd23bbce110842385a313c187030632c21b8c7a9241e0dc22e6c12b251e173436d84b48b9b04ac95a928e85bb022416e458f8932442a218c0a30c8210c421785fd0cc2447a187c62f0ef22e242b8827b1636490400588371f76199a137c5cf15dd078e03a92e0838340bc25d41b3823e0b2c187414b86d20ebc1bf40bd876a00ac05e81210e7502a607c801d00c601ac0f193452819017e03280630bd10176180916f0609016e6d28c93033634e202cc12b137d013e00c814a80670014036822b0df100c60028acd0df100be31685d5269900b6887909f27b1008e04482d705b6089c0e081e8801718bc32784470013173433740078c02184413740059652222402f8777000e417c02e87bf005e001402c80a71122013c45c88a711da163c47185e50b62189c4398b751146028c1a18d12800f1ddc1aa8353000e23ec56c88c2800f222401788a7000e016402f804f0152116c3bb8353005a008c0198b3f23be515c43888b911ba228c46a81b311c5001e02f877700620d5402d8007021e002400583a326da1f4a054c0310eee0d5402d8007021e1efc05484a70fa6017c00583a5005e013c02e887b10f2220443e8b3f072a041c43f85e51c251f4e02f800b074a23b40028059014e22e446680a3072a041c65540318eee0d5444e402f9172222402c805f009e0fa422b8005014e224401780310fa6028c6718c95059a34123e9c4370f7f013c47943798c36105a123c28d210502a6004800b00be091c1bc936c809f1efc448804f0c5e1804019858b005a00c441880a90faa1f4c481887324a20cc445147d5805a00c441880a928ea21dc4748b1511551f4e44e805d00123f5c5c480330b1600b40188831111221cc4718c4111d91efe02d877700be1efca6784b88f7f016c02f84bc8eef02a448147418dc60d5438b472f82c20534610462b92ce3c5c1668d948c4f0164018805d048a0a340e682a11d6d132e0d78fe5288911663ea8d171a32107c68a43eb886e24921bcd0dd0a6a0e8a054c379114e230c05483d3117102a605488f3005a00c41f5883110e50fae1bc88a708b20dec31380a911e60fac444864b0dfa08c440b87410f5a1efc7b988910e5e2d8444e936f114511661bc88a71112132c43982310c561162265c031015223cc016883088b302a44798b2707d6222432586fd102e218447d86c31112464c29788b887d7159c2b488e316a623b21bcc0a911e62224019862f009e22e459288fb17320de436184e711862354231834f08b102a6444865707d61c7c47d805900ba0a8457988e30ace18843bb88a716522244596805b005e001c01984cb11464b1444e88c306f603d40878d3b094e02a2265c71f11f6016432b805d07d60a8457988e30ace18843bb88a71652224401780330666132c461477780b201741508b2d005a00c40198b750c6e228c9fb841b09ce13f446a88b902760f649bd43eb8e3e23ec1f588a7167e238c016803104ce21cc146877716c222443e993068eef00bc0168007000a228c19a8d8118a205540a18e3e87d72ca41f593f510e50fae44886230e3e23ec31e86fd005a00c4019828d0fa64864045877718862b1462a9213107e07341f5866311c616bc5a34b7b87e23bfa5bcc2cd0596317a4b3c2c712cd2dd60168031047649525b6c0f5126d1de6327877896a718b45a94b61805e00c40448f8a96a700c40198f6496930a9458e4b478d72164259fc6b9167d2d0e04486f8967f00c401986330b252bce018803315e52cb646e872311e52ca6017803105ad2c9e01988e30b1623ca3a3c0390e8d2c9647d872111b92c762b3907e962b07349bb4b11849a3ad2584c195031a375a583ccdb03223272580c5530e292bee73782cd1d092bde713918f1b992bd66b194351c5d2bce35c90f495d730046ae814f1a912b9627487da95c70e547f34ad9913a072c4514ad18d66428a563c3a50945163e01880330c66511c2c786b90bd12ae637480890566093a397c0890e5d22b6296852f11592996293852f115d294e06384569473018c0339285012526fe8978089257d26d6111835b0601267612d90e692cf0b2c6d048f186aa16f2421c5071a3614023eac7d51e9610847a447d5884e108c7a347639086299239cc4dd1ad1165e3ea94628af32d8c59c815f16b5012605a804901622ae48508ad0809301244da8a52809302c44da83bf15ee0c444ce866d160e15d42b791a115c615e42b8804915b2259c572859711e22bac17489be80930f2c18880b1136a0efc57b8369133a19b458385750ade46845718579005a012405786990ae20104093806d15d6088c57285971472011c3de873907d2115c95690350f8e2c0c09185290735011e0dd8049008e1dac3b1880b03f2433418685c092cf23c44b343bf8ae215cc1df466d879a19b21cbc369072d26764ce91af158d) (ReplayFast.packedGroup 6 0x11b25c5c6cd171525de6ab897689d7118c275478f9032059c3c74de5999e38940c68dca95d7055c0ad8bf8903320645754d139b76389c0c08cbc991f323c0c9817d031e3272647caf702f605e46534b09960e2c240bc817f1961151e2a38d12960f323c5848b06991f32d46da819b1c612f9e6798be702de323a699cdf1182205bc6994dcf8ef227aa6e1d40513d5168e0fa852b072a168a47dc1071bc90f0e2f083c31faa4962419c6b722fd131623485210989168e051864d209217dc3cb85fd10650f260df81e6871306f42d180430792161c7e0825911f60e226d3d26d09522b326ccd1e32471357e09684b49ab3425c112861e9aaf27141868ab0961305ec5844bc780ce2f1a69ecfdf22f52b462308ad09a7732e471081811b6d090e00d80150485347e69e8d610302325268dd3751ef610ea568c4fb15a1345e23086d5226934560808e6d02f206046614d139c62153c73145478a8a151c7164c7582a605346d84c61818a01b262dcc5b190230240ac8c2a98b7316c733816f1aa1316e0aa815d1b6113d627c8135036213d2625c04100860c0261ac1350a32467a18fc233054e0c7a618c043044a01b23ebc1b128b106be0d7837b0fad23b64768c30933305b40b38d648d671acc35b89989623493c588824904a2316a588cb11189520ae8128da48fbf028c3ef457b8af646ec61a457b8af6058c415484b855208cc4254c55a3f6016416b4c4998e2367c0b08e8e9887019403582a0986f30dc330865f1cc930de721865d1c9130c6761824b18d9305e32f8f0692630d341a7893097db2fb479b85471d152fb62a2854f1d1d120628d848110ba3de49ba4bcf827613aa5e6cdc3030233125c4cec11e1e0b2c6cb457b8af6365a5b7c2b703d1292e0db81b50f9a12bc2b186788b770aa42dd813d229a1e4a263c3e5098d28f61a985bc9137191c81448539b3e0b2c763482b9abe059c60147d182da30c2340c06921fd19f611482dc86df0f241b7838a8c3f1e2409882b71fad17c6203838684bb033412e92b125fd173e2769360898717d42f884c28807181c307840325624b822a6c56f0d721aa2275c1f30a1a434a24ac12b25b511961a29190889b0d7c0ffc227026107ce28688630e4607fc0f9870d0c96258a0f9c50d10c61b3c34087210e4607fc558848115521ebc37e89c512c6290453083d9288a201421c8aa103e624ac962916b13d910e636c85c707b71ae437c41ff83fe173c431850d07b610e49c9894b0e1a11943678495127110e627583db887207fc2e7850d10c612042a184bf0c961c3436786cd089a270c4f5935b26e24b141a88a9d1136249c7e08ecb07b607344cd444d8a1a1c242268543097e26bc4ea8a2906a213a4415444d97121bf422687790722153427481768a9b292c4ed849d06a2497a226c3d9134e425c4d9802f1ee251144e087d1122510e60ff850d10c612043c086fd089a153432582350e1a19f436789c316de187c21c89ae8a9b1134431850d294e1c343678938889b07fc2e7850d10c612042a68465089a258424ac7790b962e244a8894f24424d6c27480891eda257c17084951fc515360ff850d10c612043c08a3f0c9e172c5c481f112964e4c7ff828925ae08e451e89fb208e28a2275c50d10c612044b0444d8a1a218c3d7864b0e1a1a048b541ff8a1a218c39081ff13e22f3438686810f5e45b44b241ff8a861c2428688630e4212045558bed179e271c0ff8a770dca214c47f85cf097e0d4429e8f4309d615242a68a1f1e823a5c096844d00d92fd63908a44979f143443187210d9e2f3a5f6c50d10c61c843668bcf8e1a2f3632589648903190c24045cf8a8645920ffc1ff0b9e41c25e5c9670ce92f16316867487bf0f7c1b94bb58132026c00a917497673ccc79e4ba786a62ea25d1c353226e49425ccc07702852e5e36b865a971714b4083902b16f52e1e06582a0970b0e542958d1e96fb0a948954b7b8a5a3e823ebd20d1ee5001600287d68f9b00143e646c7800a1b1a263c005098d1a1e002868696ef00147be4283800a0a0a33cc0050cf129fe0028a7e870b00141c24b75800a404a5b0c00528212d4e002938e8eb700143ad446d800a11b25a3c0052771077600281dc967f00147d44b2d800a2e5a594c00516ed2c9e002932c964b00149954b15800a4912566c00515992bce0029236899b00142664aef800a471a135c00504d52b660029060959300145644acf800a41ea3fbc0050fed2b160028f62937f00147d34967800a419a492c005202d240e002901491f7001480845e3800a178a010c005004101b6002806c91e723cc47d8f0507de3c0247dc3f316f523ce62c8c5707da315212bc10707b211a405182568c8b235c46788bd0c8a23ba478c08906b64994856889d05ae1a7415b82b90df204b411485dd0baa10ac31888f12582050a478c00500a203249f891f091db09341248c4891d309b411e823b02851ad62b386b5054a2aea471c6530409237600283cb20b123560358407012e07841c7457f867e15fa466c299201921fe044887e88ff1bfc23f48c3869245520e0c12d038107de10981f685bf0ad416f46c58d4e1b12176c34305d9069613f81a491731a7c02c48ab8dc223c2453c433159d08de3258236835b19240d646458c8a3d32451c52122210b4635b82d0872f0ebc1cb45bd8dc2)) (q (ReplayFast.packedGroup 6 0x26c72c8daf09663e5c98187030cae2e4444f82a10c6e096c7b483609cb30f8429c4daf929212cc36b87030cae2e4444f80590f1d2e464a484b326063a9c7cb8dae8e5f1cbc5c84d7f8a0247326b5ceaf1afe0b1c6b5486785b2219a420c8411032054c0b48bf6984b05bc0b88c249c0b05540ac815718dd36fe7b18dbf185b354c0b68c2c9b7f055c0ad8f4099af18dc1364cc18c0251ea656ccd7195a05ec75d4cad998205e46564ceb995a33f41748cea9b1f34346df8cc103323962686cd8f1a1a32b26c7c193031a381211ec23d1b1d3a9e36b929d2216006c07483551d4d3b166af83cf1b8f13fc6e34e7d99da38fc0c68dea9c33032c73e44a19d8a26f211ec65f031a386204dc09b0aa614cc7b38d691876030411e828f012a00549da8816847b3d9c04d85530a6635a461d84af09623ccc1b3409b8a0e12cc36b87030a72412c02c86571f2e3c7c7b387311a2a030404a809b1eca128411e807b04c63da6389861c9ecf15644a44f5d9bfe34140c68e509c3f387c1288e249e6749e456c93be98b3198462c4e6d9f3a198468acd151cd9383e4cb8c3b9a7e30ec7464033819600ca57ace0f186e05e457a8ded8cc23cca57ace0f1bda197c57a4c5782a205346d047fd98ae197c3fe4f058cbe3862762c725138d3a9e22183028977015c02984ba9d3b265c40c4daf8156332a340c3cb0aae1a0425d4d859b0a197c6d748f38cc223ca6e3c9971a773c1474e4d25973a19845e94ccb9996349469d8dc71d89345668a8ea71ac13c163308f049e3f0f2c22e4af595ea30da785c6570ae215bc43588a689431c5c57b860f024e128268acd151cd934963308cca99e333c432f8d249e0b19747854e9d9e0a197c7ae4d739d9a35cc6d54dd3845243426e3c17b02f219846564d3b8cc2335a665cd3b199605ec0bc8ca09997332c0c68dc699af374c66b818d1c592bd60bc8e189033206457a4e6d9cc236ac0a68e9c9a2b05940a98d4c902f3c7c68a88171cd93d963308f9c9a1b063c6864b9b8ba601b2453d273114e197c5cd4ea19b5631ec0aa8e609c1f3a847074eb782ca05ac0a98d489bab37540cc8cd898b3316477c815b1c8934ae75b8d2b19653c669c6900e86f318241bc4d71a4fa3d621f1c41d00320f8c6b84d0b9e7e395c0ca8d0a9e230ad43c34d3f9a7e3c44637814f1ca53af60af8173183d34fe0a8816b1a7d35160a3878e97fb3c6475e472f9a8a1cbc0a78bfc9ec7395c6d0815518e5309e0a68161184d3d66301861308252dbe16d8b6f05ad3d5e26885029ea7055c7174ea782b238b26eccdd91d4e0644719411381be044a7a6d1b720a235a2757ce43059a0b247574f49878e4cda695c1851a553cc60358f308bd30f3c2f48f3180ce12e278fcd151b81013e9c6804e91c706f44714aeb90b2105a40cc8411a9e053c603478f8f1e206457594531a8535163978d449e334f2c63981611b413c460b4815318493ac61158c609a7f059c6144c3b9876056c7174c1b9836058469f4ea5957e15e269ccd39030e3ac2641cf0719e2066c6f74c3f987e3a94639816b19053a960b381691e7930fe61f8e9102e63a92778d30b01293b966cd814d1ca13b5676a8ee502c605ac6d94ee59e7a05946d04ed59d22359c0b88ea49d93181c8894ec38c02521a398cec91d861cc45fc81731ac53b26764816702c605ac6034ec9a7ce05940b48c008e6305c43988c3a9d8730cc3988d5c9d7b3a446b3816d187d283e2dc85b7141d30e60aa8c389d6305840b28bf09c873ac477882cb1b01363e7218f3119e135564de843d135d0bae6fb8f0f05d63b52132c26526012bee57d8d551ab60b1c6ae4b2f965e363c6cd82cb1d8535ce1658f22965f363c16482c71ae518ae3158ec8953b2cbc9e68a9c9b1f3af46c782cd1e213b5e1e790409d33060c0c08d0c97f7009c014802517f5387674c817902fe387274ccdc5030a39aa6f3cccd1bfd337666e8de71bb137e61e0909c9bcf066474c4d139a263c6470282e91dc9344e6898df905ca379a689c2e705d63b5a57bcd1315ed3a4e7498cd680bb1b8c02e4e418072390264dc18919351efe65687bf1c09323e2138f1e95ef2bdc6478cb5033236d273ec22b1d9539c600f83a29c8300ec01b8c9e9bbf010c111806c9bbb377c6ee82cd1bed2bee57d82c9059639c26efc2c90596377a6f6ce7d1c8605e46f74db79bda39040cc8db69bdb064c0c68dec9a5f2594392895a9a5b34bc69648df8e46237a7a3c3b506fd318601f8c609e83301432e8c0a9a5f34bc0bd8179190934be697818d1911344e6478d13030e060c64d4f3783be0b5a799c65d1be93cc60c68dee98bb33c432e8cf698af317432e8c569d073a0c66b4f1d961234b2781c6dd16853a4e6e9819b1d3d3a0e3df8e9299eb06040c28cf49c1f39f432e8e829b0b362432e8d849a7334e47078c849e03332c6e3819b1d013bfe47f871f120d0dce15b82b9164e2d1c1b94d2d990e350c0c08d2c9d9717a43d3806c9d8b330475dc1811b7d3ade0c481811c3935060c481811a813ad60c08c1c9a7306040c38d389c1f060c6494c7f84ea09e464647fd8cc231fa3eac6570ffa383c3ea4daf8cc236ba737c6b91f11399609692da84e7143c1394e218c06184c20b4e13987a38c40ad8e8e9c230b241668eba9c1f150c39187fc862b086418a446d8576) (q (ReplayFast.packedGroup 6 0x1c6c307855f09ba051c8d780c924f221cc7a68aeb17df3434730425b97de096c027809b0382157c61c80771982051c0a183e121e530e632b825b013643742f492cb047a013a5f7c09b21ba096c02780c90cae02548ce807917de3b5c8fa85e097df013c06491b70136096c965823c84b72fbc04d90a70c1e18443008657009e30e4064812d0372157c257841304b633747fd885b146600642ed928c99bb46e4114801304e1096e096804f019206e404d87030cae30e4853860f0abe45141a9860b0dae096c11ed1af04792fbe04d90a70cae013c61c860f019204b493c91b7233a06e45648ffb0abe08a42708bee999b2794199899098bb28a42788a3098730f2c2b191ce97cf19847868c5d033637d2575c65d1a1636cc0ab8e6889e7361469d8159186d013e04d8657009e13cc5f3812722161b8c38a84b9078e2baa5f3c04f051e02ac61c804f096615742af809b0cae2f9a660c3531ff130e604d804f09e612cc6568c39085532b609692cb1a2930e685085649837066c67844f3813613cc60cc0f322153016826878e95df17a43fb44f3809e2bbc27986570bca026c7ec8be7a1ba17a43d8865d0d0113ce577812d019e4bd404d8aef06b61c6c30790dd23923eac38c869b1ff2195c2f2804f09ba17a40a38dbf0cba344c75084f313552bbe04d90dd009e195c14785e901561fdc04d804f0966195c86e85e92596157c4bcc7fd1b0a05bc69d47f791da197c3d8cd2b27f113ce27989b88bcb0f2c7b544ff9c3a37621edc3db0e3108f661b87f7047a33c21edc71b0d3a45e2027c09b214e013c04486d70c160f6c86e865705ae1be411483cf0bca079427f8367178e3ac44bc44ff8136451432b90a70dae013c04486f905ae43741e782290bca161c57582db0d4e227430792bb06b6357c2af84dd028e35a460243db8e06049c96a404f8136195c853804f15d613fc1ed84050e610f6e04d8aef228a0d4c32b90a7009e2bac27f860f0c221b5c8e683db09fa35121edc7b126063e5c28082a124aa0f6c00c801f27e2178a577c6570136429c02784ff06cd0f6e94691b907b52bae30786011982105c2ae8dae91db23b478044ff8c1e180427f8f971cca2baa27fc55f0ac64732027c09b228a13fc955804f209a0d6c4bcc97927c24f8a4bcc97902ce058c6a08bde92f3333499c8c48809f013c1b348f38aba114a476ccf527aa37ca215c7e1085637ec0c28c1a885710ac0c4818502ca3212215d3dd02de4f7a027c09b228a13fc95590a70c16184430086d70e0604b495d924b18320f3c37b8d5f238a157c1a981b7009e050c1368aef002e4e8421588f3165e25e4476890e92f334cc61c8be691e723cc33085a112f130e60cd8f069833026c27f90a70c1e451436b83530df21a4c4a481470abe13723fbc65d0cc23c346fa819b19ed13fe04d90a70c1e195c3fb869309ca306461c84ff095e3dac8d444ff9832026c853860f0fee1a4c27284ff1d3930e660c87f70136429c307869309ca1bdc8a28c3906aa442c2828d690aca428440b4c398cae114c6e34c198136429c30787f70d26139437b914506b63062613c4271a41306695d8ec50abe2fbe6b48d3a8fef1fdc5f7855f0f1d227e5838cad0cba3872397c89f0cc21cba5f7c7f7096212bc04d90a70c16183c8a286d70e06195c2708d6917de026c853860f09c235a48a292bb06b6301662c8ea097df159422b80c706aa479440b47f78136429c307850709c21fda44fc89f1a9a309c716489f913e309c0a78c04913f30e46b047f79292383a340cd1f1d2605843fb42af8796107204dc2af258e026a2d0cd6b1c850abe34085a101360abc44f853301361a0403b8147028a03b41a990ee8fef30640c08bee8d03227c04d8533201e155c3408553083a4a3444f809b0a66155c3408553083a0dd418891cd028e475c70585a119ba1c0c319861d0fee0d4c1478f310cae0d9487782a09a733c146f746818d02026c849889e99bb15640e046818cae168444f855906a634e42a9868101364abc85b8cdc9a73417c1e78fdd06c933761a98cdd1a723aaa44fc4b30b43026c44f85330b42051a72cc65d0cc23bf22d0c09b113e14cc2ab85531cb239b403b86d71ae21c0c75386f70b413a9e36b931d0df139b644f8e6d0a66396404d87030dae227437b8077273a05145b891c49cdb026c44f85330aae154c72c91b71ad2032c69d4e59913e15642a9873099bb337432e8e82913f3a9c44f49b78582008244fc09b136e0d4c2378e6d1cb226dc1a98f97113e1b5c04d87031ae2096e5cc825b0d724712736cf97113e46dc04d49b792920d8244fc89f0136252438b489f81361b5c84a94888e2f134439845a38692168a12dc0771de24fc4946409b8136227c2ab855304b61c5c38887031ae2016238bc89f04b604ac2a985570ab2026c38b89b7235e34569b9841c936f4b3457b47178e061b5c9c0860b00b1096e44f8eaf235e154c2ac825b06aa442c40b8d2d080305c475b81591c49096e12d809b113e15642ab85531d5e0a3c79891af15ee4a74093910b25861b8c1e3871684b7026c44f8eaf096212bc2a985570ab21c0c32b8d150cba39b40658ddf06c21c4c76a86f7045628cc34389b70c6e096c12f859324fa1002757c89f0ab21e3a44fc89f1d4f195c6d7cf9710b12e462cb88168e2f4ef438b489f9292) (ReplayFast.packedGroup 6 0x2a6413f87f28307060c6ea8e94986730cc0ae8e249be707643c44defa3e61cc26f6c923066e2642212c6dd0849283650684fb14a9379e1328dd9819a4d4c87383089ba31c8453b4dc9a6860d8a034c06900c2116a507ca0f02c636c26d9d1070e4623f26d7cdaf1b65114e1f084529b8f0ccc4ea4dbf89ee253a6dec4f714c136de06691b69b6744944e24daf869a27126d2c089240135ee34d83069aeb0d1c1a689a684c3098455a4d6b939e287c12a89aa9ac70d1c1a7893c96672ccc49e4d5d8566506436e94069a8b0f6484c94c2995b1774656419999b606646eb4373811211ac1b94cb79cba36940aa8c7698ff27144f68c7d92c64a8c5204c398fc24c446124be5861219d2436c4ed150501761aa905f00ba21b418041a18dca068213ccc7d1b5a0554731427598fe30e413a827917c930e661c8bea98ff31fc0aa8c93992609d413c8cb6992732f413b8e3a98ff31fc6bd8277192534e6531872114cd282e3058603141619ba699c651272d34ae70d942f1ccd295e0c981991b811fce3f98a56830734ac0c181811a1d34ae7038187195d34a609594609a3f0f3c1e58676855f0f1c1574d1588c6460a689cd2702f6399a686c6070c1e19d266ac62f0ce911967bd8464997f005ca51487b854a21ea656c5d5267a1f322d3c5a7158d32ae51a8723148d32866fd8cad1c3606046934c9b832a33424a3c50b128d0fee6db8ca086e70dcc1fd4bcd8c0a185c20b49fd953209fc4fe4b0786d20ebc1cd4b05960a33546e8818d1c552c165828cbf030236f2582c17b02f232aa570cb09160e2f340c28c9a95bb2b745b48b3b032a2b8256ecb0516a2062456e4b0582f605fc5824c83a962140260dc155186d2f9e5af8c171836320c32e8be69837198460d4b5f9bda34e25a2cb4516d22cec0cb8b5e9a17519c0a34cf788d63e125b0cb61060933be6e493e289d713a42754b09825e2c2218ac11f0629212e2929064867f0cfc42541b3843206ca107c20f23610bb629282ec998303246604cb982522a922f8c3c50be1100e30b840291731a6c45c48e38442238a444c64d111117de1a485f69103193444041cf8432073a650ccef1942063c65c4bc98e4629525a2cbc902fe062c5a24bc9979205f45a84bdb97b62d940bf8b4c99e3272c39189bc99bb2ae41ac4cad830a062465749dd8a7a2f6c4ee8b64946f05fc0c48cc284e728dc28d8272989f313c4a74c7598ea256a63cc229038d31d639189688fd7437c96e84a28a2f034422d41a5953206943f5450b8a16145c28689448a172564285894c989f256c2748956987309dc6274c1f879e1bd425c48df91be241a60bcf0d182e3d7a507ce8f1d4605c46b243f187e23d6c64083ef1e9d026e507809a87e30fc463c83ed18f90fc61f883f31e9505a693190d10605054e60f8c3902a605a46154c399c62057461e44019872100463a8d6302a2353a63aceb702be350a200cc390802058c7a94c399872357475b8d9c98731004746814d1ca530966128c391c6205646b24c3998ea05946a84c259cce36c40a68ea2983f3204733814f1d452efe5df815102d62d325dfcbbf02a62d0215bd09704160adc0984bbd977a05445a54bf986460d625f8d3430e6121066ce8d91058e35d240cc81910822fc460f816f1a852fc60ae815917f12fbe5b781ee9433325c5f881551985284e0ac8c248387005c0e1885a913f3e34873832a8fef331c13b8e3c8bd3307c6078191187908f609a813713c5026e50c8a12809f026c02792cd0256437432b87f7047a2bbc9a885e9258e3f6444f45e98fee013c09584b9078e4d4414784b3047a026c2af85e919820d6c5f745e9813608f432b87f71fb2013c93284b30abe04ac9a890dd15de4b34656835b20a235a42f44befa77a1c6a2f4c5e90cba2fba2f4cd291e8a064c734423d8fee013c09593510cae026c86e85e9187246f458c823c987330e43fb804f025612e41e384b326a2195c04d90dd0bd21074963855f16322bd2660d28723b130e63fb804f02564d4432b809b21ba17a461c92c7259a2bd261cc7f7009e04ac32b809b21ba17a49a888a70966157c69d92650e06016434d8c2789be35a260cd2590bc1294e1e58a5295d734ec3fe815d186d21666138f548fef013c04d90a70c161b5c38180588bcb03442b1885884b72b64930404f809e026c60c404f809e026c86e865704b617945758409235e1fdc2f4889f1982051c27e84b28fef026c86e804f0bca2bac20487f7082246bc206825b0cae30e43d8865d1d26347c0b18de69873032c1e786f7045641f4150825f0b252bae02785e50fee032c8db825b0136437432b8fd919ea2bac44f8aef879e3f72575c7f7009e2bac25884af1e652bae28385e58136179402787f704b63f6457783ff15d630e2577c25b19ba33c22f2ccdd009e1fdc12d80cb0136437432b8fd90bca15948e891b7113d1fde12d804f0fee46bc04d90dd0cae2bba678c09b0aca12ca575ccc115d51fde04d804f0dae46bc853860b228a096c381865719ba33d467887f700ee1bdc8e28b99028a0c8c26991e899eb10244794cf1809e46bc12d8cca99bb026c12d804f235e429c307914506a62bac61cc8171e3a05945834aeb80ee051c879814284b7096c04d835b0e36183c30091452596013c09681c10abe2bac9b9841295d70d6c7fc87190d36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x318c23289550ca21fcc69c8eab0a9e0ac202ec0a504da1c5c9a182991732039c406805d03811c5e38b878e9a5f3b546674c7f9b72060465d4c2382e23222600cd6311f907063f88c7f0e4a34bc25089f125462912052c26d014a14dc0e083668ec319dc8ea8674814b20341b38a21014909ae6818dfd031a393a052c76106ce3af40528c6302ba3eb4221415d942630040ae8d48814b3b0c9cb8367220a3b0c13586310ec23af4136870501a2029471e8d470fe634e475580f51af223f4611872113e135e66288d7904ee32423b0c36714421d826b5cd6b14453b6e95e93148ec30d9c13684d11d7a1d846318d9d882a1fcc69c8d9d01ea3aaa71fc6750cee193c2f347618ec23b0c9cc47618ec20d9a40cc0e1173109b640c826d1b6b033c98a493b819e516a40cc36104da44bc0a3845d06b614f438187131b6911761ad878e88ab24ec4e2426d9c7e09b422a8edb1032051c1b3835f17fe0344406835508b9206676d845504da38fc1b3835f1032034429e871319a93b6e76d84549b8f1ba41834819828e371a22ec14718c6314472886611dc9115698a836684db38fc0a3853d04da140c4cb845508ba206420780d11a663bf222ecedb08ab38fc13689970a0614f40a38eef1032103c817845508ba3bf67508661220e110a22ac819205e11546994eefa8b60d9a772cd57133d09b68978e3f0c6e051c1b38ec31d921054280840f0886106c136925305ce197c8834edb80c203fa136c2671e3609b275eca8f06cd3a567db83a49d17396468249e1826e04d44f04e53828e14042004e3f94420d9a711c01501f936d62008db50a0238862cb883c8223044408a801b01d24872703d10705ca27125ffcbff1c41371e281899718c6110a6dac99d0a05362e72c8f390cbe3bda6a3cd6112b5308e6118ccc9a7f34fc6c54c3b987638fc0af81711a8d366e6cb8e4f02b23caa175c23b21cd0b9617282eb1bfa0ba476d48df91be23da636cd9b18da05847454d918e3e0982491c3d7156117662ec89229b1b37b42ec83371d55208e30488228a173cec2ff850a9ac325943908968985b35842ec4c2386663aaa607c6750cee193ca4e4955819625525ffcbff02b605b46a34bff97fe055c61142e7985a055c0ad8c0a85cb0bac17382e51bc50546607816702a23032607cc0f02b636d24aac99d278d251e07f80fd00c24ba2291cdb102da3202285c9470a162554291895c8417430c9a3820a98bf25a474a893c97ef05cc0af8bf68fa3317c9e287d09a7f36340b18e228fa31f4474242658e0e09949c34d1d823e34720e1d0c3212e070a132d27f04c9347608e8d3698df184c703435d9b8e260212dc25b06b9110e63784431ca530ee7898d9102ae39323e9c7d31ddd30ce61d8d3f1d7a30ca23ac49b08e9216642c841f08463472770c42118b9356e12581d0989331246ad4d6d804e00a46b645d18ba24e9a737c4ad095601b2708c5c71cdd2e6e01c8037194917462e88b9a9ab73b9474547d18fa2356a6c6cd4702a2356a6b7ce111ade0b1c6c64e519ca2366c0aa8c6c9ac3295c12592569a9b08a40f34c49989205440b18d4c989338b40ab8d60987b312461e4ed7929e24e40e5893c87af0f5c5304985930a2a626c5ce4b1b1605347424ed59922053465d4e3f9e26392c0ac8d8a9b0339546cf815518e12676065899d23b9110e0aa8d9c838b1b8c1808305038a110a628cd8118a2055471f4ec582524ada6aacd5513892b8e3688ae29d7747cc07e84731f09373e1c883951b9d10d621a94cc9ba3374453c4eab934a1c844d14d93825e3e32631cc631d5625d2631c3370666245a617c96706bd29a69868f428a53364c631816f1e4d147e29485230a3e28aa294ca2f0a5229a2610cc2f02a2059c6104c5f98be4da47424eb7a206268a50fca1d0e3e287a68ac4490c5e10624fcc9a5066e24ba48dc981066e246a48fc989066e247a3b8c0f50ee21fb449b49a981ea345212ac9f904aa26a275ac4fb27d2406c8044a9d953a4f42757c96912c61c7c4b24eab86660cd44874ea795b20d9a74eca6304aa26ca74ac93904aa2592748c06d12ce09ba4ecc6dd00b2276272bc71f14ed38ce19983449bf329046b3c71f14891f9e3f385c091c7238c16e4d538bf2502a62bc375106511fe42f885d228e11fa624cc4902a2055c6b34c499aa6058c7194c3d9cae315c7484af1825637e241ecaf116c511965858b5a868b0d14232883c8eeb04ac3ba485390a63c524cccc49133230f40b18c08952310e45484e8d847e0b040e34e6d9e7e1bc478a4e658c0e183c3374e6181120b6c72ec69d0df1390e349869b0df138967278d9702aa319a710cc5f1b1605547254d839e5e19747944c1b9b0a306c3fe427584ea360a703c7050c0e183c1f093c69b9738940c88dca96c3312c5b04c458532494a5bcc31106ea3882579caf309c5295e6008b791889063e0c78d0f1c0e063472d418f94ae330c0c78cae9c133824688818f1961176649787211259175e2ec85d700d938260c98d119a2239740c68e089c7b3b0c133863124a621c417081bd2102408a71dc2b305b5230677d8d0904ee3b8244ac895020e2302288ce3b02fa144271dce5d030e331270ec17b02f23292707cd411931283e5078f3a9bf708ec4344bf3987a3ad45f94df59a2238240c08e969bab193c97586768fe7) (ReplayFast.packedGroup 6 0x9960658366811f023c140820b0d321a8c3528691258e121c421826485032af4305808f214e048c1e7820b0d321a8c352869105021d44256839f05b600cc03b927f08110a068d7851316062d9c590814d169e0a04335408f811e082c18883750c26180c14d84170a0e4b1c752429b82560f3c34c860b0d4a15bc30185710d2244bc12d80330cea04c4114886a811f2af435282db0416023c256839f05364bb46b8429b879e1a6430586030d2249e406080330cea23d48db8095002a4a74433408fa4fe082c18883750c2a180c14d8f59011e4f0c9ce429b8a7213441cf42658b2e2ef42bc420b86220dd434c86130d461a94301869105b2082c13292c71632121c14d855f083635a45ec8b3103222d2a14dc6a50d221a8c16c869904ca4b1c243820b06220dd430986031d4a157448c426584160b6418883750c261a8c301826509ba106c49484a71ad20b549258bd913a2297457f42658416157c55e420b86220dd430984b1041603e400a8265053603242b18ef085370994258820b05b24b1c12d84af053635c40668ea70ed10a6e58c80c115c1099616c820b258e2c642af830884170a6c356840d0c261a8c16c84dd095e12c434c86910aca36dc7058b3f00661be40a3820b0c16184c35286030cfa0992356c6130d460b6414d84dd094e0c441ba80c90ac63d6477880c11ad2005457f8bd9276a2972206c2d9107a309430986a305b2137430590a7024614bc62e429b894e12bc25882d90d32182c30986a30d4a180c348855f0aba2c04091840d05020a6c84d81471c1646bc01991d30d5a229c78588f50cfa099498846ad8a3e2d9c581866b83022cd214dc571081a1a64305855d0ade1a448db939d00c60a6c232c86b0df110362af839e861346bc57042d98ab20b642a983091d490b6616c831106ea1a64305856f0c061a442a98a3b096212bc2ab8f5924f2030441880331ad219d45e98bd115fe34942108a2685b3154c16c44098c161854301867511ea216a1cfc46516162ce40ab8b0c85b310241cf855906220dd482585571eb203046b4883d16962c6416c4409873e11bc105831106ea206403b85571eb21a948568b70873f15641cf85531d490ffe55f8a8c873f15642378309a58e24a216ac6130d4616d46b48b4b15a6055458f42b180c2019458c8e3b0b1d06960738b9880cb01940d286510e060ac406586ad0c5e5392158c1a500ca0c2432882d519aa1c0c283840105622ed216ac1a50e0601948d783090ca2033416a8dd90d5a100431883ff04b626fc5c8430980c219441cf83090ca2308414c9342873f01dc3288703028e050c40c84db05720b7441b8de7184109fe54c827f14a1096e00788b6834b0694032806104b60e7c15a93db065a184403c8dd924c2208a12dc7050a02096a1cfc065235e069457b839f00c10b5606684090d59096e5df8b651676057c5ae41a580ca069403083f9106e0d9a0d2c06500c211bc0a391af09662ae40d28359081a060a0dfcc8902da2f8a032c36114b6018404480650e061c44071929680cb0d9c52d806101122d6c6198b7f05aa0194694944b179a141a032c29d053219ac998825b229206fc032850096ff01843c48131056a0d625adc061011205245bf82d516b52dfe3c48bf902612d6e7e2853e94b71e3c97687308897015c02a844a916f014c07c47f38ca21d82339c01b01f1164e3328b7e894319445e2441193961c844e3440d94b613dc74e89da874312844e2439f8a7a337429f425b880a141a032c705099e199a030c3a100c21a9430a805d065a096c9db860b0c064d0c2b8856f2622018c03285e70ce6082c453811a84b7018402e86a50c2a0c9c1a9880d0c1622dc14c927f24a5082e1888375273a4edc7ac408fa0963882030cb5b0742017404783531f1a227c0309224811f0e84047880d128e32e4a38408f901a082c6ce83a1011e10245ad805d23b6096c0659355113e0d6c62487f30a9e2bec755425b841636741d0808f082210242068b5b00ba462438391af1046303c5f28677065a193c6e986950fe6164c12d902f220a179a105c80d16b601748c4808f1b3a0e843f9840923b60a6410591af1db6096e6a38d391d5606c407a839e811f141c6ce406180ca0144030808f0192096a6cecb5b00ba462c6ce8b5b185936765ad805d23160e845ad805d24f2249429e4d8da33a4efc1b24c2d8a7a33dc29f4c218cea4e5c317939c86131c1c9db8db704760c225adc3a1144201745ad835306c12d6e40683a128e24d0c1b34735984239ea1d0c3a100ba462c39a880c9583033c150493b9d86099c764878303d51cd639a83a12316017239ac3a100ba2b0439a893b025203ec9a082c310460cb239acac10e6a36741af473580ba0e848829189205e0d6c5ad8b29024a208c39a810e96b70e8402e8dfb06b6476c88281e70fe646546c68e7d185a3aaa560c3a1225e1e3a55ecabd15822d6c0b68b0c9b57021426d8144925349d449443a1a5da37bc1d08db500ba0d7c1a9880c874337bc1d08d9d853e4c521d0c3a106bd31ee6d5816d18f535e6180925f04090e8602e8dfb1bde03dc1a98d8d1b390ac63188651278e033414d405da25e0172136c3a11d09070610c929a814b0a64406405d80ba36d4052405d84da017429b84b280bb09b4052871700ba2034200870505324efc52f862f1892)) (q (ReplayFast.packedGroup 6 0x95612a89cc8fbf0d3c3ef4821843620841894849962a410a2c9c4ad206d0126024859280cb012403242b180920ac223ac04908e9211e024899c907b01244aa483180923b123c8c04921691d8e02489d88ea3012496947478092376239cc0491b491b4602493328d8f012496a46ad809236621c4c04907111aa60248c5484bb012412e44038092100a12cc04904b11a9602488b88b9b01242e646a380922ae202cc04900b1093e024824e8d3301243c846918092534233ec049283919c60248f8688cf0124233466d8092401a335c0491121199e02491c48c3b012495f461580924ad2309c0490ccd182e02491e28c0701248bb45f38092479a2e1c04923d516c602491e881c70124071457980923f122bac0491f6915ce0248fbe8ae3012430e456f80921aa22a5c23b06ed147605182350afd144e1868b7c814b02947fb88548a2311e48b08a28898704dca4a44bb8c5e490223fc47f1f41123630486110cdd121e55489630b4629ca00fc019003e0f942f141bf837e15ea232c34f12c9112e9cc82991baa3dc220dca850a4229d2103c689040d10361598306881316c44e043ff9c1e4f7a0dfc1bf13310fb61a6834f12710efe6e5817f030a36e2129c9a7122604d412941bf8316067c0df8cce867b0cf41df81970316067c65a43bf867a1444718819319b50cf619e83bf1936389a1dfc17f031232f219ec5111d2d0c4613193be85bb198488042d5825e382214dcaf3206509fe28a911681530ad4363406780ce02a210ac5f30985082e28e848c840f1b447ca412397e21002052c52b1a2d023e2768bce80bb0d1c68d4049811e012402b8053024612f2024c05d02461054024405d814a01745ee81230092182c30182070cde19c41e5829d159d081e047856f0ae21d8a02ec05d0247048c02480a506220dd42b18f588247082c024808f06221a64305856f0c0615c42ac8563040e1c543378123077e0fb454e8bd68417081c024860b0c06158c2324207811e15c42b785e10092158c1e78a0a8093012402980570416023c25e405d811e446c16e4049840e02941888375011e082c10a80a50092082c04786130d461a9416d859709ba20c402e421594d63d62103c20b0092081c047856f0ae209fc27c8214840f0124105808f257a446c16e8b6b040e41cc5eb4207811e0c441f6854b13f901260528b630092082c047831106ea12cc95e911b0906081c03683cb1eb20a6a103c311014a0b745ee83b7005615c42ba81190256049c58f8bab1662036410f874705c60ba41038b8c8537082c04780a5257a2d8c16a92c705350b76047884885370294574421589ee106a105c33d081a082c14d844904290a6e05286130c0615c42b9829b1d2a155c30586990e2a048c04783110d46102423b83ff02560b749a843ff811e15bc2b88a9d16450a6e30586990aae1c5414d8122877f023c50f429b811e0c442b784090536287a19ec40d011e15c42b785e1142a182c22f820b042b155c30986a3014a1ce2105c60b081a0294188802b0c0615c42ba8b6307fe012432b83bf17a200f41d7821517ba19c49388bab171a082c09086f10b85085618880a5077e2f441d7803d0cae2d8c024808f00562854423893f173a2eac10682290242407485989d7235e085204dc09b14220cf450b440d814a1594225860b0c0619bc24380a506220dd47ac808f081a2f5c1f68a1d143e048c29a804e890f112c305860308cb19bc1ff444b811e182c2b786030ae22854551441b811e15bc2b889fe85ab029416a883c881b023c2b7857115391026047881087ff023c2b8856f0bc2029454e8bdc85ab46dc49440a5814a014402992f5014a102416a808f0d321a8c3a884ba873f134470542d58812023c052844b00ae4a3c2bc839e814b0b540528409011e1a6435184b3251e0f0416ecb1909450b5616a80a50812023c34c860b0d4a26c416e8715161e3aac1ff42d5814a1024232840d0812023c16a9105108d103655e8409014a106c243860b0c061854337840c890f023c50a441b814a102434c860b0c061c5420d8487011e15bc2b890770bc11196301860b0ce21a6438a8464890f19c4232441b8c16180c33a840d811e182c34c871510190ffe04786a513620b6c5878984814b0294204808f00c1029620d83ff0812023c352813113a62ab405243ff87fe19ac204851287ff102404780610cd6106c352856f0aea121c20683fe8cd710242bc841a8c2b102454f4579811e1a942b7857500c22af48d082dc8a27023c535441b88360d9c204808f205e4a3a243c40924de2de47ab4465811e20321cfc08f0c16180c338839f06c620341a9846e8837102404786a505b60182204c55d011e1a64305856f0c0615c458081230812119434c860b1602048c047856f0c0615c48e985e10835119650a866f08372a7430586030cde2de4047831117ae2b5c1f78a1e88131a942b78575081244bc16c840da34204c2204c6030d32182c5808123011e1a942b7857505b2468450a82dd0cde2c3c75b42d98abe0d9a16ac08f0c1615bc301857115450a6e1bd88e48503157c98a4215973a2e3413b8afe8417082c10f82151701082e5d682131725023e105808f025a4d04047812d04163fac30586030cea023c10586990ade15c4348910508c9023e04786990d220d9c33686f8811f1a64348808f0df1) (ReplayFast.packedGroup 6 0x1b5c179835506b61c0c04483a1013a3f6c570871300ca135c263409d8e060d541e486d701120e8404e833f1fb2094c179835306b60964389853709b6019212cc0890dae1c0c33386f924da0f3c86e9363214e41f412c8b990c1e180420b85870d51096612c846f085a3a4ca3985451bad10b60c4842d1c2d11be675842d1939096665182e904b233ac664842d8a9e51ca12cc181033639da032cf9726061b5c38180890df20f3c25a812b05ae09640328bc6867f0f24011825305520bcc1a98289067610b4237833f046a45b43d687ab1fbe447c82e8a35094e228c516433f804611bc09e833b06a60bcc12983c9085a253c4ad894b27b2202482b833f12120a5c14a8ac888df255c01182350676094c154828908de28c2216c53909d2255c541804f0c8208d436b8289146253dc051911f0a3210f43c0873720b620fc21685ed0cc616bc37c8089095612b456c899c89d3150c144813d0a1e13a462785890a2224244018297052a417475c8e6f12a113a6287813d055208d48b687ad0f5e3f7c403911f0a2213a4514458984661f6c231894e8a730a7c14e93630a8639bc29c43c986760d4c1aa802304a60f242c48ed712c916261448589055208d48b687ad1fbe447c52281cb145116261548957146208d4237d11f0ef63de409a8fe087930f241a98355004611bc12944ffa2164a647ed446f8fe211bc0e58ed7254628a2237ca4525462592204c0a319d50f261aa835306b614cc1e482632216248c14c8fd915c233bc32d869d06a6147c63142638a664374179835506a6098a1e4c35505e614cc86e8353009e098e37082631fb50e863058fe884c711ac2529299003e2b1a129c02306aa0d4c19d826305320a2449c8235135e447c3bd8f7904a50bc688f83d910021dea131c02306aa0a2419d89c504c624e411a86410dae26bc051911f0f021cdc82d883f0b3626f46aa8519085a17b433185af0df2222435c84091385098e1aa89c500460d6c144833b04c624e44e389af046a447c3bd90191ef208444dc853321ba270c0278aef0b6e12a47ed903708dd084609e852507b20842131c3550741008e1aa83530046269a032c9050dae0bc2011c06506a60cec13184ff13da245c312893d0462166c4f28641004625d462186d70e063f6493589d50a32028c21e917b19fa34146918afd15f21dec16482c70e263dbc64a8ce307a219f48438227079216242b8459b894e013a27fc26300ca0bcc1a9829509fd008e13180650dae0bcc1a980890df208ac01184ff852e39bc02789ec8047019436b80890df2098c5e385af06a60d6c144833b0b36008c21c89eb09fe313449e44ff904e1cdc49e81f509fd166e36b87030c2913fe32386fb11f608c4051891484c7019436b82f305320a7c14e89051592098c178c08916de1be409587cc84c70a641798065120a421c1a9835b06aa098c4f58fab053a0a7c737910b05e224cc4b98971121625bc0fa8647046209fc8b988fa85e3245c49e89e913be07d40e681071bb5098e14e829f0ca2172c9d38779292e0f047378e70813b088c30f406586a6019436f89eb0dc21b041ad833b013a0a6448b89f1127a277c11881f50c8e041c47d877d0f2a400417886f10b3502761a980650dbe27ac1aa8fab06b60cec131809c88df13fc47a87b0813b0a244f8893d13da1b4c2db809d0df5098e032870f0dc20d541a9835b0e060cec34684b704c501961aa835305120cec03287f908de43744f589f1127a27b44ea80a327a511be032871306aa1a341a98703062211bc68584b686230d6c200845d107a211c18842638802117441e8263019627b449e89f118862f1c48b8e191bbe18ec6e147f98b1e40d2032c35313e20d4c4df89eb00ca43744f687f91382278a3fcc5330ff1270686e89c113be0e0c4ed49c193da14d43fcc72513c901961ad8353137e27ac86e89c113c61fe4a6780648ff30d4c49e8299122e08c4144833b13be228c3fc8fdf223e27524e0c53300c926fe1a9893d06a627c40fa83550b2a3eac1a9835b05120cec369809d209a1bec4df86f11bc205e471b49bf8de239ca369c64703ea165414489bf0de2313436988270e6e23ec1188aef0532245a4dfce7319ce06046f046d383ea1b4a179c35305e62292369c6fb1cf206046f442f386aa0d6c19d88a105521e9c021803f11de223436981f50c8e08d447d877d0ef61e547bc82f31fc2538c0c68cc89363049c363499d93c62484198898c872f0ec41f790d9072d11b6044846d22e123ee1b0836706762d5a471c34911f522de9668e3a88ff08d41a18fa31f4a429210ac21508fd069e0d386e306aa1d043a482b3259a238a08bc34d26ce44f2074c11701d222da4c2ce3b1632069a040d0eb010202b24aacb2d179520e641391ef0e6e0634143463b83ea18ec8018838905f12ac2568c2e8e4327c439089f28c3f425c30f463f8c7e20ba49fc0890db61be425687cc925324a46b28c89032a350a494c929193205ec6a84929831205fc6434919894a12a44b343bf877e395470181791d1d23d682683668a3f4b1c16d441b8a3e106a472cc6115c11d0e8d7878e8e3b1d0c38e48b9a0c60c1a45bc68d05b5229e31885749123028c7ef87dd221e198498442ef8d920bba1b8c371154d0206040857090d70a9c07a8a0287b70d4c1ed48678a5e37e200fd3f1003d))) (q (q (ReplayFast.packedGroup 6 0x10c299853504fe003400781450d821aa2190c01111961b4c45a427f8ab2010a10ece630cc2391a021c27f0086014c02b84bd0f5212d2021c33f064209fc12d83e100a601440228043001a00fc0208057213613f490d86a70d3612e410e83450b56171c183836f2616158c65083ff02ca375c74d847711290d161a288bd0642015c029827f243612e4007800d248e050c12d8045007e01046d4813b2642109444a80f511250d16190827f067e13f4007800d248e050c12d83e10022014401f80410ac610ac61c840b0caa15d219fc27f00221e9c3e2804f069623aa13fc01100a60144022800f001a00fc020805500ae051457081ab0372158c2af83450f4e03cc1ed827f114a0d2c09a84a724661b14765825b067e30dc61d82db0eed0d16006805100a6010401f800f028a2b840dc855f0ac60d1453288bf0a4a23621a2c25b008200fc006800f028a011469583451cbe398c7708cc4868b011401f813702b236a4457432180a60144006809511520d140dc85630abe0e4c190800d001e051401f804504b6316c53288c7117e23642778662864300340078393028a01141a2805300a206e42b1855f03560c8404a80110086015402b87030f4e3b2c07983db04fe0d2c37092330d8a096c19f81a1183635a48838bb286970044027834a8727014c190805707261f1425c439386420e1e0088eff11ed0d16007800d008200fc5708143062e382c0088051008a015c22b834506ae1f1402788cb116a0b3c28e8898868b014c00780f9001e0034020803f15c2050c18b8e0b0642014404a801113323bfc16743219152010401f832115c2382c3d4800d00a20254008805300ae115c1a284b48697232c442870f11690d16020803f15c2382c3d4800f001a050c18b801104b61a044cc88ad059e166c21b88be8643003402880950022014c00980570372158c2af84a7070e0fc445689070b3623da10ec8ad117e14ac46841a180b20b6a081c18519a100d6328857080230d1400892c5114200fc446823b0642241c1a586cf1bf622f493c82991ee20914437865700a6014402180350082028c297913d10c2414c0d088ef0e26226c6268b8f193e0e4c2d7821d02064074a4981b919910686007800d0b8a193c756866d028a4f6a008c345111a010c02080110f4e51d491f83530e26228437088e3119d00461a2801106a2312a008c907111a0d3c3258045002222841fd81a1119e10ec42f905d294a23121fdc8a110ea2234477919911790d161a2877b10e90d164528135053216cc44680450ef223bc32388a50efe241c3658907111a2294007800d02860fec1ac840d11260ccc1a2805d2172142446787a911ad16ce021800f001a00fc02a8057114a23fc446877b10ea0a640a1813507f61dfc1ac86b511de1e04449935d11ce179c2d987f71c911e0647f89070d860ccc153927711791dfe3d3865128ea23bc62288a10b5e41b21fdc043007e01041fd477b911a00344528335001e00fc0a1813526be22f23bbcd57111d1b0646786c11179103636e840c8b8b011402185c529191c4e389888c8e6f34f4430471391de07d4450470f8146011401f8b8486af1b8c1ab870e881b010c020840c8e1f0aec75446d3872a23aa360c39511dd02b61a880ac8d6b0114021864f26b11aa6022803f00822c12344c46b0e0a1b6c2a6466f81da26dc0a1466390b21f2a322ccd30312061465446398a5e1494545461f9bf2291a30ac089164e15ba305c189192117f629984e109be183c34d920a8bf3192c21d45f5a2320d0c3ec8f791fc102b6056887c8bdb21c42b745dd846a0d0c44845cf8802162641b87308a9f3a6c68c81811c1914e67418e990f7d1476083813a8a2335d450344ff8186516a274c07d19dd085635b84630d9e0a9410a44d795c22c6449444c79c6239540b181671aa230ac58c830887f7324c1fd44ada1f2466c370860a87430e8424f910a890f26c46ae446f8bf2490a224c0e721f1043e092868d021e0ae416d442d82564b3434680df1f363f34249873888470f346184371a7e24b42132c407273507ce0f98d011e4a108479041f383e633ec20f8cfc83e7108c647413b8eee32c2047c13b011e07cc33f8689100e173c2fe85f5296d094e0db81b500d900ce1b88a66805f00bc37a8253005e112431784b100660f841b684fd195a4934132403384a600bc2ef85dd09621bdc21692ef00660d9a216c02f094e16bc22484bb0c890f2636b80650d1d094e01785d50d1613f413d84a70dea157c02c8553206a094a13fc8d31166220c17689ea84c7154c57042598716006496f402f889218bc3379493096212bc14c8679053a004c008825b1486477c1c5802f1cc2079a129d0691331027604e854f1d0e375c1748e76813b385c79282e91dd501961e4802304a60aa419f8065172e1f3c2cd82630ca6121c520406587920cfc7ec825300460bcc1aa835b05120cec032809d21ba4d8c853863909fe2c246778259126a258c198804f121212ac2568ad884b310b440e8a3f0f5a07d4145409d867e14dc28480650792094c011870105120cec027809d025e0964237881d085a1eac5148a35145a417413f446f92a2253c4ad89630daa09fc23089050fea1ad44af442d846a1dfc40e409d8e26027212cc981126a14744c4409d87921b5c38180590621019619f8fd90792) (ReplayFast.packedGroup 6 0xbfc5d28baf02fa2d640a581b3078e01146af84b9172a150c2ac85630dda2f045dc83130e1619843d2882d0e5106ce5d889d1156e06cc34986ac83672cf40d9855f0ab22eec26f8bc108ee130452741b381be2adc2b485670966357c37685b1075a0c4c5e187e70f41052e0be8b59174a0bfc17c8121162e009c17180df156e15ac2b48483092612742b78bb7007a06cc5d883af07361f0c3e087bb0e5a052c05784770aed06ce2498127156e0f1c0d98bc30b6208942c19357218a4bc41c3868b2899011611180448367009c09383810b8a1f1c05787a3001e06cc1108b728b8b12745db803d01be0e041d992f882fb049c17d8baf0b8a05f48be8b3c8b8b12640c58bc08b472adc109821f04322e0c5e18b7305f20bfc2f64577a62a157c5dd43818ad615a4241849d176e0ecc1cd414b824e15ac2b3837f07023d1c0a583ad076e0fa45dc8bb71786158c068932f093a0db48e5412182422e9455b82130aed04867cd82e3156e15b42b481210eca07e42bbcb8305fe0162090c2c5174a0b8c3ce80df81be2d640908ba481bf037c5d2811f023a2c5c3468b2a81bf037c595811d1749148e001807300e22bb408cd1af1595037e08c80df162e047c5d2411982322adc91c8fcd09261ce45d28f9b023e2c5a265cf2d1bfa066c68144ab9a2212ac0ca8191194d12ae65e819b1b75064e3418a190886064c614816d1a9d11e63f884791fb614dc23586e121ba132c00f84ab01e6164a255c4a309560e92265c4cb08f311e4370895b0b2e48fc9b1850914aa51d44f28a7b046a118c3ed89bc88f311e409b8a7a88f3256c53d8a9714aa165c2808463146a11e40168805100610cca3987ed0a4617744f24523974649444c88c572779132e29b922c840f168c083852b072a081a256c46b0dc21c0c0448739095912de14b829500a110361798553007d0b1e2418107096e377469a82c71a610c7637c82290962094c2064153a25e054c47e84bf026e051c40d8d4882a7299c2788247099615dc25f81530a463dc414c938503d608a4a49850100c209cc18e45238aee299c27884630d66159c4978969103618a4118847b148e21e43f7415394ce13c412384cb0aee12fc017853d0a0209cc18e8523151e47cc4a381528a47299c278881b1b610c7611d8f7106ee4e1456f8a0e848f299c2bb84cb097e0c7412394ef13e625a440d823b06ee4e148d391af148e14940518c971932154c2804247925e2694314856713f22acc4b4824704621dbc52386ff07b218fa18ecab30ace18844b4831d148d132e5338a2306f6269426588030fda0ef2265ca7d14450ef623184f110650a4e180822fa1820c0a10ac5270429082e2918f3a804727544f68651127a082c4e7802f13ca008c4f1945708ce277c11789db0c9a4d8c28486d70d1e0cec23082930b5e172c90189ea8527028c3288239077a0a24219911f11121df42e289ea841724f44f68293041651d44d3429393da4d8c48285350a6e132a105c9d5014627b448289e90ca2277c36a810705261f3c4f18dcf04150a4e4ef89d513ca28044ed402393da241436b868f0ca2008c4ea893d097e150c4ed84cb288a215c1498804899727544f189e513d2132c4ed466fa37a0b6a30ac14104e1179e0ab8e8e8bc703d46a745d78cce2e622e8cc45079a4e622e7c1df0f11171e37487388b8b4174571440b8e920c0437492cc80130024327840b00c613ba004c64f089e00222d9c0a30a8201fc6584145a19e0512142d2c526e216cc142835128f20d7a2d9c351084a0a141cf8ac3053e0d7a2cdc3f113e90036006866e8aeb003430a4253801a094a236c00d08d915ce006882e8a73003449f451d801a246200fc00d003d13be0068954899b0034424445b801a174221dc00d1cdd10360068ea68817003474843fb801a175a14dc00d05350dce006837287b700346d3439f801a292a1c9c00d11b90e1e00692ee870b00344394031801a00c2002c00d00090db600687cc815300340544357801a2dda141c00d05050d2e00688cc868b003433c433f801a29fa190c00d07090bce0068b7485d700345a942df801a1d6a0eec00d03b909fe0068b2c84e30034592425b801a4a9a0c1c00d04e101b60068acc80af003416f4055801a1332029c00d15b101460068ac8808b00345674043801a2b12020c00d12cd00fe0068924804300344814013801a178a008c00d0041003e036800d8022014402b801308b6014c02880130372004402a800f05420d8c006835304b5003e12d800d06a6003c0298051002606e41b1400f801a096c1ab87a700a6014400981b9007e0104179853915ee43bc705800f05461f140c1888d0a92232445888db0b46225a007c39f00850036009801111be1e9c007800d028600fc0298051002606e4020804515ee1aa400880570a020bcc3e2832108b6332a12dc0130022237a022c05300a2004c0dc800f001a0112009c27f0086003c0068553002601160a1834480270114383834b24f2015c029805100aa28cc31b80430aa6155c19f827f00260e1c12d84011c161364191836d0b620e2c9a685cf06cd01161a5805105d649e402b805300aa28cc31b80430aae0cfc13f8011008a003c0068013007e010457b9167070e382c6d5857306da0e2c86a86548697010c2a9827f00a6003c07c8730868b096c200433f8f4e)) (q (ReplayFast.packedGroup 6 0x77c8fd85f2807346bc01c8c32809704ac9b940398072011e06192f323b1011634d861c80770f3c61840398072110c702815b180d00e66a78c2902da110a015c3c1007a0eaa014c2b90261009ea748130804b08a42c3933a800700ac5d88003004a2c5c0598b59004e2eec0148acb04ca056459e4029804a2c5c013816f1775009e001802b17620f1401380b316b2101495c4027800600ec59580b316b2156c5e0819b032201ba012c02b1762000c1e2856d0ace04ac01380251596101c06680470be20e3c0078b73003a025c07e8245225a07448d980ba804b00ac5d8812b00060f1401d8b2b01be159c0128029172a034c03683931bbe089c0268ba517862e0c5b987670ed60ecc174875d0e962edc866836b058a120c07d80d7021100a6012802b1762000c55b802917860ecc5db92b300b100a6013812b00562ec400183c50ada159c014800f017608a43b38b730eba356a014c04500050096013802500562ec400183c500762cac01c80df00521d940268b95016e1cf4405804b178602ec022c0d10089012e01385690ace012a026c12b00562ec400183c500762cac2b480d30726377c11380b08053009c012800300562ec401d8b2b0072037c2b4856710521cb405a80b716b22e542b183851a522f0c37685c0804f04ac001820d0726036a012c02b1762000c0138b1700522dcc0128acb008f03341e2812b11aa003a01ec6d90dca12e2001c047159600f40018b59258e058458b4047807a011c03e91ac808f000c5ac803b02322caa01ec00316b200ec06c8b2a800700ac5d883c7025a00f459e80471596013457680c3001e000c0aa8b16809b00ec0c68b2a800715ac2b6803b165600f459e80dd008e2b2c012803900e2000c3b38bb9017200ac5d883c701be018c106873b01760ee45e1404780562ec40398bbb078e00f459e804d1e92437c27189970ab2011a026c02b176201cc5dd83c7007a2cf402385591abe33dc2cb404780762cac0c88bc0807b00ec595803d0abe4c540618aed25da066c5e0403d9776011c01d8b2b1782066c01e4047a4ca2c5c0968559154a05bc565404581662d62015c0470ad6159c0158b17009a2ee405e8b590ac601141be837f07d211dc2838bba808b01345dc83cb017a2d6409680d1001e08340158b17076e0ebc0758bc3176e1d9c3b9875d174a01145b940bd809a02cc5dc404d80562c5c023856b0ace0ed47a3837d08ee0fa41f78bbb159601cc0268b5880e70324140404d80762cac0608118805700ac5d2404b8cbe16fa015c04b1786087c0268b590ace15ac02383b706fa0fa4095802b00762cac01c8ab70ada4b1c07c86a500b22cf406b812117720fbc05e8acb000603040398aec82430f2c063855d0aae309c5dd40c7896a1b6c25e404d8ace15ac023804b17860edc1be83e919822b2c1f792bb1771012e0958ab70096031c5db8121177201640158569183e1bd42419357160e158c3e4804d16b104862b3856b008e012c1be83e9025600ec59583ef159633048de8b5901b305e459e40c782562adc8df805880970f3c095856d0ace012c1da83af17722edc0368b9501662d6407580d10ece003c3b9875d16e6074c0e882c5048a092c51c8aca816700ec5958179030201be59e934b15d9011e015803b16561ef43dc876b008e2d6405983ad00960ed41db8bb9178601bc58b80bb018e0462037c03b165600e42b6856b01b21cac0c0806f23862bb205dc03b165615b42b4812b18622e943558b828167011c5ac87b50056013601d8b2b0072037c0bc8181167a2bb48268b95017602cc026411983022bb2023c7bd0ed603ac3da802b00762cac01c80df008e02bc067804d01b72e54059c21b1749011e06d8bb9025a1ef43b580eb0f721f04015856b0ad2011c5db83990842465457640478f6a1ef401d8b2b0072037c2b4856707821a1c106804d016602fc5768b951d62377c1138bc317062e940238b7281b704b43de876b01d61ee43e0880b00762cac2b4856701a20f2c2b1800f097a357c10686ed090617045838bc3176e30c406d40eb80762cac2b483b5076e0ebc5dc8bc3176e04b4068842301b71dcc058cb83174a083c5b9403da4962bb201dc0eb0076272458b403b807603ac0588bb10ad2466c241803d0f862c1c24e8bb6807b00ec0758449167a036c0588bb1005615b42b585670f7612745db803d075e000c1be807300e20fa457681e3159502c601d80eb21f200540588b3d0d1a2c5c0aa815915964b8c5dd40eb81622cf401d868d162e05345ac40b180764a62022c56d0ace0b2c0e9403b956e049c090803b008a2e0c5d28e3b0b46087c10c821b0d2603ac2498bc316e62e541e782e1037a0e2425c85811c22408a022c03b04262e9201dc121162e009c09382e301be15b42b48045170600ec0fc876502962d640be811915da02c439683ad097206cc5dc83b507620ee45d88bb71f862f0a0d9d2ad03122f0208cc17d05c615b42b48045170607e43b3803b02422c5c013856b25562cf406d800300e204620bec2e30ada15a40228b8303f21db43e4856b02f9052e171856d0ad201145c181f90eda1f242b5814b02fb120c24c849d17822edc96c839d1772109c8508aec82970b8c2b68569008a2e0c0fc87670076048458b80270ad6274459e80db0a4501160908b17024e0b8c06f82f905f6) (q (ReplayFast.packedGroup 6 0x9ec418839f01b64414817828526b60b8c32b86ed025a4c541c39341015e030c411867710d2172c2d885c32412318c1838b9b040a32fc5fd925717fe394462882171a3a1cfc41083b506de092c63440ab84f61d8c00b836701b623c41cf802306b2227415a8129065a4d04411409d85660682011cba701be172ca3a8ba9067601c41cf85af004605a404e817d0156244c05584f5137905f64ad84f5121105a6038839f002e155469940ab826a0aa40898a950bea28fa011cba70cae02ac01140df8ca2005c11c8168815701c41cf8651002e02ac06f4113855208d40c740df81be044c0b485af0b9605f20c7c64703ea313441c906c82fb04d48368a1a81bf51d406f89aa82d301c400b92bb0ced054e199886a8227250406fc071073e194400b80ab8c5e155433a409d8cae008a038c367002f0f2400b807101270d6406d4071853a005c04980df061e08240a98007053e014414c853f015601c4089809d221637b4677409d81562fb4885809d0a32246a04ecca307fe0274164896a82270a7c0498007002e0a74028853f0156044c9638ae080e309ec06f8093053e005c14e80510a7e0c3c0388299266210141fe84471c86184c1d4823f04820f7c138850082ab1a5472e415381be0a7414c80dd01260a7c14e8051092a4bf43178071053e0a7402882990a020f8420b812b0ed1052e05c83968243052436840458d260112015c49b005504660108614811f1434047411186620c7a087c55325d90426021884c81b7036c1af40fd8e06277207cc6ed1b2103ae12e874681bf0a7c14e80510a0e01c614f829d00a2024c14c80df02561254038912e81bf001c14c812281bb2dbc2ea8e6081270a7c14e843a802f0a7414f843b01b61b74142827b0126037400b83070d2a0afc41a86650cd21b441884017853e0a6406d809301ba0a14003829d00a2005c102864f01be051c7dc84670a0e048a06fc29f01b6024c06e829d000e0a140288017040a193c13d8310802f005c65f80a70a7e2b8206ec6dd04f60162049c29f053203747cd800725564ed400a80930f1d03769ad86dd04f6022429c848681b7001c1b040d7954e054c54540cf8c5e104a066cbf5148d02ee54189ed05da290205accf11389027e20889bc813749746bc40979f02269a038c58b00e101f654a8723155d016e3bc812d0d0d00de6d98ccc80171c8c4f940079b6a1564067800b00a20d6c0059145073e06d405a80ff000e033c14a822304560a042b184a72336025c2a8803700fa016c1f689f880fb0b944e284cb01b201f4498896c812f318c17289c50a22360a005c1b5016a03fc003835b01760e1404d8295044e088c04b800a813706d42af83850176001c05a835b04a62b0425283932336033404f925d21de3e3434a869d0d4e0b0c78c801105d601dc04d409f816a001c1ad8511013e3ca4797865d1245033682f8ff9009e3eac703409b9fa60e4c1e383c1055e49a42c885ab20d235a41f8809b1ec1025e1ad80cf016a001c05d8ff9006e06d407f80971d5e03341a78349139502ee2af8007016a06d41ad829900820a7413f902d094a0e141e383c1221a466c732848d1b1a3f6405d925d06560c9c9aa8f190c2a1a542c88d6920d2198c7f1859a8177318c28884ca816f42144d2409f98c60a6405e4037a626227a005cc63001616f48cd82e5009e2712005c51100123c3c79786f1134500266b78b88800f06d406b800906b6001c01b829900820a7496f919d002e005400582050602147491c40378012035c00391af016e06d405a80ff05c60d6c06d8253075a02ec75780d3017a35b46818d9717123b0401b809f1e1e047c0e040bb8dc602ea069c0d31d5d036e8d780d7001202d40da835b00d60a5411189b51e664c4c96f801518c648e42de921b1d5e08f471c8cbb04fa393a06bc35b073e12dc36e8ac128f208ac5cf91a4801306d41ad916705760ca40048ac128f208bc4da4009a2e218241ad82bb065249740da829d0012036ca418302800f157c003829d036a010414c80b501fe0d6c63180d9197e035c06dd0c10dce4ea206bc147197e035c102934f2782431a06bc3010606274407386a70a620baa003c0b7016a0d6c0da80ff01ae1d0407980070aa614cc631814701b3057422140b7836a02d407f835b044e02dc0b4829904be12dc96280bb01af02f475780cd01a70d0c1a789f2819b365c633816f0abe1a0a05ed10711fa1c7c4d1833313e102ee2de905f0222071205bc0b5036a033c1ad86dd0dd21b9c37190630602430491c918900364bcc9aa829904be02dc2a9819314262fdc0ae40b7816e389465b910711fa14b472b40b7980236040cf8197197502d61ad80b50f1221fc71d9451081502d60da835b021e156405a904d237a0b5c41b889d05b61a7438c851100b7132c02d816d18ee2fac0cd8c14816b02d41ad91270ab2043c2889195095502d61ad91270ab2043c0da80cf0e32417c8a2902d0e363f6434e869b23f6180430782db089a139407c82a1003a42bc12f85e1016e158425580b5032e0b5205bc4451ad2063a05ac4ab1b1e115432e8e6b198e066c6e240b38a2209aa058c81114cd025e88089f90e3e268c19b892c80fb03dc04b925d00f9025e07b8cbf00fb4d54597865d0c5501c65b780f9003622ec014406f93da0cd4495406d969a1c1c382823c809b) (ReplayFast.packedGroup 6 0x486c14c84e507ce4b8413c86571fb6129c30f42798a5e10dc13c42998a624a647ed82f32436129c6b54283a532487a13ed29905e507a60f4867317dd09ee1e680d1001d09c6374824e84d706440ca8cae84cf4b3471d80e884cb124c2e3414d84ca02240a6426597aa0e820a6ce9f1f3636b40939037029a398a12ec6a51085090e27c84f71409090687c8366847f0614606423998862f1c25c4221837a0884831908103d108be02082b500e2208c28f832c844b1bd402c422386a6036a038c2b500e20b6a0b6c1d902c605b49ee4071825601c400282b5166e009a038cb3700e1087e1b68676843319ac00f857480d3195c034421396aa25a2105cffd1ad107ce661819b1b8107861058d9f02de31c20eacced0cc234120e9cd850ffa05b46c541c38ab64d020dfc8651d7e0b3478941778bfe05cc0b18cd91cea09dc73f41739b0e35f413b8c9681f73c9c0f98c5c80e704844b5402f805e04b4962806b019208ec039938727123fec1fc885b259218dc31a8019002a01d47c7832b065a0e3407d835323da4cfc140869d1ad205cc0e185e10b5a30ec75780b10c3e0e4469581770a5e085a0b9cd691a762ac461d8d570de225dc058899506f63d42039c02f025a4b1403580c904761c1c0b9807327b60cb499f82810d2a1a7433b879109e63b9461d407381b601ac8d7939b258a11240b9802f025a03241a9832324ca2a9499f8281292601cc0df8d3b16be36140b8819b1d1506fe932889d267e04b45528707235e4b1418b82cf0836129412d81e10d7e11d4772821280e701ac9cd812d154a05cca4980c905023c6499f92c5212e0d4c8d78449005e305c4e28121037e003c34384a500e6041c53941bf83aa046454184f1016105ce114818280e704ec30f402f825a4b1403580c9047648b4039832d089242ac9cd92c924ca2a9499f8281005e425c25384af00a23c6411481d503c24a3408c83a320d2305c4e2812118ba116409d8da9020e11dc52441219c363bb41748f2680e70b0416186a70d3a1a5491692c500d6032411d807305d6048425384af286e0c748d79387259218dc8348d691a550486510806a80e701cc035c23b19ae048403583670abe140a035c36700d604840829385220a24ea035c12104ce489c08282e100d606fc11d948519ae3b0c25384b1095e51341b3856304a606dc114845b1ad2055469d832d0ac6403c1d390ab0cc641a41f889f682430414035823b19ae3b2413382f323e6074c26e812102e612bc0ea82530e61074e16c823b04ce3b2466b8120820b0d9c9ed806b24ca4c82035c06b113a08ec082869d03a60cb210bc98f13760c34544406b8476041434e832d06ce492c34d81bf290a335c764880d1d5e06dc0da861f014601ac140869b1e3213746b4802b10b2349a035c23b290a335c76488f308ae137403593851275084e0f9861e83f30b3c20d410583f2152c08241f9820a074c9ed41739f1e09c4269938c820b4b1413392271d8608eca42889d05c204142f08173153a07e2107cf151bee066c67c41f998ca3c5c0b68d9482e7227411d94851dca227413392271d8608eca4282e1020a2a7444e8267244e3b0c11d948505c204141b385e1037e05cc0f1c9a30e3e26920b9c80d1d5e05cc6398da11cb205bc79c855d1e7905ce16482e71b0a3624605924b0aba05cc3e941bf9d860d4c0df41d9a7be3504642818507fd06fe8a790ee82430bcc09f8f8f0e0e141c9c684dd00221a4c34d846b03b219f44a4873080934b1c13140358e0600d2020c04905320a740038123025601041c983c7079e399409080cf277d048600382990092048c9638c328093083c963820f042613540a480070532005c0f19343209a048402481f9037e01945fe87d11a8e1bc410b8a98837f001c0df42178362537c06641218c1218440908283037d04861218120842707e4280420f800e005c0f18fd915c22c64003801703c63f6419e820d03f20a6422e8a5f189215143f8420d898e135c0a685e683f3001c00b81e3053e14740fc820d041e2b848d780a70eea1e3a107c299053e2c649da92e908b908360fc8065000e147400b81e305324d0c955904d258e2664677908513f2227452c41f9800e005c0f1829903f24d0c82692c7037d07e67ec833c83c7154c15841d3a4ca0d9a070c0e1103223a20e8c8670c3e14ac53c41c5943e288a0e0c4fb135627ec0528a1a8367288c5338a7915a22a9a0d7cdff0cc237aa0d1c4690b75068627889a8832706d40db800707f619da0c7cd330a8105f67ec8ae081bf156c03040af802e02bc1cf8366815f02bc4ad80af26b6005c06f817d0b96193c7818239126a257c484894f128206bc4a540df81b60cec00b86311636037a0bec28502fa4d6c01186ed126a24f44af8887111625844b489090c861b2c28d8d6303461c320bec27b0ec5037e13d86dd01be027449a40df804625a4142893d09022582057c0db002e0d9c1cf828526b602ac88280df02aa470417a8183262a099c0618c63015e10542ff40af802e0d9c06d839f01be4c5406182f5025a4d04055828526b644148e081550306099c631816905ee390468680af0d2a488436e827b10620b8c32b86ed0a0e18bc884928d1faa4fc45fd925717fe314410b8d1d0e7e20841d8824b18d5037e05580de82d33b7477b82771a09037e36e801706ce))))) (q (q (q (ReplayFast.packedGroup 6 0x12fca7784c9109e118c40d809d010a1bfc08c89f904760ddc25284a90de611ec029865f0fd22c4c43b409d814a1c7c001834912d102562f58d530f15021625f906914f20a9435886ff0d92041c23482ef0f2640642378aba80bf000c17180a5062e03e2001c0a50e3e195c0018a8b0c3e017c4f98eaf01a6030202fc0a50e3e017c4e580950cae187c24180b100062a2c9c88137134a091c75793d907d6201440187dd0fda212c04283bc812b195c052871f0162000c54589cb14f202544f99391026e076a04ac71f014a000c54583170cae3abc069817c80071c14052871f1396017c55786e7013a000a048c3e109fa18dc048844480c745ec52340038e3e029432b80b10d5e04644d2881b012a27cc47e8701026a0a9c0018eaf0c8208d4a3f87ab0fda1e3416882d30dde07240318a7908c22db423e8b1d09ce13ec1ba8aa7144643d41f088f90d26155c26e40638d5e029408c86572436187c0e283d30c4613ec945868508f5000e38f80a5134a27cc153870111fa195c357892f0466044400187ab0f1a0b44377884508c23abc53c828d00c5025638f80a5134a195c05889cb00be2abc373811906a24b1415d892f13f23abc118828d00c629e404a8a2307c213f414d8141027e0c0c100801108e23c6430186bf0aae0c8204ac4fb0ee242f2031c0a50232195c90d861f1d6a071202fc0a50e3e272c08c86570b2a16dc04a89f306a24e44962892f00c62a2c40d81750a62486c8978357038a4e740458c031816302402f819f21562f7a0bad3910e3e029440d8657258a24bc4d285b70b2a04640ba8aa70bc206cc0e684fd1d7635dc79881ee82eb029438f8a792722206c32b80b1134a4b141a8811902ea1fbc82994c5148d05d623086b116da11f427384fb06ea288c1f0863307ea0a6a031c71f014a4e4496282bb06a212fc09b806313f2078c374871f014a195c058881b29de0d8c0d58175060623843a641e3814a1c7c32b81e314f1018e38f80a50b2a195c0318a79026e4e440f1c0b103b712fc40d94ef126e40e426240638cae1ba425f92c506a2310c5e381db00c6078c2fd820483c71ba410141db85760d446ef8302812b029438f80951395071e6d6855d1b6102563808317014a046438f86571d5e034c11a81c703b62694153861f012a486c0e2862307a650543d683410631076e05286571d5e0c5c06981c70d46025638f80a514f216dc32b861f03a221541ca882520b602520e3c71f062e029432b80d31d5e2a2c0bec0c1148d053612f8b86814b0464052804f115648442de803d067605342db81c7022605f20e3c8ab062e3b5a0bec9af018226e20a6ca8112c228fc1a180c081d31a6ca7940a58232029407485bd009d03a61aa8353134d029608c80e9127a28f41a9895120be252c4b085b7014a253a074c119069203a486e86df0ca648442848533246a277c4f1823d04ae2752074c34905c604640a689eb147a0d4c5388107147e14ac05180e913360bbc3cb87991fbe1d5c8bd81a91b26249a074c2b501d201fc653414d86920b8c08c86570b6e07d4a4d863b103e209c80c879b0446245c2898975056e053433d82a3055642bc4f485e125263b9c771806506723b4c3d9875f1075053617188c313be00f44ea89db13c608f49ec41198e4a1fc2076c6a7057a03b417540c181821eb44028210818308d444840958146190421784310cba1df48008854810b0ebc1b48598807b0034298921b08d61c1425384a5007a0c5c04a86e500b2030494c813f0282128c5a382c1049e1afc08c80850aba485c167899903b61e1a08cc00704a617240fe81d70459025601e853105e6025424f8531007a0c5c253800d243611ac963813f02323ff417580850ac6001c9cd889d1a1a0b3c7728528810b14c490d85651b6e021416787e08233157c01e92c7062e12a4252800d0a62486c1b380411e660b3c4cc4095807a030404a824f0646036a060c53105e50256298846b2532128c253803d0d7e1a543828059147a1294006921b074a423c78c855f012a14741b34095862e0b3c32a89990f061e1a01ec4a7001a248c28e803d1a1a4d2499f9076810b113c2288ffd0c1e186c3038531271a11ac254827f012a021434e826f15250256307861b010a4d242118c78810b0f6c6ef82270b4e1a740e3403d85b23ff2006c00d02fa486c01e939b029a129c298855f0ac63ff4a338f492496021432b81c4810b195c1f8861f086e38540cd8d20801b129c32b84e728ce02c490d853109ce519c01e86570bca12a4252817d24ca3ff4042861b271a4e6c25384fb000e00340db825312f200ec11481c7023226b412a83590a2214bc534403d82fa053432b853124364b1c01e855d1b6e294c215403d82fa14c496384a9094a053425386572436159426a826101820eec9ce8077012a07645f3805f007a43740f180f5016100f613c805f21ee00f43f54279a89a0dcc2f0426182fa14c4252814d094e486c23582610dc2437425183a5245e007a130d2c70cae187c0e28437216e1a020bec14d094e14c490d846b0e0a3f44272855d0c0e09842528f4904f205f457a42798cae09e4184817d0e5d09e6897805901121b9460c42618a62157c7e8414d8a624a647ed814d094e09f4130414d850614c42ae829904f2129c6b3852f086e053213cc5310d1a0a0c2ae929908d6) (ReplayFast.packedGroup 6 0x5fe51b8d1282fb0d3452c410d85661b7407dc8b7060d038637380890e0a1872043c4630a1e2b92042c06501b500b609e802c80eb29cc4e2896314822aa40fa8647040d01b600e8015021a2d82025c04b036e3e5a033cf3b1cce056c640404da58e0972025d45b01b6157c2b1800700da013403a804b00520142026c129000e01b42af8563009a02140078029a3b22a3c0338028810b1da4157404d82521a942ac800700da426c2af85630c6e00bc0708087009a003c3438051078e0f3c88691d9151e4ef447c83df0112185c2ba91fd0b5202141aa906901f6305c4f08ab10de239aa042c6eb009e248a026c04d0b9e2a3a026c0070ab200bc1ac8703151e0224026406d99824c541408559259a4cfc3528129237a476426f801d1ad201b401c8085183e00ac33b8aeb0cc628bc51585211a5501d6846841d00ea4c2a0bcc0031505044608885bc8207066c08141758c8a153a021c5e9008605fc11f4043983a05e46154011808610a414d832f07ca0f9c1618010828b10042eb873082731c14333814309a213a2089ce3b02261844a388119825232e47f594848227077c71d947102524e6413d8c448223129ca67810915620d4c1aa83d68213129c0014105825a00ea07cc975130e268c0e5896a81db06fc42040d38006248a060c3930ac901e64118079063502a6371865a806700f47fe8033007e4d2435f845109520fea052c14900d902569258038812300e440b408b811601042ac8366811714d42988509091e129c24b80b10006187c55886af15060f6409b81a1133e19ac55986c313da0d1c6a2823712c5021689791d90112038a03fc07f010a314c1248c46810b09441268eb280ff3b0477a824b18cd018e79d805d9a0e066c7004057824e442c36e86c6807f159468683851cc900ce90f853101da09c200dc6391462149c5234013803600543338012805b20743a99242800700b4001803313e20d4c01f8a77147a1b84919805700c100ce00189650006022c53b807f1556021402e802d034e00cc4e382a900c5022e001807f15560174044802d0cae291401980c1150e14dca2b8fdb08d61a8c3488601025e271c7ea83c320da3e2454e407f810a00b400190dd0ca6417c3a0833b12ca271c03f8a770a6e29140608a8680ff0aa411a905f0676437428486530dbe1b54083807f150e45b40d184690f5607c482e91970b5901fe08386d520be0cec32986df21ba01fc5228391014616b40f885f6810b000c320896480bb000c4d1805d14c501fe2998a451532028c24540639186044c0fa80630f2d0176001802d00660a9c38086b700ba19fc2318461150e29dc29b8fdb12ca03cc86e812f148a08d44e38aab1fc2044c0fa86590e650176001802d00661c0401f8a77148a25940608a870a6e3f6c07990dd025e271c55591291fc100fe0168483009d00ce1a18964805b000c522803f000600cc01687d500ba29dc90d8a8700fe4b144f883470182259203fc003005a00cc3ea805d14ee486c54381370a5e24b43128965069e0a3411888810d0a0bc202ec02d000614bc366805d150e04dc1ec9243100e218c23294c280bb00b4001852f007e01fc02e89f1258a24b44b2834f0e6e17e202ec02d0d9a000c297803f006618f418b8347035a3e6402e8861125a268c7ef86371c76259467280e080ff00cc1f080030faa13f401686cd007e18f409c847108e601fc4f88f9900ba24b44d1935d1be60244008407f86a20a6a01fc00300661f5403f812f026e04d454389f109fa00fa03fc657000600b431e807f138e29dc5bd88630eae0d34083852d03523f3c30f407f805a000c32b89c7069a1b3c019863d0faa486c54381370a4e1c3442e90191eee2042031c65f0515017e351803c8067000c32b81c5005a00cc53b861f086e0f4c232852d0d9a000c7f940338006195c0e28033150e1f54298803d0d46268c89780b109f603d401687d50cae187c4338437038d00ce0168657026e149c1ea88050fba187c21b8003221e2592016c0031569003685b8cce80071c7c0528033134a000c1718119005a2a2c0068a79020e195c0e88eaf06920bbc3cc87fb222e02c2019c003014a0b8c07c871f014a195c757800306920464171802d1516003453c810704ce00cc497828d056a40c405886af00be01fc1f084fd00c604242d7813f03b901fe0e28f11011608e46084063856a0f8427e86330212084c03f83f507f20094659405f8c4a2a9c2dc83f9039215f4409859d00c500ce15a9031001a0ab49ed8aa7027e16e405486eb036619b42cf821300fe32ca016c003014a1c7c32b802d14f20e0c058402d810a1c7c052805f13e602549ed800305c64a6438f80a5010a017c4f98095055a2a9c2dc93db025e195c7578003023200cc330861f005a02c2019c033094a12a40298105005e46bc4764033a7b604bc1568eaf0692022438384bf0a12154c30f82130df62abc37280b10066199c0168a23086618dc0a2409d800e00ba04ac0030e3e029432b805f13e602147578349056a0224497828d0c7608c4557809505be02c409793e5148d025638f80a50cae017c4f980851d5e0ad425f800320d229e413381070b66291a042c4bf00061b24052871f0cae2694152830d026e02c423194ef010a025443d40858cae1c7c05280030d92017c4f989a5054a0c3409b80b10d62)) (q (ReplayFast.packedGroup 6 0x2dc4cc406f80ca27e2033c12b0d0d01361e7812b00a5011e113814c808729cc536872314f100e638480b5050a015a00ec0db0072007409281b9018640bc882825b16522c6420a802923da031c24e8c831fa20b6c331827306a61c5423c835d03b900e600e902f220a049412d84150052320c033401d803a320c014401d882a0072015cd9b1b46055c72d401d80720682000d1af077e1e3c02391af000223d46194001a16e00042ae804c8003011c8d780730a8e010c0b38e2d235e011c0b38e1300de02e40b391af02564a5c02c801d005638ac242841f029638a49ff83e908821f943f187b70e8a4b64000808d048a093470f8735044e03140d140439632010a039c047163246bc0ad804280df011c58c91af02a24c7c855406d96d22d440a78ad480c707d4493400b93ce002c4f7405793ca1c8c4f6404b952201f201fc43f087a27ea01dc041101900ce2ff8173059233fc76c82771de500a64a48019803206dc2ac855f000e00a4019803b007e014403680950452012c38e90a700c63fec037404b806600fc014855f014a025437b8057036e0144114810500e601b4376804b0ab2158c7ad8f271b623b3c09080bf023e20841248f3a812b01b401f803b0052157c00c80330ab2025436b86dd0e3a36bc1ac8f42812b2d0c88380630e3a3cea031c0f323360254031407380da00fc01d8019006600a42ac855f000e3c24039871d0dae001c5a191071df101ce003855f005200cc2ac8f091de601b40db803f007602940968105183e1bdc76886ad1be20ba44e280f30e3901b60db803f00a21bb4014855f0066029402585590ac6001c0968d3b020a307c37b82290d5a01b47848df10322066c722924b19e501b63308e151d9a3ba47918d73023a0ba40dd81f7051a073a01fc55f0032001c0148033007604b425c83cf0ac634ec01f92670ab201b49258663148101b62fe80390cc6187a01fc14713c239147268adb1cd100ee0198007025a0e7c68f84b8806715642af8007094e00fc019803a807f129c014801901a61ba425381110abe029400c85590ac6025430f86631d5e12440518739017a341a01dc55f005200640a384a70ab2158c0c986bf007202940d08493074208f43a881971ccd00a62ac855f0ac6001c0968029073e00fc68f86771046094c25c8229041601b43178268805300642af85590052012c0038563007601cc9258371261e274465f8705036e04b406780d70006305c25780510b5e041460f85d30bb61bdc946866705d6050c5cc86a707c60fc41838a050382282206bca731482298409d8da901ea041c4cf8e3b1389033e06790dd01e6013c03a40cf8e3a000c25780cf213603bc0a18b9907c5033e8428a2309f6299a039c1b70bfa137c27086a718de316c0e89085215a23f40ae403b828e06bc0279069047a0872014c4a70abe00a490d9467038a13ec0584029894e01ca00cc5590abe158c00381bf0032129c252803b007a00a46b4806d00e7000c0d7406d807e064c68a8259019d00a600381bf005222742b1855f0ab206dc00c84a7007600f403680d702b2353408287071b623c9c76782cb0266064c35f83a100e504ce001899e81af19dc0f781af1ec23c9c56d8f08805301b400c803b007a12941298007037e06dc2ac855f0ac604b49638769005235a4033406d803200ec01e84a504a606dc2ac855f0ac601b48ec8b19258e00a400a8d69014e0682036c019007600f400381bf0abe158c44e806d0cee064c0ac8d4d0446227406b8a8b0a5e263462e80ec81af149c06b406d803200ec01e84a7044605e201dc019094a094c253800704461c1c0db85590abe158c096835105761ba402c93911f220c0c182806d0076124c175867702f204ca0d7ca8309e229820bcc1790a4a187a099c677182e3abc0bc80b109e204cc7a1834f134105660db812d079e30c412982291d190066025889d000e06fc1118317036e15642af8563025a078c25c855f000e06fc025812d0ac615640db83170446227406d83512336078c12981ab043e00640ac812f215607cc0f081f9035e066c0ea41f393f2440448f863d03a614b491482291622244a0acc0d918b627e4296891e8033466c02585590abe158c98892df235e0cfc00c83a320d207cc79d8d9f02b239520f9c91b034205c46d441e3895e0f3c68f81e303df074c98884f283c707e455891011cd9077e39092a3019907766bf89970a063cec2a28f3483b732946f182771bd5073601180db06b237ec0f7933f15cd072e4978aaf13962a9c4d28c4112d1071e487896b126a46644cd41a786a6476c88280071276079c20a81c701b203b40d38dec838f001c8ed91051276079c1a981cb231220340e38fd7205e140417991950a2e02d408d8c750cc2102465541cb8b4207260d38990838f1c1c092844923b622740e390f9000e1a64817910526820074161893b0d720e2c196841510460de428380d91d420b7420741c7894e466a0dfc559005d06ce29b80f30b263f6a074c0e92415021604284a700be07fc5c38c3302f2129c0018ab101621abc23180f109ce11ec3f487ff2846187a0d6c4a9094a022438382b50af2001c963939103fe0e8447241a99bca387463f41a7933e1c8c4d241a380820a820cbc1a31986065c68741a3833e065472d41a19a5609ac0f9417f82fe38bc66c81951d45) (q (ReplayFast.packedGroup 6 0xf44558758807300b428c8a40805b009c02686a30072011c2688a410a6200b45598963216e0d3c0518a9700960d446de8d0e809b00b45598027007229044e286cf008e04bc2988a9703621aec4b14047804e00e45208531152e00b45598047023600446458cf707a210d41a889c50d9e1f7c4b1404792c6009c02386a3007229042988a97009727b488387d6808f27b40138039148214c454b89c52546258a01cc02d1566009c2358a410c9200e44e2803d1f422a5c43087dd008e13941f08a1d2232258a023c963025e009c01c803d152e00b455989c50d9e29040d886ba807329040168ab312c600e44f684cd028202b201cc963004e1a8c4cf802d15660a9c01c81350d7a1b0c3aa4039804e1a8c4cf8a4112c6028c2358a970072139409781b108fd00e638286070c1e0f842298081086a348a018c039101900b602389ed00622714013802d18fa2a5a023c0270a6e258c01889c506920d4c40785ee80634fec013402d915600f2013c96300622acc3258a730a5a1b341a7870d10c23f7c01681f1004e271402389ed258a24ac1188edf050d011e4b18031156629cc29686cd10a200b2018c02700622712016c027138a00b4559803186aa036a016ca730a5a29cc36689630062267c719919313da217c82e8027138a4dc45588351060200b453940318062258c3258a730d9a009c4e29391232627b44308f9920a624ac9ae810d15422ac41928a408063009c4e28aa90dce00c415980fa8063009c4e28aa90dce00c44f6896314e61b34719899e8063258c53986cd2326217c82e8027138a0d4415d937106162ac4016c101008d009e53982e300622acc0138a970a2a00b41a9905f00e900b601689ec80932a0c0d784c2808f1224530403b84462aca018ca73148229842308649171500b64e28a73026a258c11a8edf0afd009e5208a73138a009c541853321ba01d2013c52b01b60f641a98963005a27b2012c027004a34240c38f2c804f3a24667819f1d1d00960c59322801f01040328027101a00ec0078089000e2f1c021804b06a21e2436e8835056601240238031049e0094026842d179a140c4cb80fc809b0acc6ae80731b8d012e032800f0086009c01d8c43178e0d64406804b018e2d0a025c7070449009e013800f0096129c01d806500930d641338789021a01cc6ae40278076003c0038351113a0ad45e38c430d1a009c6308049000e012c01d8bc7001e0ad4013889d094e019406092c7081a1502025c03b001e001c02580d31c760acc5e38c4309724b1c042404b8076003c44e8bc7188606b425c40439c7622741ac403b801e019401d8043101a02d4781804d1c75010e14b829500a201947578003007627141a889ed046a003c71d80f10f12011c559935d15621b0c14b82950676001c144812b00ce01340588053094a29cc29685f91eea217c0f887ed281e24dc54e84e7187d00ee007806505c60d6444e92c727b5005e5e48a668017015c005400f802e00ec00791f30086005c00180410076003c826800700de0d440258ee51945012e0208017000601bc1a889c50076010c007904d000e154c0458731106e012c4cf82c714e5012e025899e80df010400b803b0086003c8268003000e441c0a38cef0e2e20dc02581328087010400b803b001e413400180071f36049c94c92af25560d442529107197e06940299355133201f44cf403b80ca00ea007c01700863e6c00180070082117469f8ab101961bc40938c3d04560f3c0074043a25e001c22e8401235e098a00bc0070086023404a801703520efc8d785531865005e04a808d0106010c00b8065000e3e6c3c791af0f1e34fc2008d2f008e154c03780b7041902560468043002e019400381c9012a3e6c3c78d3f235e34bc023806f95f601bc0bd82cb1a9102560468043000e06a406291af014e388c22e408d8106010c00b8065000e413404680b919de14ec26891f3012902e604192aa811b020c02192ab209a001c677855323e612c425780530245020e021801700ca001c041808d209a47cc677810f094e02560e48589009502367ec81a88107001c7cd84930106129c20084991085020e2498f9b0db6010c00b8065000e41340a4929906a2042c17b8cbf2152051c0d2854d0106129c0e487310e2e141c4cc807d234e089c0f4407d95f6295c0b0860a80e710e4831406f99c205ec71a404b95f609b41ee82cb1bba0604670404380e646bc025825f00de0d4414b8295002e01940038051016a072421d910b225e010c57d82c702c634b2039c04b00de08ec1a88297052a005c032800708760144885807d03920ddc602807280fb08ec29d83770e2d01be00b806500de00da039cca305920762037c4b70097318c037801700ca0c5c1a88073009602344e2899f12c62984541864b00f902360378351051202344b5890f126a08c408b8980811b0194037835100e6005c18b804b06760a24046833712250236046892112ae08c408b8a30811b18f42938fa110c23f7c03e891d129e45ec514407d8a4e3e8442f82a50d9e1bf435b846322762d242538b8b14e210e4537404b8dfa072401c90790d9e0a9403e8a9712b6295453d91930d6e118c42f913b1692012a03ec72310da298410a8a8280e7005c880806f0e46005c5e3835100ca001c6f6803d01fe0454206904d26861c5c65181d90592) (ReplayFast.packedGroup 6 0x740a4800115ba18345a2800f01421c1438180ad021241a48d7806c81431c146b4850517b500060008ae1029202840bf80a52216129c01e8d69000602e2052c001067a2b840528351001502860a4855d00020cf457080a50142002a052c1270112030405283a08143000419e800f15c20524050835122160cb408480f2814b0bf436340018e862c6400040a18d2a0aec1d0408d8a06265c052404f809e008a022c08d008a329c0c48dcc80d703346fa406580620194284809c80cb011c08992c504460194030802f00d646bc00180bb212e028466d8e811cee09dc6a340a183621fc2032c0a10446044c11d85530116046400180650196150426d836701be4e6c08384128233088c2068086801b00340b2816b07b90036611800c8227000c09140eb92b6028c51a40cd8c4e0662061c2b311721e22060c08904ca0e82057c00b01860104032902f220a033406080af05ae0b6c0f286a1026e03ac037809281834cfc06040f986b2144413a8c5e8183010476180c0819b010409481192682184406040c382261e22050c02f0061006e00d894b00160d4c00d80c3001e020408f8031005e3bec78a8d091b3e44146a3821b01421bb414887850f3e0c5476381e7004e4c4c8ed40c381864924297852d0a4e251401e89428187253429585190a4a254c4ae803d12b1006e0058353001e020400d80c30062291c29580a30a32149467c8c91019a09cc05f8216819b033407a8993007a262a066ca4d007a2952061c00b06a6003c04088c11a12425c05188531305006e0058353001e020406180310036230484b88531301006e28d852d0a4e033400d80f5192206540cd8d49089234da00dc52d01f2006c01e8a2481f3146c52a40cd92f625f401e897e818714bc0518d088103002c018802f035627e400b80191bd9005e48d8017006f24d419b8908802f146c0518d0119320b240ab86bb0d9e25aa005c037006203dc06d811f0016492c057806101023334599801711fa0d541ae80a30a32340464c82c901f1005e0408b33023e3334018800b015e018401b924b01ee146c1ae80a31a02326416480168103047c00580af0fe200c408f800b015e01840d580810e42358406180cd0a365162040c0810051005e08f80db001602bc4c88eab06aa25ac49a897525462602005c03101b6047c01b8029067606ac0a3812f0006007c08b800b082a054c00b411f803200c202ec1e100ba047c0cd8c12823f32440b78be8818725a45238a9b186a27ca046c0450316067c64e4037806e00c2041c0cf010500de01b801d8032007201bc55900c202bc003803701b6030c38187111062047c0468e510cc23142046c007019246bc561808c823f40bc07740c381b600dc05783590016045c36e8135168220c46a480f5002d02c66fb8e4b031a33e204ac00700524c5424c80c3011b39f43308f5c806f318c01b8031011a025403080af815e008c049409580ca01040da807d0ab6154c04580b10c1e01bc7fd80db023e4c6c271835920c61a9c6bd408d806200dc0208c6306ba05240da80b101b62ccc8ca80a302861c14923813d011a1a4c353869b08d6418c3568307012a0d620a1c23d028614946624149803a00c201bc0370061021e29e808b0a8100de00c8087006e3f6c01440878032333411e814309da00dc06d8355166605241998235130e021c4b5414992ea2a3c28085e313b504f609e85b48287263419989e2827b137c2018ec88277195c0d34027839a009a01bc657006d002e32b800a8083010401340a98152009a08cc119004d044e089802680f301e401341379c7e009a099d1d3004d01c60388026806b00d4013412d8442009a091c22f004d04862b98026815f02bc01340238046009a08fc18f004d04760c9802680b7016c013411ba882009a06ec0dd004d02ae0558026822f195c0e441158ba2009a088c8a7004d04362778026821712ec01341078896009a082d471004d040e68a802682031fcc01340398072009a07fc761004d03f632b8cf481f70ac401340f39046009a077c6570a2d035e732802681a70fec01340cf9a1a009a065c869004d031e32b9472818b347c01340c1a72e009a05fc39f004d02f65cb802681773dc401340b9a74a009a05bc8f1004d02d640a8026800b001401340b18696009a056c45f004d029e1a28026812b196c013408fa99e009a046d4cb004d0216a3a8026810749340134081a42a009a03ecfc7004d01d62ea802680e7172c013406f8ca2009a033c64f004d0196318802680af18bc01340538c5a009a028c5df004d013633b8026808f0104023404b9b7e256a024c2431419011e0018026808b067408140138e0a004a01dc69f008900e602084a08063036c016c00f06cd007e06d83530dae06cc235853721ba128c00f8726804f009c54b802d036200e401d8027005a2a5c541813700620d34023403180921c2401380308093009c54b802d15060d1c047404789d6298201cc0bb12c5009e0138047009211b4023804b156200e40168a83004e27b44558ab30d860d1c09e8963046e3514520404980962ac44cf86b1008e00b4541802711562acc5308463035e03d423d90390091012e2538026808f009c2538a41008e2acc4e2913d10ba40640168a8314c2118c0244047804e28f44914039805a2a0c2928a40805b009c0168039152e)))) (q (q (ReplayFast.packedGroup 6 0x94a008c003015d003e3a38078800f001c0088031000e40bc00b800b0112003c2e640078062007c65c800300b200c40948001000e070c04580cf01ca1502013c00301f6000200fc003003e0024000868d0052009c094800728b64d040414027804e0242014c00300b2046c04340278002000c616806d0b2d007e0138049004e00243468091002e007c00540278002000c02c8c33004b0084043401f800602ac00e401b80e20072002cd9b0056057c0b88d4a8007000c0028031011600a2002c00d000a000a006c0170061000e0068002801f1a5c94b85010e0a038a006c031001a002406d801706b204a47e487030dae17ca006c0db0062005c005800d003e010a006c00d001e001c00b91050016051c730933f0306165c2808c5918f5003e0048e5304464e1406d800f0b2e140439891af292e05dc63a400d8062003400b814700024cfc04a400d806200a400f801b0db61c14004802d004a009c06d813f001e090439891af0b1a012c00680a301d613dc5144027801602240a24025805a11ac36d84d1004a1344004802718da4d2c6778069206d0096382800900ee46bc050802519de04fc0078240805b10043c780fd004e312200fc01f009d002600480311c7604a49c88985023e32e49a0802d028e000429d803b0b8e181430b808d0a021062016c009006238ec09480e1163200b436e80c2805b047c004939100390026004800a800b0014037401d8fe200bc016801c80671c14046402f800600bc07d8041005a002c817910501b600cc388945b0252034405381011ab22bc48ac40338016000c01780fb015e44145b7933f007100be036806e805b000c0428003005a17640578104805b1fc4390802d001600040a38245066a00043518dd10a2a000c02082b3006204c49258d47025a2302016c7f10e42002c0018041056603ec16d8131035602bc07884ff28b6351c09685d901a20fdc09a833502d21ebc2a4874e804f00c4009c0130035007604f81df1a8d006e382902f002e17340058e3b0125004e111801b003a1b84a3e846b0a6e002c00984ad09460f0400f92f0802714dc37083e1044651f40058089002651ac04792c7001602244808b99253205b409c401d809e029200dc01b018e01b200dc03f00d9005e01383f9003a005c07b8000802f007400080170006036c9258009004e0fe400e801a804f007400b806501b6003c0048223004e06d4002800126fa11249259313000646f402181ed023a02042ae805c804f009c094801d237a0002013c01d0002036c0049097002e088c03285d9013e351c021805f004e007406d800f00123e3c17991e108920cdc10788c103b60ba40cd8ce8804f44149be81e6803b005c0018017003a0fe403080210059007600b801d0246018200ec0db002e0194007855b023a01340919208802f036c00780090e0e005c8ed8019003a05547218029065a1b6c8c38611047602d42a681ed005e4bdc2d294ed045a10ec8978026805f005c000401d802e000400c801701b600bc547801d004e4c5200ec0090b1e088c004801723b6430c0179195151e01cc03a805103d602ec00e80b1006e072c01980f505962e844d940379a9234dc0c68c908067071c4c0401d923627e401b80a3038e0cdc00e8063122500be0178055002e006411191870a7d00be11180190a79009e064813a802f006406d800f220a40bc01783f901ee00cc0778017070e074a00bc0db001e0c8c9258009004e00bc1fc80f70052088c3838415220a3f5c81781ab070e16c449d848f08d6005c280850a8067036c01783f90012003c11183230e0e105407b924b003614f408784d90b624cfc023402fa05e441401380db001e088c932804303ce0e1c49d4027a4ca036c0048323001e088c3838043004e3a34882938504121054019810f09a6141c0179313007a4c5200bc9f9002e37b201ec0d1021616c40e9403381da00cc0688047022e01ca019c11700b5009e0de9105205e4e141c3910501b6088c021924b0646003c0048027007a02740878415022e00cc63a403da20a2fbc34480288023154c0004009a722002400080a9001200041a882230116154c0088540801300241a8803d008a441404d405f9d562642022c009084a4e4401e806106a242dc022403d801210941a8801900790026962939106a20aec056812501ce0a144e8829324c603dc98980070132088c8b8807f001246d4488805f00c2243428d882a815b2c641a892c5013237242bd40a9850a018204cc33b01b5017e2988004808f34ec026403d808e0d92016c059010d00862ac8005803200b4253802d021200b401e805f001619c400081412436019404c846b0952129485b800509ba157405386bf01a6010406a4005805a017c005803d0ce21afc02984a509520004307802101523a340eb8585000a035a054c1fb021900b600090b7015200b402240a9a5560002052c00300d9023e351800a80df051c00040598446036c0368703028e00042a987110ab2051c02c840080db01bc036920b0d3a088c299808f036a0004337800a811f01b4299804121ba02f4054808f00de03a4062910b1e620a3c25c80ff0256157485081d90bfa4e349ff8ca1236e05d423b8a0507e64f745f9818503122f82035d10516dd0116022806a81430864005406d80de515c01184b2803b337c1668c8c8003) (ReplayFast.packedGroup 3 0x44c4001853f02420072008c001001e00348988007000600249548031233a4b7c02b801500f643e401a8011012e29641a6801b000a154c52f8d8f0026140200dc00906b10046001800f0062467402b92df00f600d4004801521f24aa4006913106b20024059400d801a002a007c0070006186430880110036003c3c7401b8022000c08240118036001c30d86110006007c0888010803f007c014c0170015007e00f8003017d007e001910501b9006e0018041003e0004030801b01e5009e003800901f1007e00f800300821844304807d0001007e00180410c221824003802702661002008c00b1e6e18440018011022a)) (q (ReplayFast.packedGroup 2 0x4602c8023005d00160088001001a000c0028553002a014c00984cf010d0016008800f001a44c4003800901b200140be8096802b001c008878f00d60032009c0030082001c3c78001001e44c40048013002a14fc01981210ae2019c8ca82b7004d005601280008027000400180130aa6040a009c001001e) (q (ReplayFast.packedGroup 1 0x1400380010aa6100400c8005801200a4001800500124f6c057400980060414002c00f001a44c4004800506b2000c0084005801e00348988003000a) (ReplayFast.packedGroup 0 0x1880170062002c0028001000602dc06d40058002051c010801c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32266 : (runProg 6 (evenMask 217) (s32266,get4 s32266 0) p32266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6071 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6095 := (m.poolC false [6, 51] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h62 h64 h78 h79 h87 h92 h94 h96 h103 h106 h108 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32266 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3735,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,(R Z5667 u106 106),Z958,Z958⟩,⟨Z1957,(R Z6738 u94 94),Z1957,Z1957⟩,⟨(R u117 Z2737 117),(R Z7253 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4234 u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1152,(R (R Z5830 u62 62) u126 126),Z1152,Z1152⟩,⟨(R Z2162 u44 44),Z6878,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 Z2922 57),Z7431,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z493,(R (R Z4729 u62 62) u126 126),Z493,Z493⟩,⟨(R Z1388 u92 92),Z6088,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z6989 u92 92),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7663,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z710 15),(R (R (R Z5371 u62 62) u103 103) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1737,(R Z6406 u92 92),Z1737,Z1737⟩,⟨Z2599,(R Z7108 u94 94),Z2599,Z2599⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z5706,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1984,Z6767,Z1984,Z1984⟩,⟨(R u53 Z2754 53),Z7295,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4364 u62 62) u126 126),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R Z1231 u87 87),(R (R Z5858 u62 62) u126 126),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2228,Z6905,Z2228,Z2228⟩,⟨(R u121 Z2941 121),Z7477,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5170 u62 62) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1473,Z6158,Z1473,Z1473⟩,⟨(R u15 Z2414 15),Z7023,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u64 Z3270 64),(R Z7715 u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u15 Z726 15),Z5414,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1805,Z6484,Z1805,Z1805⟩,⟨Z2645,(R Z7135 u94 94),Z2645,Z2645⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3833,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5748 u62 62) u103 103) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2052,Z6793,Z2052,Z2052⟩,⟨(R u53 Z2810 53),Z7334,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4556 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),Z5970,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2299,Z6926,Z2299,Z2299⟩,⟨Z2999,(R Z7522 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z645,(R (R (R Z5256 u62 62) u87 87) u126 126),Z645,Z645⟩,⟨Z1566,(R Z6256 u94 94),Z1566,Z1566⟩,⟨(R (R Z2453 u79 79) u103 103),Z7050,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3357,Z7784,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5497 u62 62) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z6557 u94 94),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2690,Z7184,Z2690,Z2690⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3884,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1115,(R (R (R Z5784 u62 62) u106 106) u126 126),Z1115,Z1115⟩,⟨(R u57 Z2086 57),(R Z6831 u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2879 64),Z7384,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4685 u62 62) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6044,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2345,(R Z6949 u94 94),Z2345,Z2345⟩,⟨(R u121 Z3037 121),(R Z7594 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z663 14),(R (R (R Z5305 u62 62) u87 87) u126 126),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z6318,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨Z2495,Z7076,Z2495,Z2495⟩,⟨Z3493,Z7849,Z3493,Z3493⟩⟩,⟨⟨Z903,Z5562,Z903,Z903⟩,⟨(R u117 Z1905 117),Z6714,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2713,(R Z7216 u92 92),Z2713,Z2713⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u87 87),(R (R Z5678 u62 62) u126 126),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1965,Z6745,Z1965,Z1965⟩,⟨(R u117 Z2741 117),Z7262,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,(R (R (R Z4246 u62 62) u87 87) u126 126),Z228,Z228⟩,⟨Z1182,Z5836,Z1182,Z1182⟩,⟨(R Z2212 u44 44),Z6886,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z2928 57),(R Z7444 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z517,(R (R (R Z5071 u62 62) u87 87) u126 126),Z517,Z517⟩,⟨(R Z1392 u92 92),Z6095,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2401,(R Z6998 u94 94),Z2401,Z2401⟩,⟨Z3211,Z7682,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z5388 u62 62) u126 126),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1761,Z6416,Z1761,Z1761⟩,⟨Z2604,Z7116,Z2604,Z2604⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3793,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R (R (R (R Z5715 u62 62) u103 103) u106 106) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1998,Z6775,Z1998,Z1998⟩,⟨(R u53 Z2760 53),Z7299,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R (R Z4508 u62 62) u126 126),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨(R u57 Z1248 57),(R (R Z5864 u62 62) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2275 108),Z6909,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2945 121),(R Z7491 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z583 68),Z5186,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1496 u94 94),Z6182,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2418,Z7032,Z2418,Z2418⟩,⟨(R u64 (R Z3289 u32 32) 64),(R Z7735 u94 94),(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5443 u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1816 u103 103),(R (R Z6496 u92 92) u94 94),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2662,Z7155,Z2662,Z2662⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3840,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1087,(R Z5757 u106 106),Z1087,Z1087⟩,⟨Z2070,Z6800,Z2070,Z2070⟩,⟨(R u53 Z2820 53),Z7341,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4596,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1300,Z5984,Z1300,Z1300⟩,⟨Z2320,Z6933,Z2320,Z2320⟩,⟨(R u57 Z3003 57),(R Z7529 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z5264 u87 87) u103 103),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u15 Z1570 15),Z6277,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u64 Z2468 64),(R Z7058 u94 94),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3425,Z7800,Z3425,Z3425⟩⟩,⟨⟨Z864,Z5507,Z864,Z864⟩,⟨(R u68 Z1860 68),Z6592,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2696,(R Z7191 u92 92),Z2696,Z2696⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3888,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1124 u94 94),Z5792,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2095 57),(R Z6840 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2898,Z7393,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z427 65),Z4690,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,Z6054,Z1349,Z1349⟩,⟨Z2349,(R Z6961 u94 94),Z2349,Z2349⟩,⟨(R u121 Z3041 121),Z7619,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u14 Z667 14),(R (R (R Z5312 u62 62) u87 87) u126 126),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u1 Z1663 1),Z6340,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7082,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3503⟩,⟨⟨Z913,(R (R Z5575 u62 62) u126 126),Z913,Z913⟩,⟨Z1924,(R Z6721 u94 94),Z1924,Z1924⟩,⟨Z2717,Z7225,Z2717,Z2717⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),Z5694,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1970,Z6752,Z1970,Z1970⟩,⟨(R u117 Z2745 117),Z7275,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z264,(R (R Z4306 u62 62) u126 126),Z264,Z264⟩,⟨(R Z1207 u32 32),(R (R Z5841 u62 62) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u108 Z2217 108),(R Z6891 u94 94),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u121 Z2932 121),(R Z7451 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z541 u79 79),Z5087,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1418,Z6118,Z1418,Z1418⟩,⟨Z2406,Z7006,Z2406,Z2406⟩,⟨Z3256,(R (R Z7691 u92 92) u94 94),Z3256,Z3256⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z5401 u62 62) u126 126),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1765,Z6440,Z1765,Z1765⟩,⟨Z2610,(R Z7124 u92 92),Z2610,Z2610⟩,Z3569⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3803,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z5730 u62 62) u103 103) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2003,(R Z6782 u92 92),Z2003,Z2003⟩,⟨(R u117 Z2783 117),Z7304,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4528 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1254 57),(R (R Z5869 u62 62) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2287 108),Z6914,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u57 Z2950 57),(R Z7502 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 (R u14 Z600 14) 15),(R Z5193 u87 87),(R u15 (R u14 Z600 14) 15),(R u15 (R u14 Z600 14) 15)⟩,⟨Z1505,Z6218,Z1505,Z1505⟩,⟨Z2428,Z7039,Z2428,Z2428⟩,⟨Z3333,(R Z7744 u94 94),Z3333,Z3333⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5466 u106 106),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u4 Z1825 4),(R Z6537 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2667,Z7167,Z2667,Z2667⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3861,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1093,(R Z5768 u106 106),Z1093,Z1093⟩,⟨Z2076,(R Z6819 u94 94),Z2076,Z2076⟩,⟨(R u117 Z2834 117),(R Z7356 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4620,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1311,Z6006,Z1311,Z1311⟩,⟨Z2325,Z6937,Z2325,Z2325⟩,⟨(R u57 Z3013 57),Z7574,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z655 14),(R (R (R Z5283 u62 62) u87 87) u126 126),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u96 Z1580 96),Z6284,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2476 u44 44),Z7065,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3462,Z7813,Z3462,Z3462⟩⟩,⟨⟨Z887,Z5531,Z887,Z887⟩,⟨Z1871,Z6638,Z1871,Z1871⟩,⟨Z2700,Z7195,Z2700,Z2700⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z3967 u62 62) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1128 u94 94),(R (R Z5809 u62 62) u126 126),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),(R Z6845 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2907 u128 128),(R Z7401 u94 94),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z440,(R (R Z4713 u62 62) u126 126),Z440,Z440⟩,⟨Z1366,Z6070,Z1366,Z1366⟩,⟨(R u14 Z2355 14),Z6976,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u64 Z3070 64),(R (R Z7633 u92 92) u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u14 Z671 14),Z5331,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u65 Z1698 65),(R Z6358 u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7088,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3530⟩,⟨⟨Z917,(R (R Z5584 u62 62) u126 126),Z917,Z917⟩,⟨Z1939,Z6727,Z1939,Z1939⟩,⟨(R u53 Z2726 53),Z7234,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3780,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z984 4),Z5699,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1974,Z6758,Z1974,Z1974⟩,⟨(R u117 Z2750 117),Z7281,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4356,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 Z1223 96),(R (R Z5850 u62 62) u126 126),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u108 Z2222 108),Z6898,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z2936 121),Z7459,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z546,(R (R Z5136 u62 62) u126 126),Z546,Z546⟩,⟨Z1469,(R Z6130 u94 94),Z1469,Z1469⟩,⟨(R u15 Z2410 15),Z7013,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R Z3260 u128 128),(R Z7699 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u15 Z722 15),Z5407,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1788,Z6464,Z1788,Z1788⟩,⟨Z2634,(R Z7129 u94 94),Z2634,Z2634⟩,Z3578⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3809,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5738 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2034,Z6787,Z2034,Z2034⟩,⟨Z2806,(R Z7322 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4546 u62 62) u103 103) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),Z5954,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R Z2292 u106 106) 108),Z6920,(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨(R u121 Z2974 121),(R (R Z7512 u92 92) u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z607 14),(R (R (R Z5220 u62 62) u87 87) u126 126),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R (R Z1522 u32 32) u62 62),Z6234,(R (R Z1522 u32 32) u62 62),(R (R Z1522 u32 32) u62 62)⟩,⟨(R (R Z2449 u79 79) u103 103),Z7044,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3341,(R Z7757 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5486 u62 62) u126 126),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1837 4),(R Z6545 u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2677,(R Z7178 u94 94),Z2677,Z2677⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3880,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1103,(R (R (R Z5777 u62 62) u106 106) u126 126),Z1103,Z1103⟩,⟨(R Z2080 u103 103),Z6825,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u64 Z2870 64),Z7364,(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4648,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6034,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2334,Z6942,Z2334,Z2334⟩,⟨(R u121 Z3027 121),(R Z7584 u92 92),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u14 Z659 14),(R Z5291 u87 87),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z6309 u94 94),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u108 Z2487 108),Z7070,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3467,Z7828,Z3467,Z3467⟩⟩,⟨⟨Z895,(R Z5547 u106 106),Z895,Z895⟩,⟨(R u53 Z1885 53),Z6690,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2705,Z7200,Z2705,Z2705⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4206 u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1137,(R (R Z5816 u62 62) u126 126),Z1137,Z1137⟩,⟨(R Z2157 u44 44),Z6860,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2911 u128 128),Z7421,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4721 u62 62) u126 126),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1381,Z6077,Z1381,Z1381⟩,⟨(R u14 Z2363 14),(R (R Z6982 u92 92) u94 94),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7648 u94 94),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5361 u62 62) u126 126),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1726,Z6386,Z1726,Z1726⟩,⟨Z2576,(R Z7097 u94 94),Z2576,Z2576⟩,Z3536⟩,⟨⟨Z941,(R Z5660 u103 103),Z941,Z941⟩,⟨Z1949,Z6733,Z1949,Z1949⟩,⟨(R u53 Z2731 53),(R Z7242 u92 92),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u87 87),(R Z5669 u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1959,Z6739,Z1959,Z1959⟩,⟨(R u117 Z2738 117),(R Z7254 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4236 u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1153,(R (R Z5833 u62 62) u126 126),Z1153,Z1153⟩,⟨Z2189,Z6879,Z2189,Z2189⟩,⟨(R u57 Z2924 57),Z7432,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4730 u62 62) u126 126),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1389 u92 92),Z6090,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z6992 u94 94),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7664,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z5372 u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1741,(R Z6409 u94 94),Z1741,Z1741⟩,⟨Z2600,Z7109,Z2600,Z2600⟩,Z3543⟩⟩,⟨⟨⟨Z35,Z3789,Z35,Z35⟩,⟨(R u68 Z1002 68),(R (R Z5707 u62 62) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1986,(R Z6768 u92 92),Z1986,Z1986⟩,⟨(R u53 Z2756 53),(R Z7296 u92 92),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4414 u62 62) u126 126),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1235,(R (R Z5860 u62 62) u126 126),Z1235,Z1235⟩,⟨Z2241,(R Z6906 u92 92),Z2241,Z2241⟩,⟨(R u121 Z2942 121),Z7483,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5176 u62 62) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1485,Z6162,Z1485,Z1485⟩,⟨Z2415,Z7024,Z2415,Z2415⟩,⟨(R u64 Z3272 64),(R Z7719 u92 92),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5415 u62 62) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1813 u103 103),Z6486,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2646,Z7141,Z2646,Z2646⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3835,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1070 u87 87),(R Z5749 u103 103),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2055,Z6794,Z2055,Z2055⟩,⟨(R u53 Z2817 53),Z7337,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4582 u62 62) u106 106) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),Z5978,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2316,Z6928,Z2316,Z2316⟩,⟨(R u57 Z3000 57),(R Z7525 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5259 u87 87) u103 103),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u15 Z1567 15),Z6257,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2454,Z7053,Z2454,Z2454⟩,⟨Z3359,Z7791,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5501 u62 62) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),(R Z6561 u94 94),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2691,Z7185,Z2691,Z2691⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3885,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1118,(R (R (R Z5786 u62 62) u106 106) u126 126),Z1118,Z1118⟩,⟨(R u57 Z2089 57),(R Z6836 u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2882,Z7385,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4686 u62 62) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z6046,Z1341,Z1341⟩,⟨Z2346,Z6953,Z2346,Z2346⟩,⟨(R u121 Z3038 121),(R Z7595 u94 94),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u14 Z664 14),(R (R (R Z5308 u62 62) u87 87) u126 126),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6334,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u108 Z2498 108),Z7078,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3495⟩,⟨⟨Z905,(R (R Z5564 u62 62) u126 126),Z905,Z905⟩,⟨(R u117 Z1907 117),Z6716,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2714,(R Z7217 u94 94),Z2714,Z2714⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u87 87),(R (R Z5685 u62 62) u126 126),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1966,Z6746,Z1966,Z1966⟩,⟨(R u117 Z2742 117),Z7265,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u14 Z248 14),(R (R (R Z4247 u62 62) u87 87) u126 126),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1185,(R (R Z5837 u62 62) u126 126),Z1185,Z1185⟩,⟨(R Z2214 u44 44),Z6887,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u57 Z2929 57),(R Z7447 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z529,Z5074,Z529,Z529⟩,⟨Z1393,Z6106,Z1393,Z1393⟩,⟨Z2403,(R Z6999 u94 94),Z2403,Z2403⟩,⟨(R u64 Z3221 64),Z7683,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u15 Z715 15),Z5389,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1762 u106 106),Z6426,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2607,(R (R Z7118 u92 92) u94 94),Z2607,Z2607⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3797,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5721 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2000,Z6776,Z2000,Z2000⟩,⟨(R u53 Z2763 53),Z7300,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4510,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u57 Z1250 57),(R (R Z5866 u62 62) u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2276 108),Z6910,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2946,Z7493,Z2946,Z2946⟩⟩,⟨⟨(R u108 (R u68 Z587 68) 108),(R (R Z5188 u62 62) u126 126),(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨(R Z1497 u94 94),(R Z6193 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u15 Z2419 15),Z7034,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3317,(R Z7737 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z758,(R (R Z5452 u62 62) u126 126),Z758,Z758⟩,⟨(R Z1817 u103 103),(R Z6518 u92 92),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2663,Z7159,Z2663,Z2663⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3841,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1088,(R (R (R Z5759 u62 62) u106 106) u126 126),Z1088,Z1088⟩,⟨Z2071,Z6803,Z2071,Z2071⟩,⟨(R u53 Z2821 53),(R (R Z7343 u92 92) u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4608,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1302,(R Z5989 u94 94),Z1302,Z1302⟩,⟨Z2321,Z6934,Z2321,Z2321⟩,⟨(R u57 Z3010 57),Z7535,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R (R Z5266 u62 62) u87 87) u103 103) u126 126),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1571,Z6278,Z1571,Z1571⟩,⟨Z2469,Z7059,Z2469,Z2469⟩,⟨Z3428,Z7805,Z3428,Z3428⟩⟩,⟨⟨Z871,(R (R Z5508 u62 62) u126 126),Z871,Z871⟩,⟨(R u108 (R u68 Z1862 68) 108),Z6602,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨Z2697,(R Z7192 u94 94),Z2697,Z2697⟩,Z3652⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3890,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,(R (R Z5794 u62 62) u126 126),Z1125,Z1125⟩,⟨(R u121 Z2121 121),(R Z6841 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2901,Z7395,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z428 65),Z4696,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z6058 u92 92),Z1358,Z1358⟩,⟨Z2350,Z6965,Z2350,Z2350⟩,⟨Z3050,Z7620,Z3050,Z3050⟩⟩,⟨⟨(R u14 Z668 14),(R (R Z5325 u62 62) u126 126),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u65 Z1689 65),Z6342,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7083,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3505⟩,⟨⟨Z914,(R (R Z5579 u62 62) u126 126),Z914,Z914⟩,⟨Z1925,Z6722,Z1925,Z1925⟩,⟨Z2718,(R Z7228 u94 94),Z2718,Z2718⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3775,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z978 4),Z5695,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1971,(R Z6754 u94 94),Z1971,Z1971⟩,⟨(R u117 Z2747 117),Z7276,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4308 u62 62) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1208 u32 32),Z5843,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u108 Z2219 108),Z6892,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u121 Z2933 121),Z7455,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z543,(R (R Z5100 u62 62) u126 126),Z543,Z543⟩,⟨(R Z1419 u32 32),Z6121,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2407,Z7007,Z2407,Z2407⟩,⟨Z3257,(R (R Z7693 u92 92) u94 94),Z3257,Z3257⟩⟩,⟨⟨(R u15 Z719 15),Z5402,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1771,Z6442,Z1771,Z1771⟩,⟨Z2611,(R Z7125 u92 92),Z2611,Z2611⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3805,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5731 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2030,(R Z6783 u94 94),Z2030,Z2030⟩,⟨(R u117 Z2785 117),Z7305,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4536 u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1265 121),(R (R Z5871 u62 62) u126 126),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R Z2289 u106 106) 108),Z6915,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨(R u57 Z2954 57),Z7503,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 (R u14 Z601 14) 15),(R Z5194 u87 87),(R u15 (R u14 Z601 14) 15),(R u15 (R u14 Z601 14) 15)⟩,⟨(R u14 Z1506 14),Z6221,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2430,Z7041,Z2430,Z2430⟩,⟨Z3335,(R Z7750 u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5471 u62 62) u106 106) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1828 4),(R Z6538 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2668,Z7168,Z2668,Z2668⟩,Z3601⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3866,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1098,(R Z5769 u106 106),Z1098,Z1098⟩,⟨(R Z2077 u103 103),Z6820,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 Z2843 117),(R Z7358 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4632,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1313,Z6014,Z1313,Z1313⟩,⟨Z2328,Z6938,Z2328,Z2328⟩,⟨(R u57 Z3014 57),Z7576,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z656 14),(R Z5284 u87 87),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u96 Z1583 96),Z6298,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u108 Z2481 108),Z7066,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3463,Z7815,Z3463,Z3463⟩⟩,⟨⟨Z888,(R Z5538 u103 103),Z888,Z888⟩,⟨(R u53 Z1874 53),Z6658,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2701,Z7196,Z2701,Z2701⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4182 u62 62) u126 126),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1131,(R (R Z5812 u62 62) u126 126),Z1131,Z1131⟩,⟨(R u121 Z2128 121),(R Z6846 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2908,(R Z7412 u92 92),Z2908,Z2908⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4714 u62 62) u126 126),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1367,Z6071,Z1367,Z1367⟩,⟨(R u14 Z2357 14),Z6978,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R Z3076 u44 44),(R Z7639 u92 92),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u14 Z672 14),Z5333,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1706,(R Z6361 u94 94),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7089,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3531⟩,⟨⟨Z928,(R (R Z5586 u62 62) u126 126),Z928,Z928⟩,⟨Z1942,Z6728,Z1942,Z1942⟩,⟨(R u53 Z2727 53),Z7235,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R (R Z5700 u62 62) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1975,Z6760,Z1975,Z1975⟩,⟨(R u117 Z2751 117),Z7287,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4361 u62 62) u126 126),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1224,(R (R Z5852 u62 62) u126 126),Z1224,Z1224⟩,⟨(R u108 Z2223 108),Z6901,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u121 Z2937 121),Z7465,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5146 u62 62) u103 103) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1470,(R Z6132 u94 94),Z1470,Z1470⟩,⟨(R u15 Z2411 15),Z7014,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3261 u128 128),(R Z7701 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z5410 u62 62) u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1789,Z6470,Z1789,Z1789⟩,⟨Z2635,(R Z7131 u94 94),Z2635,Z2635⟩,Z3579⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3823,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5739 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2035,Z6789,Z2035,Z2035⟩,⟨(R u53 Z2807 53),Z7323,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4547 u62 62) u103 103) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1274 121),Z5956,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2293 108),(R Z6922 u94 94),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u121 Z2976 121),(R Z7513 u92 92),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u14 Z609 14),(R Z5231 u87 87),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1553,Z6236,Z1553,Z1553⟩,⟨(R Z2450 u79 79),Z7045,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3351,(R Z7763 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),Z5487,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1839 u44 44),(R Z6553 u94 94),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2680,Z7179,Z2680,Z2680⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3881,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1105,(R Z5778 u106 106),Z1105,Z1105⟩,⟨(R Z2081 u103 103),Z6826,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2875,Z7366,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z392 1),Z4656,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6038,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2336,Z6943,Z2336,Z2336⟩,⟨(R u121 Z3028 121),(R Z7588 u94 94),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u14 Z660 14),(R (R (R Z5296 u62 62) u87 87) u126 126),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u96 Z1640 96),(R Z6310 u94 94),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2489,(R Z7071 u92 92),Z2489,Z2489⟩,⟨Z3488,Z7837,Z3488,Z3488⟩⟩,⟨⟨Z897,(R (R (R Z5549 u62 62) u106 106) u126 126),Z897,Z897⟩,⟨(R u53 Z1887 53),Z6692,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2707,Z7202,Z2707,Z2707⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4210 u87 87) u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1139,(R (R Z5821 u62 62) u126 126),Z1139,Z1139⟩,⟨(R Z2159 u44 44),Z6870,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z2918 57),(R Z7424 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4722 u62 62) u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1384,Z6078,Z1384,Z1384⟩,⟨(R u14 Z2366 14),(R Z6985 u92 92),(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3105,(R Z7649 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z707 15),(R Z5364 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1729,Z6394,Z1729,Z1729⟩,⟨Z2581,Z7098,Z2581,Z2581⟩,Z3538⟩,⟨⟨Z945,(R (R (R Z5661 u62 62) u103 103) u126 126),Z945,Z945⟩,⟨Z1950,Z6734,Z1950,Z1950⟩,⟨(R u53 Z2732 53),(R Z7245 u92 92),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u87 87),(R (R (R Z5670 u62 62) u106 106) u126 126),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1961,Z6742,Z1961,Z1961⟩,⟨(R u117 Z2739 117),Z7259,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4240 u87 87),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1154,Z5834,Z1154,Z1154⟩,⟨Z2207,Z6884,Z2207,Z2207⟩,⟨(R u57 Z2926 57),(R (R Z7434 u92 92) u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4731 u62 62) u126 126),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1390 u92 92),Z6092,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z6995 u94 94),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7674,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z712 15),(R Z5375 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1744,(R Z6410 u94 94),Z1744,Z1744⟩,⟨Z2601,Z7112,Z2601,Z2601⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3791,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5708 u103 103) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1990,(R Z6769 u94 94),Z1990,Z1990⟩,⟨(R u53 Z2757 53),(R Z7297 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4416 u62 62) u126 126),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u57 Z1239 57),Z5861,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2273 108),(R Z6907 u94 94),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2943 121),Z7484,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5181 u62 62) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1487,Z6170,Z1487,Z1487⟩,⟨(R u15 Z2416 15),Z7025,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u64 Z3281 64),(R Z7720 u92 92),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z5417 u62 62) u126 126),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1814 u103 103),(R (R Z6493 u92 92) u94 94),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2660,Z7142,Z2660,Z2660⟩,Z3587⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3837,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,(R (R (R Z5750 u62 62) u103 103) u126 126),Z1076,Z1076⟩,⟨Z2067,(R Z6796 u94 94),Z2067,Z2067⟩,⟨(R u53 Z2818 53),Z7339,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4584 u62 62) u106 106) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,Z5981,Z1288,Z1288⟩,⟨Z2318,Z6929,Z2318,Z2318⟩,⟨(R u57 Z3001 57),(R Z7527 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5260 u87 87) u103 103),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1568,Z6260,Z1568,Z1568⟩,⟨(R u64 Z2462 64),Z7056,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3373,Z7792,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5504 u62 62) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1857 68),(R Z6562 u94 94),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2693,Z7186,Z2693,Z2693⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3886,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1121,(R Z5787 u106 106),Z1121,Z1121⟩,⟨(R u57 Z2091 57),(R Z6837 u92 92),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2892,Z7386,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4687 u62 62) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1346,Z6050,Z1346,Z1346⟩,⟨Z2347,Z6959,Z2347,Z2347⟩,⟨(R u121 Z3039 121),Z7599,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z665 14),(R (R (R Z5310 u62 62) u87 87) u126 126),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z6336,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R Z2504 u128 128),Z7079,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3498⟩,⟨⟨Z908,(R (R Z5570 u62 62) u126 126),Z908,Z908⟩,⟨(R u117 Z1914 117),Z6718,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2715,Z7218,Z2715,Z2715⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R (R Z5691 u62 62) u126 126),Z970,Z970⟩,⟨Z1968,Z6748,Z1968,Z1968⟩,⟨(R u117 Z2743 117),Z7269,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z251,(R (R (R Z4248 u62 62) u87 87) u126 126),Z251,Z251⟩,⟨Z1186,Z5838,Z1186,Z1186⟩,⟨Z2215,Z6888,Z2215,Z2215⟩,⟨(R u121 Z2930 121),(R Z7449 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z535,Z5081,Z535,Z535⟩,⟨Z1398,Z6110,Z1398,Z1398⟩,⟨Z2404,Z7003,Z2404,Z2404⟩,⟨Z3237,Z7685,Z3237,Z3237⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z5395 u62 62) u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1763 u106 106),Z6434,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2608,(R Z7119 u92 92),Z2608,Z2608⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3799,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1018 u92 92),(R (R (R Z5723 u62 62) u103 103) u126 126),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2001,Z6777,Z2001,Z2001⟩,⟨(R u117 Z2780 117),Z7301,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z4520 u103 103),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u57 Z1251 57),Z5867,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2278 108),Z6911,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u57 Z2948 57),Z7494,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 (R u68 Z590 68) 108),(R (R Z5190 u62 62) u126 126),(R u108 (R u68 Z590 68) 108),(R u108 (R u68 Z590 68) 108)⟩,⟨(R Z1498 u94 94),Z6202,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u15 Z2420 15),Z7037,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3319,(R Z7738 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z5453,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1818,(R Z6526 u92 92),Z1818,Z1818⟩,⟨Z2665,Z7160,Z2665,Z2665⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3854,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1090,(R Z5760 u106 106),Z1090,Z1090⟩,⟨Z2072,(R Z6808 u94 94),Z2072,Z2072⟩,⟨(R u53 Z2822 53),(R Z7349 u92 92),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4614 u62 62) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1305,(R Z5990 u94 94),Z1305,Z1305⟩,⟨Z2322,(R Z6935 u92 92),Z2322,Z2322⟩,⟨(R u57 Z3011 57),Z7553,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z5267 u87 87) u103 103),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u15 Z1572 15),Z6280,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u64 Z2470 64),Z7062,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3455,Z7806,Z3455,Z3455⟩⟩,⟨⟨Z882,(R Z5521 u103 103),Z882,Z882⟩,⟨(R u68 Z1863 68),Z6614,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2698,Z7193,Z2698,Z2698⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3892,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1126 u94 94),(R (R Z5800 u62 62) u126 126),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),(R Z6842 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2904,Z7398,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4702 u62 62) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1363,(R Z6061 u94 94),Z1363,Z1363⟩,⟨(R u14 Z2352 14),(R Z6972 u94 94),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3052,Z7627,Z3052,Z3052⟩⟩,⟨⟨(R u14 Z669 14),Z5326,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u65 Z1692 65),Z6350,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7085 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3506⟩,⟨⟨Z915,(R (R Z5582 u62 62) u126 126),Z915,Z915⟩,⟨Z1935,Z6723,Z1935,Z1935⟩,⟨(R u53 Z2724 53),Z7229,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3776,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z980 4),(R (R Z5696 u62 62) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1972,Z6755,Z1972,Z1972⟩,⟨(R u117 Z2748 117),Z7279,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4332 u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1219 96),(R (R Z5845 u62 62) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u108 Z2220 108),Z6895,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z2934 121),Z7457,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z5104 u103 103),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1420 u32 32),(R Z6126 u92 92),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u15 Z2408 15),Z7009,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3258 u128 128),(R (R Z7694 u92 92) u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u15 Z720 15),Z5404,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1782,(R Z6453 u94 94),Z1782,Z1782⟩,⟨Z2613,(R Z7126 u92 92),Z2613,Z2613⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z3806,Z88,Z88⟩,⟨(R u53 Z1038 53),(R (R (R Z5736 u62 62) u103 103) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2032,Z6784,Z2032,Z2032⟩,⟨(R u117 Z2786 117),(R Z7310 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4540 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),(R (R Z5872 u62 62) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 (R Z2290 u106 106) 108),Z6917,(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨(R u57 Z2955 57),Z7509,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R (R (R Z5206 u62 62) u87 87) u126 126),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u14 Z1508 14),Z6222,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2433,(R Z7042 u92 92),Z2433,Z2433⟩,⟨Z3337,(R Z7755 u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u96 Z803 96),(R Z5472 u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1831 4),(R Z6539 u94 94),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2670,Z7173,Z2670,Z2670⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3868,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1100,(R (R (R Z5772 u62 62) u106 106) u126 126),Z1100,Z1100⟩,⟨(R Z2078 u103 103),Z6821,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R Z2857 u87 87) u103 103),(R Z7359 u94 94),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨Z384,(R (R Z4642 u62 62) u126 126),Z384,Z384⟩,⟨Z1322,Z6020,Z1322,Z1322⟩,⟨Z2330,Z6939,Z2330,Z2330⟩,⟨(R u57 Z3015 57),(R (R Z7578 u92 92) u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z657 14),(R Z5285 u87 87),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u96 Z1586 96),Z6300,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2484,Z7068,Z2484,Z2484⟩,⟨Z3464,Z7819,Z3464,Z3464⟩⟩,⟨⟨Z891,(R (R (R Z5540 u62 62) u103 103) u126 126),Z891,Z891⟩,⟨(R u53 Z1879 53),Z6664,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2703,Z7198,Z2703,Z2703⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4184 u62 62) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1134,Z5813,Z1134,Z1134⟩,⟨Z2145,Z6852,Z2145,Z2145⟩,⟨(R Z2909 u128 128),Z7419,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4715 u62 62) u126 126),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1378,Z6072,Z1378,Z1378⟩,⟨Z2359,Z6979,Z2359,Z2359⟩,⟨(R u108 Z3086 108),(R Z7643 u94 94),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z5338 u62 62) u126 126),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1712,(R Z6362 u94 94),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7091,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3533⟩,⟨⟨Z935,(R Z5657 u103 103),Z935,Z935⟩,⟨Z1945,Z6731,Z1945,Z1945⟩,⟨(R u53 Z2728 53),Z7236,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R (R Z5703 u62 62) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1976,Z6761,Z1976,Z1976⟩,⟨(R u117 Z2752 117),Z7290,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z281,(R (R Z4362 u62 62) u126 126),Z281,Z281⟩,⟨(R u96 Z1226 96),(R (R Z5855 u62 62) u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u108 Z2224 108),Z6902,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u121 Z2938 121),Z7475,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5155 u62 62) u106 106) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1471,Z6138,Z1471,Z1471⟩,⟨Z2412,Z7018,Z2412,Z2412⟩,⟨Z3263,(R Z7706 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R u15 Z724 15),Z5411,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1791,Z6478,Z1791,Z1791⟩,⟨Z2639,(R Z7133 u94 94),Z2639,Z2639⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3830,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z5741 u62 62) u103 103) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2038,Z6790,Z2038,Z2038⟩,⟨(R u53 Z2808 53),Z7330,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4548 u62 62) u103 103) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1276 121),Z5958,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R Z2294 u106 106) 108),Z6923,(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨(R u121 Z2981 121),(R Z7516 u92 92),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R Z5233 u62 62) u87 87) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1564,(R Z6253 u94 94),Z1564,Z1564⟩,⟨(R (R Z2451 u79 79) u103 103),Z7047,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3352,(R Z7764 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5492 u62 62) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),(R Z6554 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2681,Z7181,Z2681,Z2681⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3882,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1108,(R (R (R Z5781 u62 62) u106 106) u126 126),Z1108,Z1108⟩,⟨Z2082,Z6827,Z2082,Z2082⟩,⟨(R u64 Z2876 64),Z7367,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4666 u62 62) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1338 u92 92),Z6040,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2342,Z6944,Z2342,Z2342⟩,⟨(R u121 Z3029 121),(R Z7591 u94 94),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u14 Z661 14),(R Z5297 u87 87),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z6312 u94 94),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u108 Z2491 108),(R Z7072 u94 94),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3489,Z7838,Z3489,Z3489⟩⟩,⟨⟨Z899,Z5555,Z899,Z899⟩,⟨(R u53 Z1891 53),Z6694,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2709,(R Z7204 u92 92),Z2709,Z2709⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4218 u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1146,Z5822,Z1146,Z1146⟩,⟨(R Z2160 u44 44),Z6871,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u57 Z2920 57),Z7428,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4723 u62 62) u126 126),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1386,Z6079,Z1386,Z1386⟩,⟨Z2376,(R Z6986 u92 92),Z2376,Z2376⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7650 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z5365 u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1735,Z6402,Z1735,Z1735⟩,⟨Z2582,Z7103,Z2582,Z2582⟩,Z3539⟩,⟨⟨Z947,(R Z5665 u106 106),Z947,Z947⟩,⟨Z1952,Z6736,Z1952,Z1952⟩,⟨(R u53 Z2735 53),(R Z7248 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,(R Z5671 u106 106),Z967,Z967⟩,⟨Z1963,Z6744,Z1963,Z1963⟩,⟨(R u117 Z2740 117),Z7261,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,(R (R (R Z4245 u62 62) u87 87) u126 126),Z225,Z225⟩,⟨Z1155,(R (R Z5835 u62 62) u126 126),Z1155,Z1155⟩,⟨(R Z2210 u44 44),Z6885,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z2927 57),(R Z7441 u92 92),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4732 u62 62) u126 126),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1391 u92 92),Z6094,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z6997 u94 94),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7675,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z713 15),(R (R (R Z5380 u62 62) u106 106) u126 126),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1760 u106 106),Z6414,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2602,Z7114,Z2602,Z2602⟩,Z3548⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3792,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5713 u103 103) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1995,Z6773,Z1995,Z1995⟩,⟨(R u53 Z2759 53),Z7298,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4506 u62 62) u126 126),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1242 57),(R (R Z5862 u62 62) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2274 108),Z6908,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2944 121),Z7486,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u108 (R u68 Z581 68) 108),(R (R Z5185 u62 62) u126 126),(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,⟨(R Z1495 u94 94),Z6174,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u15 Z2417 15),Z7031,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u64 (R (R Z3288 u32 32) u62 62) 64),(R Z7727 u92 92),(R u64 (R (R Z3288 u32 32) u62 62) 64),(R u64 (R (R Z3288 u32 32) u62 62) 64)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5429 u62 62) u126 126),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1815,(R (R Z6494 u92 92) u94 94),Z1815,Z1815⟩,⟨Z2661,Z7143,Z2661,Z2661⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3839,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1082,(R (R (R Z5752 u62 62) u103 103) u126 126),Z1082,Z1082⟩,⟨Z2068,Z6797,Z2068,Z2068⟩,⟨(R u53 Z2819 53),Z7340,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4588 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1299,Z5982,Z1299,Z1299⟩,⟨Z2319,Z6930,Z2319,Z2319⟩,⟨(R u57 Z3002 57),(R Z7528 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z5261 u87 87) u103 103),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u15 Z1569 15),Z6262,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u64 Z2464 64),(R Z7057 u92 92),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3422,Z7797,Z3422,Z3422⟩⟩,⟨⟨Z859,(R (R Z5506 u62 62) u126 126),Z859,Z859⟩,⟨(R u108 (R u68 Z1859 68) 108),Z6585,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2694,Z7190,Z2694,Z2694⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3887,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1123 u94 94),(R (R (R Z5788 u62 62) u106 106) u126 126),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2093 57),(R Z6839 u94 94),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2895,Z7392,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4688 u62 62) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,Z6052,Z1347,Z1347⟩,⟨Z2348,(R Z6960 u92 92),Z2348,Z2348⟩,⟨(R u121 Z3040 121),Z7603,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u14 Z666 14),(R Z5311 u87 87),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z6338,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7080,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3500⟩,⟨⟨Z911,Z5571,Z911,Z911⟩,⟨(R u117 Z1917 117),Z6719,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2716,Z7221,Z2716,Z2716⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),Z5693,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1969,Z6749,Z1969,Z1969⟩,⟨(R u117 Z2744 117),Z7270,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z258,Z4300,Z258,Z258⟩,⟨Z1189,Z5839,Z1189,Z1189⟩,⟨(R u108 Z2216 108),Z6889,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z2931 121),(R Z7450 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z5086 u62 62) u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1415 u32 32),Z6114,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u15 Z2405 15),Z7005,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3255,(R (R Z7688 u92 92) u94 94),Z3255,Z3255⟩⟩,⟨⟨(R u15 Z717 15),Z5396,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1764 u106 106),Z6436,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2609,(R Z7122 u92 92),Z2609,Z2609⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3801,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R Z5728 u103 103),Z1023,Z1023⟩,⟨Z2002,Z6781,Z2002,Z2002⟩,⟨(R u117 Z2782 117),Z7303,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z334,(R Z4524 u103 103),Z334,Z334⟩,⟨(R u57 Z1253 57),(R (R Z5868 u62 62) u126 126),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2285 108),Z6913,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u57 Z2949 57),(R Z7501 u92 92),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z599,(R (R Z5192 u62 62) u126 126),Z599,Z599⟩,⟨Z1499,Z6217,Z1499,Z1499⟩,⟨(R u15 Z2421 15),Z7038,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3331,(R Z7739 u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R (R (R Z5462 u62 62) u103 103) u126 126),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u4 Z1822 4),(R Z6533 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,Z7161,Z2666,Z2666⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3859,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1091,(R (R (R Z5766 u62 62) u106 106) u126 126),Z1091,Z1091⟩,⟨Z2073,Z6809,Z2073,Z2073⟩,⟨(R u117 Z2833 117),(R Z7353 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4616 u62 62) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1310,Z5998,Z1310,Z1310⟩,⟨Z2323,(R Z6936 u94 94),Z2323,Z2323⟩,⟨(R u57 Z3012 57),Z7561,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z654 14),(R (R (R (R Z5275 u62 62) u87 87) u106 106) u126 126),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u15 Z1573 15),Z6282,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u64 Z2474 64),Z7064,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3456,Z7812,Z3456,Z3456⟩⟩,⟨⟨Z885,(R (R Z5530 u62 62) u126 126),Z885,Z885⟩,⟨(R u108 (R u68 Z1864 68) 108),Z6618,(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨Z2699,Z7194,Z2699,Z2699⟩,Z3672⟩⟩,⟨⟨⟨Z175,(R (R Z3966 u62 62) u126 126),Z175,Z175⟩,⟨(R Z1127 u94 94),(R (R Z5805 u62 62) u126 126),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),(R Z6844 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2906 u128 128),(R Z7400 u92 92),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4704 u62 62) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1364,Z6068,Z1364,Z1364⟩,⟨Z2353,Z6973,Z2353,Z2353⟩,⟨(R u64 Z3059 64),Z7628,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u14 Z670 14),(R Z5330 u106 106),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u65 Z1694 65),Z6351,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7086,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3527⟩,⟨⟨Z916,Z5583,Z916,Z916⟩,⟨Z1937,Z6725,Z1937,Z1937⟩,⟨(R u53 Z2725 53),Z7232,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3778,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),Z5698,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1973,Z6756,Z1973,Z1973⟩,⟨(R u117 Z2749 117),Z7280,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z277,Z4344,Z277,Z277⟩,⟨(R u96 Z1222 96),(R (R Z5848 u62 62) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u108 Z2221 108),Z6897,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u121 Z2935 121),Z7458,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z5113 u62 62) u126 126),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1447,(R Z6129 u94 94),Z1447,Z1447⟩,⟨Z2409,Z7010,Z2409,Z2409⟩,⟨(R Z3259 u128 128),(R (R Z7695 u92 92) u94 94),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z5406 u62 62) u126 126),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1787,Z6460,Z1787,Z1787⟩,⟨Z2623,(R Z7128 u94 94),Z2623,Z2623⟩,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3808,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5737 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2033,Z6785,Z2033,Z2033⟩,⟨(R u117 Z2789 117),(R Z7321 u92 92),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4545 u62 62) u103 103) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),(R Z5914 u94 94),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6919,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u57 Z2956 57),Z7510,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z5215 u87 87),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u14 Z1517 14),Z6224,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2439,(R Z7043 u94 94),Z2439,Z2439⟩,⟨Z3339,(R Z7756 u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z5479 u62 62) u126 126),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1834 4),(R Z6541 u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2671,Z7176,Z2671,Z2671⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3875,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1101,(R Z5773 u106 106),Z1101,Z1101⟩,⟨(R Z2079 u103 103),Z6823,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2859,(R Z7360 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z387,(R (R Z4644 u62 62) u126 126),Z387,Z387⟩,⟨(R (R Z1335 u92 92) u94 94),Z6022,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2332,Z6940,Z2332,Z2332⟩,⟨(R u121 Z3026 121),(R Z7582 u92 92),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u14 Z658 14),(R (R (R Z5290 u62 62) u87 87) u126 126),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1592,Z6304,Z1592,Z1592⟩,⟨(R u108 Z2485 108),Z7069,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3465,Z7827,Z3465,Z3465⟩⟩,⟨⟨Z894,(R Z5544 u106 106),Z894,Z894⟩,⟨(R u53 Z1883 53),Z6666,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2704,Z7199,Z2704,Z2704⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4186,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1135,(R (R Z5814 u62 62) u126 126),Z1135,Z1135⟩,⟨Z2154,Z6853,Z2154,Z2154⟩,⟨(R Z2910 u128 128),Z7420,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4716 u62 62) u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1379,Z6074,Z1379,Z1379⟩,⟨(R u14 Z2361 14),Z6980,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u108 Z3092 108),(R Z7646 u94 94),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u14 Z676 14),Z5359,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1720,(R Z6364 u94 94),Z1720,Z1720⟩,⟨Z2560,Z7093,Z2560,Z2560⟩,Z3534⟩,⟨⟨Z938,(R Z5659 u103 103),Z938,Z938⟩,⟨Z1948,Z6732,Z1948,Z1948⟩,⟨(R u53 Z2729 53),(R (R Z7238 u92 92) u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R (R Z5705 u62 62) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1982,Z6764,Z1982,Z1982⟩,⟨Z2753,Z7293,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4363 u62 62) u126 126),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1228 96),Z5856,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u108 Z2225 108),Z6904,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u121 Z2940 121),Z7476,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5163 u62 62) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1472,Z6154,Z1472,Z1472⟩,⟨Z2413,Z7019,Z2413,Z2413⟩,⟨(R u64 Z3269 64),(R Z7712 u92 92),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z5413 u62 62) u126 126),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1799,Z6480,Z1799,Z1799⟩,⟨Z2644,(R Z7134 u94 94),Z2644,Z2644⟩,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3832,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5745 u62 62) u103 103) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2044,Z6791,Z2044,Z2044⟩,⟨(R u53 Z2809 53),(R Z7333 u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4552 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1277 121),Z5966,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z6925,Z2295,Z2295⟩,⟨(R (R Z2998 u106 106) u126 126),(R Z7518 u92 92),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨Z644,(R Z5234 u87 87),Z644,Z644⟩,⟨(R u15 Z1565 15),(R Z6254 u94 94),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R (R Z2452 u79 79) u103 103),Z7049,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3355,(R Z7766 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z843 65),Z5494,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),(R Z6556 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2689,Z7182,Z2689,Z2689⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3883,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,(R Z5782 u106 106),Z1114,Z1114⟩,⟨Z2083,(R (R Z6829 u92 92) u94 94),Z2083,Z2083⟩,⟨(R u64 Z2877 64),Z7380,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4668 u62 62) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1339 u94 94),Z6042,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2344,Z6946,Z2344,Z2344⟩,⟨(R u121 Z3036 121),(R Z7593 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z662 14),(R (R (R Z5301 u62 62) u87 87) u126 126),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z6316,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨(R u108 Z2493 108),Z7073,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3491,Z7840,Z3491,Z3491⟩⟩,⟨⟨Z901,(R (R Z5557 u62 62) u126 126),Z901,Z901⟩,⟨(R u117 Z1903 117),Z6713,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2710,(R Z7205 u94 94),Z2710,Z2710⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4230 u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1151,(R (R Z5826 u62 62) u126 126),Z1151,Z1151⟩,⟨Z2161,Z6872,Z2161,Z2161⟩,⟨(R u57 Z2921 57),Z7430,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4724 u62 62) u126 126),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1387,Z6086,Z1387,Z1387⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6988 u92 92),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7661,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z5366 u103 103),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1736,Z6404,Z1736,Z1736⟩,⟨Z2585,(R Z7107 u92 92),Z2585,Z2585⟩,Z3540⟩,⟨⟨Z952,(R Z5666 u106 106),Z952,Z952⟩,⟨Z1954,(R Z6737 u92 92),Z1954,Z1954⟩,⟨(R u53 Z2736 53),(R Z7251 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32266 ok32266)
