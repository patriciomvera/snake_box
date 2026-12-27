import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s33041 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 33538393350181) (lf 1135019264605519916) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858316945) (lf 1022399588180606988) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175177957) (lf 114359142055956) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476787339) (lf 126450682658821) (lf 11476787339) (lf 11476787339)) (node (lf 16510337190) (lf 1135002771931168814) (lf 16510337190) (lf 16510337190)) (node (lf 1777753) (lf 15235022880) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 999913476820959258) (lf 2056419) (lf 2056419))) (node (node (lf 10268876947) (lf 1035953267547095140) (lf 10268876947) (lf 10268876947)) (node (lf 97926090784102505085681668) (lf 9298167921729048674362) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332287299617) (lf 5903624713299868942348) (lf 53332287299617) (lf 53332287299617)) (node (lf 210014640652350) (lf 127555160834096) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1288063580436119566) (lf 963883575726948380) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 44535388921869) (lf 1117012562409111636) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500738633) (lf 999883789201260558) (lf 66527500738633) (lf 66527500738633)) (lf 3350935))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 97318524510351) (lf 1135024762163740716) (lf 97318524510351) (lf 97318524510351)) (node (lf 8855446076609906933904) (lf 1022405085873045518) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7449731119) (lf 7305631311597431685142) (lf 7449731119) (lf 7449731119))) (node (node (lf 112159850864772) (lf 918836583665713157) (lf 112159850864772) (lf 112159850864772)) (node (lf 11584834533905444192282) (lf 9150611976940543574062) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136903762043081) (lf 16845766704) (lf 136903762043081) (lf 136903762043081)) (node (lf 2007269) (lf 122056528560160) (lf 2007269) (lf 2007269))) (node (node (lf 3825475609) (lf 1135043453861691399) (lf 3825475609) (lf 3825475609)) (node (lf 127008023060679) (lf 981896874993287244) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013431976714764496) (lf 84671790792716) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326221) (lf 999906882167013438) (lf 3326221) (lf 3326221))) (node (node (lf 1351717) (lf 981902372551442460) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 1135043453861691476) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789388457) (lf 9529917454) (lf 132506789388457) (lf 132506789388457)) (lf 3359055))) (node (node (node (lf 581639) (lf 2953019397) (lf 581639) (lf 581639)) (node (lf 8781505959233624260750) (lf 1117024657037197356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308436063486623764) (lf 15234924564) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13577312604388730732592) (lf 7305793441184017317910) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214731789) (lf 927853682484691020) (lf 2214731789) (lf 2214731789)) (node (lf 16980091067) (lf 9150503897146556252218) (lf 16980091067) (lf 16980091067)) (node (lf 122610379350227) (lf 1022431477910601798) (lf 122610379350227) (lf 122610379350227)) (node (lf 13872496543863466164312) (lf 999907979665391648) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 120409073868939) (lf 927837185984806940) (lf 120409073868939) (lf 120409073868939)) (node (lf 5973352521) (lf 8855446073854818779212) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076771388835266596) (lf 999902480764993548) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490079) (lf 14765555780) (lf 3490079) (lf 3490079))) (node (node (lf 8486285992611741450374) (lf 1117015860944044060) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858300559) (lf 8855446081551400173658) (lf 114912858300559) (lf 114912858300559)) (node (lf 909387) (lf 999917874062229518) (lf 909387) (lf 909387)) (lf 3178841))) (node (node (node (lf 1384593) (lf 123154362794012) (lf 1384593) (lf 1384593)) (node (lf 16174686353) (lf 7896125293534955274286) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415303) (lf 1022431474957811738) (lf 135804250415303) (lf 135804250415303)) (node (lf 958547) (lf 7231844337501482516506) (lf 958547) (lf 958547))) (node (node (lf 7674638256168252850316) (lf 138546787287045) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 104466222547104) (lf 8265105217603160948794) (lf 104466222547104) (lf 104466222547104)) (node (lf 1135030266232520908) (lf 16846094424) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 208915598835820) (lf 11140530214) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 33537050976269) (lf 1026922976333217820) (lf 33537050976269) (lf 33537050976269)) (node (lf 6107537483) (lf 9298140911126400680014) (lf 6107537483) (lf 6107537483)) (node (lf 135805189808295) (lf 81373390077966) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522863) (lf 14765719640) (lf 3522863) (lf 3522863))) (node (node (lf 15637749925) (lf 1135002771930857516) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092016033906830) (lf 9298185957018279116896) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859755) (lf 720657307998093332) (lf 1859755) (lf 1859755)) (lf 3514795)))) (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (node (lf 59927477723149) (lf 1135020364117164076) (lf 59927477723149) (lf 59927477723149)) (node (lf 123709085573265) (lf 1022408384273760268) (lf 123709085573265) (lf 123709085573265)) (node (lf 15906676941) (lf 14899380244) (lf 15906676941) (lf 15906676941))) (node (node (lf 7453250302387237781643) (lf 837765192095219717) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 171527639466008) (lf 9150548926545760272430) (lf 171527639466008) (lf 171527639466008)) (node (lf 66526963769429) (lf 15235055652) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007157) (lf 14765211674) (lf 2007157) (lf 2007157))) (node (node (lf 10256777027746147745798) (lf 1135032459483644004) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 125907840344261) (lf 9298185936127558189114) (lf 125907840344261) (lf 125907840344261)) (node (lf 193520556703776) (lf 999880490532110348) (lf 193520556703776) (lf 193520556703776)) (node (lf 3514795) (lf 1802296) (lf 3514795) (lf 3514795))) (node (node (lf 2214830105) (lf 1035941170838618140) (lf 2214830105) (lf 2214830105)) (node (lf 12249124497688531386380) (lf 1080987063388209236) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 108807751456828358694338600) (lf 7231844330904412749838) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155279) (lf 1117012562409111596) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107603027) (lf 124809334865934) (lf 6107603027) (lf 6107603027)) (node (lf 16040911055) (lf 999887088273063958) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 102263641767994) (lf 5301985295) (lf 5301985295)) (node (lf 1126004373065261226) (lf 9298194936729743179822) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1117015867454570696) (lf 15235514424) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121147479) (lf 999902482107170848) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780631) (lf 113254932512796) (lf 10805780631) (lf 10805780631)) (node (lf 8486430125394151096454) (lf 1117004865827668044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1013431976446263456) (lf 990879888347234316) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277077) (lf 990910678028714046) (lf 3277077) (lf 3277077))) (node (node (lf 1026913085091496068) (lf 1080981565829988380) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8117504253868195217548) (lf 9298140915524447191126) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803241) (lf 990896381156114446) (lf 136905372803241) (lf 136905372803241)) (lf 3490127))) (node (node (node (lf 1630343) (lf 102258473926663) (lf 1630343) (lf 1630343)) (node (lf 62125695688745) (lf 7600896323561772761134) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 1022425977131155478) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 999907978994302998) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5436088337) (lf 963883579015348302) (lf 5436088337) (lf 5436088337)) (node (lf 4228341807) (lf 8855364999165921312826) (lf 4228341807) (lf 4228341807)) (node (lf 121510733373595) (lf 1044959921408114758) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456473) (lf 999913477223612448) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 119859250946186) (lf 1008901980485435420) (lf 119859250946186) (lf 119859250946186)) (node (lf 14027399367) (lf 9150621000632472748108) (lf 14027399367) (lf 14027399367)) (node (lf 9003074085041039229124) (lf 104463000387596) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244321) (lf 114362497499206) (lf 3244321) (lf 3244321))) (node (node (lf 3825541159) (lf 1117018059967332380) (lf 3825541159) (lf 3825541159)) (node (lf 122609573945487) (lf 8855464095949909688410) (lf 122609573945487) (lf 122609573945487)) (node (lf 614443) (lf 14899331086) (lf 614443) (lf 614443)) (lf 3359067))) (node (node (node (lf 1646761) (lf 131948911755269) (lf 1646761) (lf 1646761)) (node (lf 12684927125) (lf 9150503890549486485550) (lf 12684927125) (lf 12684927125)) (node (lf 122609976631447) (lf 1044959918455324698) (lf 122609976631447) (lf 122609976631447)) (node (lf 974899) (lf 87971265249306) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 1026938371845161046) (lf 10134659219) (lf 10134659219)) (node (lf 12617908384) (lf 9150548933142830039098) (lf 12617908384) (lf 12617908384)) (node (lf 138553297944780) (lf 2056412) (lf 138553297944780) (lf 138553297944780)) (node (lf 1711436585663037500) (lf 14765309990) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10478020867438799912972) (lf 1135009369000722460) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13893214411) (lf 9150621001731984375886) (lf 13893214411) (lf 13893214411)) (node (lf 9076843046387410583718) (lf 7231799294908138962958) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178809) (lf 15571075176) (lf 3178809) (lf 3178809))) (node (node (lf 3959791659) (lf 1008908577555300396) (lf 3959791659) (lf 3959791659)) (node (lf 44535523155985) (lf 9298240000213807661152) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224444023323630321834) (lf 999887088138846228) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457381)))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1138821) (lf 1138821)) (node (lf 26941189349391) (lf 125351037141036) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085556881) (lf 1022425976460066828) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584211047) (lf 7231817313704694988822) (lf 7584211047) (lf 7584211047))) (node (node (lf 80999653353768227677749252) (lf 963865986829303854) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1405189058262794264) (lf 8855419035764380090414) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526963769417) (lf 16845684774) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389566565) (lf 7305658338692754096160) (lf 8389566565) (lf 8389566565))) (node (node (lf 963853893275631750) (lf 1117019159478976517) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1026932878448541828) (lf 9150666026733141884986) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025212065) (lf 7674521151578461880332) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211529) (lf 107764756545596) (lf 3211529) (lf 3211529))) (node (node (lf 10625756950164750401552) (lf 117653516222492) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 114912724082829) (lf 1080989262411497556) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608659657) (lf 999887087736193038) (lf 128108608659657) (lf 128108608659657)) (lf 3162439))) (node (node (node (lf 565253) (lf 3539325) (lf 565253) (lf 565253)) (node (lf 105015105904783) (lf 1117015860944044076) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134419) (lf 1022405086275698708) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 999895884366217238) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 1026922978682372154) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1126004372998013082) (lf 7600977394952135344186) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9150593986187843141784) (lf 1022431477239513148) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130791) (lf 999903581618815008) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563942553) (lf 123151745122332) (lf 14563942553) (lf 14563942553)) (node (lf 1646665) (lf 8412679180088710447180) (lf 1646665) (lf 1646665)) (node (lf 1876195) (lf 7674638245168773726220) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 14765506622) (lf 3211543) (lf 3211543))) (node (node (lf 10847144907794660253702) (lf 1026940568519524380) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8707854109071898083468) (lf 8486529212276024311894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150634525732254580904) (lf 7674728318260832927758) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391829))) (node (node (node (lf 598041) (lf 113254932381701) (lf 598041) (lf 598041)) (node (lf 11216124826914795094032) (lf 8264979110216524578862) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511405016791359471638) (lf 1044959918186889238) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1085498367919587536) (lf 114359276273686) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11879456911) (lf 1135020364117164037) (lf 11879456911) (lf 11879456911)) (node (lf 1564859) (lf 981886979388637242) (lf 1564859) (lf 1564859)) (node (lf 9224371956933029675162) (lf 138003474939984) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905708437720) (lf 122060555943968) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 18143888236557) (lf 1116988373152940060) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564270277) (lf 9298276018015710412876) (lf 14564270277) (lf 14564270277)) (node (lf 57731273252903) (lf 118756651761676) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309863) (lf 14899789894) (lf 3309863) (lf 3309863))) (node (node (lf 7046766629) (lf 1135033558256893980) (lf 7046766629) (lf 7046766629)) (node (lf 131406606491847) (lf 9150621008329054142554) (lf 131406606491847) (lf 131406606491847)) (node (lf 2056429) (lf 7674521155976508391444) (lf 2056429) (lf 2056429)) (lf 3490139))) (node (node (node (lf 1812045835) (lf 136348502523932) (lf 1812045835) (lf 1812045835)) (node (lf 16376103076) (lf 9150512897748741242926) (lf 16376103076) (lf 16376103076)) (node (lf 135804653068439) (lf 1022413883174158368) (lf 135804653068439) (lf 135804653068439)) (node (lf 13651122103079349665842) (lf 999902481704517658) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14161207443) (lf 1117010363385823237) (lf 14161207443) (lf 14161207443)) (node (lf 13624713411) (lf 8486484160886587736122) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162959) (lf 15571116136) (lf 123710025162959) (lf 123710025162959)) (node (lf 1139548161054703804) (lf 103365904662576) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2214780943) (lf 981896874993221660) (lf 2214780943) (lf 2214780943)) (node (lf 13893198019) (lf 9298276019115222040654) (lf 13893198019) (lf 13893198019)) (node (lf 66527500755045) (lf 82472901722126) (lf 66527500755045) (lf 66527500755045)) (lf 3309881)) (node (node (lf 12550791339) (lf 1116994970222805036) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192777) (lf 9298240002412830916708) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194637) (lf 120956211626004) (lf 7584194637) (lf 7584194637)) (lf 3457383)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169870) (lf 981902372551442476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8855446076609906966728) (lf 1044959917515800588) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 909415) (lf 6125039690877872898070) (lf 909415) (lf 909415))) (node (node (lf 112709673787531) (lf 1080959575597105159) (lf 112709673787531) (lf 112709673787531)) (node (lf 11584834534455804051498) (lf 9150593962542034059310) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 103972048137830297449857048) (lf 1022435874480783408) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712114405) (lf 990888685782564896) (lf 16712114405) (lf 16712114405))) (node (node (lf 5972893719) (lf 1117024658043895920) (lf 5972893719) (lf 5972893719)) (node (lf 98530627489893313900199942) (lf 8855365009061525962828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709890961617) (lf 6125012663782550487052) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326217) (lf 122060556173372) (lf 3326217) (lf 3326217))) (node (node (lf 1335331) (lf 126450682986524) (lf 1335331) (lf 1335331)) (node (lf 130306960662733) (lf 1117019159478976596) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835915977) (lf 7674638246268285353998) (lf 136904835915977) (lf 136904835915977)) (lf 3375437))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715651750) (lf 1135032458745249836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972369477) (lf 1022425976996937748) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577312605488510992464) (lf 103364159832086) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1140973581) (lf 1080966172666970119) (lf 1140973581) (lf 1140973581)) (node (lf 68723570860061) (lf 8265060181606887161914) (lf 68723570860061) (lf 68723570860061)) (node (lf 190221619183642) (lf 124809469476926) (lf 190221619183642) (lf 190221619183642)) (node (lf 2023655) (lf 7969876233336327274528) (lf 2023655) (lf 2023655))) (node (node (lf 6107144219) (lf 136347495268380) (lf 6107144219) (lf 6107144219)) (node (lf 7047028807) (lf 9298122895628379537484) (lf 7047028807) (lf 7047028807)) (node (lf 1876069) (lf 120955674755084) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 7969885260326791331908) (lf 3440925) (lf 3440925))) (node (node (lf 11745419427) (lf 1135026961187029020) (lf 11745419427) (lf 11745419427)) (node (lf 12322920481182758551622) (lf 9298239994716249522262) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 893027) (lf 108861181181966) (lf 893027) (lf 893027)) (lf 3359063))) (node (node (node (lf 1253511) (lf 5637373959) (lf 1253511) (lf 1253511)) (node (lf 11879702673) (lf 9150422825756193669166) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748119) (lf 1022413882771505178) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367650955440) (lf 14899396630) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14026940557) (lf 126450682986501) (lf 14026940557) (lf 14026940557)) (node (lf 12819341489) (lf 1080966172667183162) (lf 12819341489) (lf 12819341489)) (node (lf 123709890977997) (lf 124809335472216) (lf 123709890977997) (lf 123709890977997)) (node (lf 2072827) (lf 96768029491236) (lf 2072827) (lf 2072827))) (node (node (lf 33537051025421) (lf 102260219002908) (lf 33537051025421) (lf 33537051025421)) (node (lf 15638143177) (lf 9150548944137946316878) (lf 15638143177) (lf 15638143177)) (node (lf 131407277777095) (lf 127552744914956) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457325) (lf 14765654096) (lf 3457325) (lf 3457325))) (node (node (lf 11342766245) (lf 837765192095219756) (lf 11342766245) (lf 11342766245)) (node (lf 8191291231262545068174) (lf 9298276025712291807322) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056431) (lf 6936669407425293664276) (lf 2056431) (lf 2056431)) (lf 3408225))) (node (node (node (lf 10403029131) (lf 102258474057733) (lf 10403029131) (lf 10403029131)) (node (lf 16577454247) (lf 1008901980485746734) (lf 16577454247) (lf 16577454247)) (node (lf 9076798002144061571222) (lf 1022435873407041568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007251) (lf 999903581216161818) (lf 2007251) (lf 2007251))) (node (node (lf 10182728842672787832836) (lf 1135026961925505114) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8338874188302428700867) (lf 8412724206189379584058) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123160269373646) (lf 7674485122781442850828) (lf 123160269373646) (lf 123160269373646)) (node (lf 25636552814) (lf 114361021104176) (lf 25636552814) (lf 25636552814))) (node (node (lf 4228079639) (lf 1080976068271767580) (lf 4228079639) (lf 4228079639)) (node (lf 14698504331) (lf 1117010363385823316) (lf 14698504331) (lf 14698504331)) (node (lf 66527500754985) (lf 7010456380421731205134) (lf 66527500754985) (lf 66527500754985)) (lf 3473723)) (node (node (lf 837765199679471754) (lf 981896874993221676) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 101553901350691461298454544) (lf 9298276032309361573990) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7315693613) (lf 103364025614356) (lf 7315693613) (lf 7315693613)) (lf 3391851))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 1026933971449659436) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 1022401787203895308) (lf 123709085573321) (lf 123709085573321)) (node (lf 16980517101) (lf 118757188632596) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624270987) (lf 138546786959365) (lf 13624270987) (lf 13624270987)) (node (lf 16510337174) (lf 8043744282121173909550) (lf 16510337174) (lf 16510337174)) (node (lf 53332287348821) (lf 16845635616) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056403) (lf 114359544709146) (lf 2056403) (lf 2056403))) (node (node (lf 83572884127876) (lf 1035953267681312868) (lf 83572884127876) (lf 83572884127876)) (node (lf 97926681079912863791333380) (lf 8486529196882861523002) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556769360) (lf 6936642381429482881036) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162371) (lf 12616958008) (lf 3162371) (lf 3162371))) (node (node (lf 1288063580436086798) (lf 981897974504865820) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 44535388872717) (lf 1135026961187029076) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500738601) (lf 84671925010446) (lf 66527500738601) (lf 66527500738601)) (lf 3547567))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 105015240155303) (lf 1008926169741606956) (lf 105015240155303) (lf 105015240155303)) (node (lf 8855446076609772716176) (lf 1022413881966198798) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194343) (lf 7674566193072293806102) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 918836583665713159) (lf 1171471) (lf 1171471)) (node (lf 105016045559963) (lf 9298185929530488422446) (lf 105016045559963) (lf 105016045559963)) (node (lf 136903762043033) (lf 124807857881144) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023543) (lf 1044923081459957792) (lf 2023543) (lf 2023543))) (node (node (lf 5972959257) (lf 95660598984732) (lf 5972959257) (lf 5972959257)) (node (lf 127008023044291) (lf 1026932871938080844) (lf 127008023044291) (lf 127008023044291)) (node (lf 8302034753247350751392) (lf 6493974566855176880140) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178773) (lf 999907981678657598) (lf 3178773) (lf 3178773))) (node (node (lf 10773096719422698307588) (lf 1008923970718318620) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 130305886822541) (lf 8412697199984778100822) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835899593) (lf 990895281644470286) (lf 136904835899593) (lf 136904835899593)) (lf 3408207))) (node (node (node (lf 1171591) (lf 95666437472284) (lf 1171591) (lf 1171591)) (node (lf 1450033) (lf 1135039055815114796) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 1022401787874983958) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192074449) (lf 7674728322658879438870) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3288473613) (lf 963882479503720524) (lf 3288473613) (lf 3288473613)) (node (lf 16980091067) (lf 9298077849736501100602) (lf 16980091067) (lf 16980091067)) (node (lf 122610379350219) (lf 1022435875957178438) (lf 122610379350219) (lf 122610379350219)) (node (lf 13872496543863466164280) (lf 108862389141536) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 102264984453258) (lf 95663149137948) (lf 102264984453258) (lf 102264984453258)) (node (lf 7047094345) (lf 9150593979034708475980) (lf 7047094345) (lf 7047094345)) (node (lf 130307766132901) (lf 103363488743436) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522847) (lf 14899773508) (lf 3522847) (lf 3522847))) (node (node (lf 1384489) (lf 1135030259721961500) (lf 1384489) (lf 1384489)) (node (lf 122609573945543) (lf 9150593986731289870426) (lf 122609573945543) (lf 122609573945543)) (node (lf 909355) (lf 118756785979406) (lf 909355) (lf 909355)) (lf 3211609))) (node (node (node (lf 1646737) (lf 125353386082332) (lf 1646737) (lf 1646737)) (node (lf 1080961229026295952) (lf 8043699246124900122670) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441649815) (lf 1022435873004388378) (lf 119311441649815) (lf 119311441649815)) (node (lf 958515) (lf 7969714100451206758426) (lf 958515) (lf 958515))) (node (node (lf 1204243) (lf 138546787287047) (lf 1204243) (lf 1204243)) (node (lf 12752224432) (lf 8412679170193105797178) (lf 12752224432) (lf 12752224432)) (node (lf 123160135155916) (lf 15235530972) (lf 123160135155916) (lf 123160135155916)) (node (lf 1711436585663037500) (lf 103365233573926) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10477894764999764770828) (lf 1035930175722176540) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5167996939) (lf 9150593980134220103758) (lf 5167996939) (lf 5167996939)) (node (lf 9076870068535266394310) (lf 5682272792713718054926) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211569) (lf 14899937368) (lf 3211569) (lf 3211569))) (node (node (lf 15637815465) (lf 927843783054671916) (lf 15637815465) (lf 15637815465)) (node (lf 1712209) (lf 8855473106447699329120) (lf 1712209) (lf 1712209)) (node (lf 2056395) (lf 6936696429023057936404) (lf 2056395) (lf 2056395)) (lf 3375461)))) (node (node (node (node (lf 548875) (lf 3482023) (lf 548875) (lf 548875)) (node (lf 90673421238059478307651596) (lf 117653516222508) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132505178595473) (lf 124803965452300) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980484301) (lf 127553281785876) (lf 16980484301) (lf 16980484301))) (node (node (lf 1155085) (lf 837765192095219719) (lf 1155085) (lf 1155085)) (node (lf 171531867463704) (lf 9298122879135705120814) (lf 171531867463704) (lf 171531867463704)) (node (lf 53332287332377) (lf 1022425978204897318) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389599349) (lf 14899429402) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893331) (lf 1080990361923141637) (lf 10268893331) (lf 10268893331)) (node (lf 918844288368394372) (lf 8855473085556978401338) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1585320401054597152) (lf 81373255860236) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3547567) (lf 1818680) (lf 3547567) (lf 3547567))) (node (node (lf 6509830173) (lf 1080977167783411740) (lf 6509830173) (lf 6509830173)) (node (lf 12249124496039062568972) (lf 1117015860944044116) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 108807751488355205487591464) (lf 7674566188674247294990) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3260741))) (node (node (node (lf 106501) (lf 3441021) (lf 106501) (lf 106501)) (node (lf 131403519221903) (lf 1135026961187029036) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 15234875406) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 87970996813846) (lf 16040911023) (lf 16040911023))) (node (node (lf 113809185431691) (lf 963872583899070522) (lf 113809185431691) (lf 113809185431691)) (node (lf 1126004373065261210) (lf 9150666020136072118318) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1008925627905540248) (lf 127558583386168) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 974951) (lf 103364830920736) (lf 974951) (lf 974951))) (node (node (lf 14563877015) (lf 5637505052) (lf 14563877015) (lf 14563877015)) (node (lf 8486466154191170060422) (lf 1135019264605585484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013430876934635680) (lf 999887087601975308) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293461) (lf 999917877283455038) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 1117010363385823260) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 8486511197877514797142) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579048063176) (lf 999903580410855438) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3244369))) (node (node (node (lf 335879) (lf 102263641554972) (lf 335879) (lf 335879)) (node (lf 62125695688721) (lf 837765193840148526) (lf 62125695688721) (lf 62125695688721)) (node (lf 48934106488855) (lf 1022431474689376278) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856689) (lf 108861718052886) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5436219409) (lf 1008919575289135182) (lf 5436219409) (lf 5436219409)) (node (lf 4228341807) (lf 9150512904345811009594) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066907) (lf 15235334214) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905641238745) (lf 114359947362336) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 981886983751221386) (lf 1026916379263352860) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14564270279) (lf 9298194953222417596492) (lf 14564270279) (lf 14564270279)) (node (lf 9003074085041039229092) (lf 7969930265536739541004) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277089) (lf 999917877820325958) (lf 3277089) (lf 3277089))) (node (node (lf 7046766631) (lf 1135032458745249820) (lf 7046766631) (lf 7046766631)) (node (lf 131405666967695) (lf 9150612001129799385178) (lf 131405666967695) (lf 131405666967695)) (node (lf 13355938164704931299370) (lf 127552879132686) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3391835))) (node (node (node (lf 7379454317793767374980) (lf 131948911755271) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16443220117) (lf 8043708253324154880046) (lf 16443220117) (lf 16443220117)) (node (lf 118211661586583) (lf 10335576090) (lf 118211661586583) (lf 118211661586583)) (node (lf 811091) (lf 96767358402586) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 1035945568885194757) (lf 10403094675) (lf 10403094675)) (node (lf 1597507) (lf 9298122885732774887482) (lf 1597507) (lf 1597507)) (node (lf 138553499295948) (lf 127558584352872) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104664527069) (lf 14899527718) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2214813719) (lf 927853678659469340) (lf 2214813719) (lf 2214813719)) (node (lf 13758980291) (lf 9298194954321929224270) (lf 13758980291) (lf 13758980291)) (node (lf 9076870067985174806694) (lf 7305586271203111387150) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211577)) (node (node (lf 3959808043) (lf 1026922976333217836) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192783) (lf 9298276029010826690656) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941613) (lf 87970862596116) (lf 1941613) (lf 1941613)) (lf 3506533)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 26941189316623) (lf 131948912214060) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178579089) (lf 1022431474018287628) (lf 132505178579089) (lf 132505178579089)) (node (lf 925807) (lf 990876590483390486) (lf 925807) (lf 925807))) (node (node (lf 81000833945388945089052676) (lf 1026916379263352839) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1531963) (lf 9150566940944269787182) (lf 1531963) (lf 1531963)) (node (lf 103971162662587912732344344) (lf 1022424879364341808) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389566549) (lf 8560036935707285307424) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910037) (lf 1135033558256893957) (lf 1677910037) (lf 1677910037)) (node (lf 1026932878649892996) (lf 9298239979323086733370) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123710025179345) (lf 999881590043754508) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227913) (lf 108864268189756) (lf 3227913) (lf 3227913))) (node (node (lf 15100813465) (lf 119852807913500) (lf 15100813465) (lf 15100813465)) (node (lf 112713566560397) (lf 1117018059967332436) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803303) (lf 87970459942926) (lf 136905372803303) (lf 136905372803303)) (lf 3211591))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 105015105872015) (lf 1135030259721961516) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569923) (lf 1022413882368851988) (lf 14698569923) (lf 14698569923)) (node (lf 62129856913489) (lf 96767089967126) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 927837190414786694) (lf 1035930177802911802) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1548349) (lf 918836584202731578) (lf 1548349) (lf 1548349)) (node (lf 1117015867454455960) (lf 138003474776124) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712130775) (lf 104464342564896) (lf 16712130775) (lf 16712130775))) (node (node (lf 972865490711134356) (lf 125351036813340) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4899528773) (lf 8486466156383682871372) (lf 4899528773) (lf 4899528773)) (node (lf 1892579) (lf 990888684440387596) (lf 1892579) (lf 1892579)) (node (lf 3277079) (lf 14899724350) (lf 3277079) (lf 3277079))) (node (node (lf 11745435815) (lf 1035947767908483100) (lf 11745435815) (lf 11745435815)) (node (lf 1695823) (lf 8855473100950141190230) (lf 1695823) (lf 1695823)) (node (lf 9150666052579047833768) (lf 107761669537806) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3424597))) (node (node (node (lf 598057) (lf 113254932381703) (lf 598057) (lf 598057)) (node (lf 11216124826914660876304) (lf 8412553062806469427246) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12618104419557713690646) (lf 15234940950) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1085498367919587504) (lf 118757322850326) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14026940559) (lf 1135020364855738446) (lf 14026940559) (lf 14026940559)) (node (lf 12819325103) (lf 1008908577555513402) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029609626) (lf 124809469624400) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531563521933528) (lf 14765260832) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 33537319477275) (lf 1135002771930857500) (lf 33537319477275) (lf 33537319477275)) (node (lf 15638012101) (lf 1080977167783460942) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798918) (lf 122060555780108) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375405) (lf 999917878491414608) (lf 3375405) (lf 3375405))) (node (node (lf 3825606697) (lf 1117024657037197340) (lf 3825606697) (lf 3825606697)) (node (lf 122609439662223) (lf 9298194960918998990938) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941707) (lf 999881590580625428) (lf 1941707) (lf 1941707)) (lf 3539291))) (node (node (node (lf 2885787659) (lf 138546786828293) (lf 2885787659) (lf 2885787659)) (node (lf 16376103060) (lf 9298086850338686091310) (lf 16376103060) (lf 16376103060)) (node (lf 135804116066455) (lf 1022420480244023328) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023669) (lf 103364428267546) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 1117010364392734806) (lf 14161240211) (lf 14161240211)) (node (lf 14161584323) (lf 8855419042361449857082) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099727) (lf 5682236762817187397644) (lf 122610245099727) (lf 122610245099727)) (node (lf 1139548161054572732) (lf 104465416306736) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 4228128791) (lf 1008918473160097820) (lf 4228128791) (lf 4228128791)) (node (lf 14698537163) (lf 1008923970718318676) (lf 14698537163) (lf 14698537163)) (node (lf 57731273498665) (lf 5903651735997144842254) (lf 57731273498665) (lf 57731273498665)) (lf 3359035)) (node (node (lf 11745452171) (lf 1135009369000722476) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192721) (lf 9298276031209849946212) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194605) (lf 9932570644) (lf 7584194605) (lf 7584194605)) (lf 3309929)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122137102) (lf 1026938369496236076) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8265082710607389065360) (lf 15234859020) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7449927759) (lf 720658407509721110) (lf 7449927759) (lf 7449927759))) (node (node (lf 79174300680324) (lf 1116988373152940039) (lf 79174300680324) (lf 79174300680324)) (node (lf 11584834534455804051482) (lf 9298167915131978907694) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123709622509769) (lf 124809335144496) (lf 123709622509769) (lf 123709622509769)) (node (lf 2040053) (lf 999895885037305888) (lf 2040053) (lf 2040053))) (node (node (lf 2214797333) (lf 1135039055815114757) (lf 2214797333) (lf 2214797333)) (node (lf 98531217785703672605851654) (lf 9150512914241415659596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890961569) (lf 6936669403027247153164) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195149) (lf 14765490236) (lf 3195149) (lf 3195149))) (node (node (lf 11208532131) (lf 131948912214044) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301325) (lf 1135033558256894036) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835915945) (lf 999895883829346318) (lf 136904835915945) (lf 136904835915945)) (lf 3440973))) (node (node (node (lf 122887) (lf 3473791) (lf 122887) (lf 122887)) (node (lf 8781442908838841073806) (lf 1080990361923141676) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972254741) (lf 1022431474555158548) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488510992432) (lf 990896381692985366) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731791) (lf 1080966174210916410) (lf 2214731791) (lf 2214731791)) (node (lf 68723570745373) (lf 8412634134196832010298) (lf 68723570745373) (lf 68723570745373)) (node (lf 190221619118106) (lf 12751495230) (lf 190221619118106) (lf 190221619118106)) (node (lf 2023639) (lf 107762877497376) (lf 2023639) (lf 2023639))) (node (node (lf 50031738724379) (lf 138546786959388) (lf 50031738724379) (lf 50031738724379)) (node (lf 5436416069) (lf 8855419052257054507084) (lf 5436416069) (lf 5436416069)) (node (lf 57731139018789) (lf 9395699724) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473693) (lf 114362363281476) (lf 3473693) (lf 3473693))) (node (node (lf 127005338427555) (lf 1026943867054456860) (lf 127005338427555) (lf 127005338427555)) (node (lf 12322920481182758551566) (lf 9298276023513268551766) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 893003) (lf 999913476015652878) (lf 893003) (lf 893003)) (lf 3408215))) (node (node (node (lf 1384583) (lf 9060384796) (lf 1384583) (lf 1384583)) (node (lf 16174686383) (lf 9297996778346138517550) (lf 16174686383) (lf 16174686383)) (node (lf 122610110881991) (lf 124804904976410) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085497268139327664) (lf 127553416003606) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11879587985) (lf 126452897726548) (lf 11879587985) (lf 11879587985)) (node (lf 12819341473) (lf 1116994970223018042) (lf 12819341473) (lf 12819341473)) (node (lf 139103322218715) (lf 124809469689944) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056411) (lf 103365099356196) (lf 2056411) (lf 2056411))) (node (node (lf 18143888187405) (lf 963872580610506780) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663051) (lf 8412697195586731589710) (lf 1663051) (lf 1663051)) (node (lf 131407277777063) (lf 5682263785514463297550) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506477) (lf 1044957173300133968) (lf 3506477) (lf 3506477))) (node (node (lf 11879653543) (lf 95663149137964) (lf 11879653543) (lf 11879653543)) (node (lf 8781587041621250719886) (lf 8486529217773582450784) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1958091) (lf 990876590349172756) (lf 1958091) (lf 1958091)) (lf 3440993))) (node (node (node (lf 11476770955) (lf 102258474057735) (lf 11476770955) (lf 11476770955)) (node (lf 16577454231) (lf 1026916379263664174) (lf 16577454231) (lf 16577454231)) (node (lf 9076770979996205891734) (lf 124809335013408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056439) (lf 104463939911706) (lf 2056439) (lf 2056439))) (node (node (lf 83418980732527781374738436) (lf 1035951066443415557) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1613893) (lf 8486511182484352008250) (lf 1613893) (lf 1613893)) (node (lf 123160269340878) (lf 999877191997177868) (lf 123160269340878) (lf 123160269340878)) (node (lf 210014640652350) (lf 118759067680816) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 4228079631) (lf 1117004865827602460) (lf 4228079631) (lf 4228079631)) (node (lf 8043708269824413548682) (lf 1135024762163740756) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642341) (lf 7231817309306648477710) (lf 66528037642341) (lf 66528037642341)) (lf 3506491)) (node (node (lf 26941055131661) (lf 1026932871938015276) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461164236816) (lf 9298276037806919712880) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389501005) (lf 990896381558767636) (lf 8389501005) (lf 8389501005)) (lf 3457387))))) (node (node (node (node (node (lf 90119) (lf 3408241) (lf 90119) (lf 90119)) (node (lf 33538393350157) (lf 1080977167783411756) (lf 33538393350157) (lf 33538393350157)) (node (lf 132505178595529) (lf 1022405085738827788) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175177933) (lf 122060555845652) (lf 16175177933) (lf 16175177933))) (node (node (lf 11476885643) (lf 138546786959367) (lf 11476885643) (lf 11476885643)) (node (lf 16510140566) (lf 8412679163596036030510) (lf 16510140566) (lf 16510140566)) (node (lf 66526426882133) (lf 124805576065060) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859795) (lf 118757591285786) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 1080989263955099748) (lf 1237015) (lf 1237015)) (node (lf 97926681115941660810297348) (lf 8855464078357723643962) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401054597152) (lf 7231790286609372577804) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3416479) (lf 12751192120) (lf 3416479) (lf 3416479))) (node (node (lf 1288063580033433614) (lf 1008919572671741980) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 12249124497688531386436) (lf 1026943867054456916) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66528037642313) (lf 6493974567954688507918) (lf 66528037642313) (lf 66528037642313)) (lf 3178821))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 97318524477583) (lf 1026940568519524396) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 1022431474152505358) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 7969714098252183502870) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 918836587625283642) (lf 3154255887) (lf 3154255887)) (node (lf 103916399583387) (lf 8855473078959908634670) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930377) (lf 124808529051704) (lf 136904298930377) (lf 136904298930377)) (node (lf 991351) (lf 10737877024) (lf 991351) (lf 991351))) (node (node (lf 5973155865) (lf 102258474057756) (lf 5973155865) (lf 5973155865)) (node (lf 127008023109831) (lf 1035940071327039564) (lf 127008023109831) (lf 127008023109831)) (node (lf 1013431976714764448) (lf 6936696424625011425292) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195157) (lf 108864402407486) (lf 3195157) (lf 3195157))) (node (node (lf 15369281699) (lf 1026938369496236060) (lf 15369281699) (lf 15369281699)) (node (lf 130306960629901) (lf 8855419057754612645974) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835899561) (lf 103363622961166) (lf 136904835899561) (lf 136904835899561)) (lf 3440975))) (node (node (node (lf 1237127) (lf 95666571690012) (lf 1237127) (lf 1237127)) (node (lf 26941189365777) (lf 1135043453861691436) (lf 26941189365777) (lf 26941189365777)) (node (lf 12544308434414017740820) (lf 1022405086409916438) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507192074417) (lf 107762206408726) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435957261) (lf 1035940071326973957) (lf 5435957261) (lf 5435957261)) (node (lf 2072765) (lf 8412643141396086767674) (lf 2072765) (lf 2072765)) (node (lf 122610379350171) (lf 124809335324742) (lf 122610379350171) (lf 122610379350171)) (node (lf 13872496543863466033208) (lf 7969930276531855818784) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 119857170497674) (lf 963865983540641820) (lf 119857170497674) (lf 119857170497674)) (node (lf 7047159881) (lf 9298167931624653324364) (lf 7047159881) (lf 7047159881)) (node (lf 134705812644037) (lf 990896381021896716) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178785) (lf 7969930297422576746566) (lf 3178785) (lf 3178785))) (node (node (lf 2751782949) (lf 1035953265466703900) (lf 2751782949) (lf 2751782949)) (node (lf 114912858267791) (lf 9298167939321234718810) (lf 114912858267791) (lf 114912858267791)) (node (lf 811083) (lf 122060555796494) (lf 811083) (lf 811083)) (lf 3277145))) (node (node (node (lf 1384601) (lf 126450682527749) (lf 1384601) (lf 1384601)) (node (lf 3959840803) (lf 8412634127599762243630) (lf 3959840803) (lf 3959840803)) (node (lf 135804250415255) (lf 138003474497562) (lf 135804250415255) (lf 135804250415255)) (node (lf 974947) (lf 990879889286758426) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 138547525812308) (lf 1543675923) (lf 1543675923)) (node (lf 12752224416) (lf 8486466146488078221370) (lf 12752224416) (lf 12752224416)) (node (lf 138553499295962) (lf 1802339) (lf 138553499295962) (lf 138553499295962)) (node (lf 208915598835772) (lf 104464745218086) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 10478020867438799962124) (lf 1080966172666970140) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 6107553867) (lf 9298185947122674466894) (lf 6107553867) (lf 6107553867)) (node (lf 9076870068535266394278) (lf 5903633721598635327502) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260721) (lf 1818844) (lf 3260721) (lf 3260721))) (node (node (lf 1400875) (lf 102260219002924) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 9150621011627589025888) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056363) (lf 7674566191972782178324) (lf 2056363) (lf 2056363)) (lf 3391845)))) (node (node (node (node (lf 548883) (lf 3506545) (lf 548883) (lf 548883)) (node (lf 90673421238057828838834188) (lf 119852807913516) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 123709085556937) (lf 1022420478901846028) (lf 123709085556937) (lf 123709085556937)) (node (lf 1135039063399366860) (lf 5903651740395191353366) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 42333143965709) (lf 837765197262700590) (lf 42333143965709) (lf 42333143965709)) (node (lf 1405189058262794264) (lf 8265123225404600696878) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526426865737) (lf 1022431475763118118) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121131109) (lf 127553684439066) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429659287) (lf 1080990363332509798) (lf 14429659287) (lf 14429659287)) (node (lf 8412634141899923931268) (lf 9150620990736868098106) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025212121) (lf 5682272791614206427148) (lf 123710025212121) (lf 123710025212121)) (node (lf 3383707) (lf 990896384243122236) (lf 3383707) (lf 3383707))) (node (node (lf 6509830161) (lf 1117005965339246620) (lf 6509830161) (lf 6509830161)) (node (lf 12249124497688531337228) (lf 1135030259721961556) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132506789404901) (lf 7969714093854136991758) (lf 132506789404901) (lf 132506789404901)) (lf 3293509))) (node (node (node (lf 172037) (lf 3473789) (lf 172037) (lf 172037)) (node (lf 105015105904807) (lf 1026943867054456876) (lf 105015105904807) (lf 105015105904807)) (node (lf 14698602707) (lf 16845488142) (lf 14698602707) (lf 14698602707)) (node (lf 16040714415) (lf 7305658333195195957270) (lf 16040714415) (lf 16040714415))) (node (node (lf 783705509597364358) (lf 981886982408585274) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9224227824150619963546) (lf 9298239972726016966702) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117015867454570648) (lf 1859640) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 974935) (lf 7969849211738563002400) (lf 974935) (lf 974935))) (node (node (lf 10805780629) (lf 117653515894812) (lf 10805780629) (lf 10805780629)) (node (lf 8486466157489772093574) (lf 8043744298613848326220) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 827491) (lf 87970325725196) (lf 827491) (lf 827491)) (node (lf 3326229) (lf 118760007204926) (lf 3326229) (lf 3326229))) (node (node (lf 56628003282983) (lf 1135024762163740700) (lf 56628003282983) (lf 56628003282983)) (node (lf 8707854109071898132620) (lf 8855446079352376918102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579048063144) (lf 104463134605326) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342673))) (node (node (node (lf 204817) (lf 112155286536199) (lf 204817) (lf 204817)) (node (lf 62125695672337) (lf 7896044228741662457902) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104419557713788998) (lf 124809334931478) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 132507057660081) (lf 990906277297782806) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9731956877) (lf 1035941170838618117) (lf 9731956877) (lf 9731956877)) (node (lf 516155) (lf 9298086856935755857978) (lf 516155) (lf 516155)) (node (lf 122610245001371) (lf 1022435876628267088) (lf 122610245001371) (lf 122610245001371)) (node (lf 1121531563521933528) (lf 999917875270189088) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 981886983751221386) (lf 1035923578652311580) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15638012103) (lf 9150666036628746534988) (lf 15638012103) (lf 15638012103)) (node (lf 9003074083391570215076) (lf 990906276626694156) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178789) (lf 8560262136579375169606) (lf 3178789) (lf 3178789))) (node (node (lf 3288670245) (lf 1080990361923141660) (lf 3288670245) (lf 3288670245)) (node (lf 122609439695047) (lf 9298185953719744233562) (lf 122609439695047) (lf 122609439695047)) (node (lf 1958125) (lf 5903633724897170210836) (lf 1958125) (lf 1958125)) (lf 3440987))) (node (node (node (lf 1138699) (lf 131950455947292) (lf 1138699) (lf 1138699)) (node (lf 16443023509) (lf 8412643134799017001006) (lf 16443023509) (lf 16443023509)) (node (lf 135804653068487) (lf 16845586458) (lf 135804653068487) (lf 135804653068487)) (node (lf 811059) (lf 10335223834) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 1035945571099918422) (lf 14161191059) (lf 14161191059)) (node (lf 4765294659) (lf 8265123232001670463546) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195735) (lf 1859806) (lf 123710025195735) (lf 123710025195735)) (node (lf 139104664395965) (lf 127554489745446) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214813711) (lf 112155823800348) (lf 2214813711) (lf 2214813711)) (node (lf 14698520779) (lf 9150666037728258162766) (lf 14698520779) (lf 14698520779)) (node (lf 1908841) (lf 990874390923231246) (lf 1908841) (lf 1908841)) (lf 3227961)) (node (node (lf 3959775243) (lf 1035930175722176556) (lf 3959775243) (lf 3959775243)) (node (lf 62128917192781) (lf 9150621013826612281444) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194661) (lf 990888684977258516) (lf 7584194661) (lf 7584194661)) (lf 3359079)))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 25841409253391) (lf 136347495596076) (lf 25841409253391) (lf 25841409253391)) (node (lf 132506252353737) (lf 1022435872064864268) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211023) (lf 999883789738131478) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017446539126980612) (lf 1035923578652311557) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33539064487979) (lf 9298140893534214635566) (lf 33539064487979) (lf 33539064487979)) (node (lf 103972048106303450790821912) (lf 1022425978875985968) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7852564565) (lf 91270202834976) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214797335) (lf 1135033558256893959) (lf 2214797335) (lf 2214797335)) (node (lf 1630279) (lf 9298276008120105762874) (lf 1630279) (lf 1630279)) (node (lf 123710025179297) (lf 82472767504396) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260681) (lf 114361826410556) (lf 3260681) (lf 3260681))) (node (node (lf 15100813457) (lf 123151745450012) (lf 15100813457) (lf 15100813457)) (node (lf 121509793849485) (lf 1135032458745249876) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404873) (lf 90169483231246) (lf 132506789404873) (lf 132506789404873)) (lf 3260743))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 131404458745999) (lf 1080989262411497516) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569875) (lf 124804502323220) (lf 14698569875) (lf 14698569875)) (node (lf 62129722695761) (lf 122055857471510) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 927837190347636870) (lf 1035930177937129530) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33539064438813) (lf 7896125300132025040954) (lf 33539064438813) (lf 33539064438813)) (node (lf 1794139) (lf 16845865020) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 7305793446681575456800) (lf 2040055) (lf 2040055))) (node (node (lf 1269787) (lf 126450682658844) (lf 1269787) (lf 1269787)) (node (lf 5436416071) (lf 8855401037858544992332) (lf 5436416071) (lf 5436416071)) (node (lf 1859779) (lf 96766418878476) (lf 1859779) (lf 1859779)) (node (lf 3293463) (lf 127556100358206) (lf 3293463) (lf 3293463))) (node (node (lf 127005338443943) (lf 1080983764853276700) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535523106831) (lf 9150621006130030886998) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052578913616040) (lf 990900779202691086) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473749))) (node (node (node (lf 79791760605869320014184452) (lf 113258757996572) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879702697) (lf 8486340039101441851438) (lf 11879702697) (lf 11879702697)) (node (lf 12618104419007622332438) (lf 16845553686) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8892402629997261095088) (lf 122060555862038) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805715085) (lf 117656804573268) (lf 10805715085) (lf 10805715085)) (node (lf 1564847) (lf 1026922976333430842) (lf 1564847) (lf 1564847)) (node (lf 9224362949183415074970) (lf 1044959922079203408) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136905708339416) (lf 14899478560) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 15944730714125) (lf 918836583665713180) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564335817) (lf 1117005965339295822) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563847118798886) (lf 14765096972) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391789) (lf 8560262142076933308496) (lf 3391789) (lf 3391789))) (node (node (lf 7046832169) (lf 1135039055815114780) (lf 7046832169) (lf 7046832169)) (node (lf 131406606491791) (lf 9150666044325327929434) (lf 131406606491791) (lf 131406606491791)) (node (lf 1941675) (lf 82473304375316) (lf 1941675) (lf 1941675)) (lf 3318163))) (node (node (node (lf 5033271307) (lf 138546786828295) (lf 5033271307) (lf 5033271307)) (node (lf 16375906452) (lf 963865983540953134) (lf 16375906452) (lf 16375906452)) (node (lf 9076798002144061571270) (lf 1022425977802244128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056437) (lf 7969849208440028119066) (lf 2056437) (lf 2056437))) (node (node (lf 945840594210685075) (lf 1135024762163740677) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 13624729795) (lf 9150566947541339553850) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926708973774) (lf 5903597691702104670220) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 1139548160517701820) (lf 107763951239216) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 4228128783) (lf 1026932871938015260) (lf 4228128783) (lf 4228128783)) (node (lf 13893197963) (lf 1035945568885194836) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642343) (lf 6051225688587089690638) (lf 66528037642343) (lf 66528037642343)) (lf 3391803)) (node (node (lf 12550758563) (lf 112155823800364) (lf 12550758563) (lf 12550758563)) (node (lf 101553310987325458780586000) (lf 9150666050922397696102) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389501029) (lf 990895282047123476) (lf 8389501029) (lf 8389501029)) (lf 3342697)))) (node (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 91277957943849737030778894) (lf 1080981565829988396) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8855378520966094717072) (lf 1022399588314824718) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 909391) (lf 7010483406417541988374) (lf 909391) (lf 909391))) (node (node (lf 918813498284261508) (lf 1135002771930857479) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11584834534455803985946) (lf 8486529190285791756334) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136904298930391) (lf 1044959919931719728) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980549861) (lf 96767761055776) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410069) (lf 1135039055815114759) (lf 3825410069) (lf 3825410069)) (node (lf 98531217821732469624815622) (lf 9298086866831360507980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890896033) (lf 990876589812301836) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244301) (lf 14899707964) (lf 3244301) (lf 3244301))) (node (node (lf 11476967587) (lf 136347495596060) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323533) (lf 1117024657037197396) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803301) (lf 96766553096206) (lf 136905372803301) (lf 136905372803301)) (lf 3457357))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 8781505959783715651726) (lf 1117019159478976556) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308436063486623812) (lf 1022435872601735188) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13577312605488510795824) (lf 999903580947726358) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473615) (lf 1116994971229945914) (lf 3288473615) (lf 3288473615)) (node (lf 1423171021246398492) (lf 8486421110491804434490) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 1558295504352788506) (lf 16845881406) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2039929) (lf 7674737335355692335136) (lf 2039929) (lf 2039929))) (node (node (lf 6107389979) (lf 837765192095219740) (lf 6107389979) (lf 6107389979)) (node (lf 5973286981) (lf 9150566957436944203852) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076773038304280644) (lf 7969840193544191967244) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490077) (lf 122060556238916) (lf 3490077) (lf 3490077))) (node (node (lf 15503515811) (lf 1035951066443415580) (lf 15503515811) (lf 15503515811)) (node (lf 12322920481182758518798) (lf 8412724223781565628506) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 892971) (lf 114358739402766) (lf 892971) (lf 892971)) (lf 3424599))) (node (node (node (lf 1646727) (lf 117656804573212) (lf 1646727) (lf 1646727)) (node (lf 132503030849681) (lf 7600977388355065577518) (lf 132503030849681) (lf 132503030849681)) (node (lf 135804653084887) (lf 1022420479841370138) (lf 135804653084887) (lf 135804653084887)) (node (lf 974965) (lf 6936696432321592819738) (lf 974965) (lf 974965))) (node (node (lf 14027071633) (lf 131950455947348) (lf 14027071633) (lf 14027071633)) (node (lf 12819243169) (lf 1135009369000935482) (lf 12819243169) (lf 12819243169)) (node (lf 139103053766861) (lf 1044959922616074328) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056379) (lf 14899511332) (lf 2056379) (lf 2056379))) (node (node (lf 33537319477269) (lf 981886979388424220) (lf 33537319477269) (lf 33537319477269)) (node (lf 5302231115) (lf 8855419053356566134862) (lf 5302231115) (lf 5302231115)) (node (lf 135805324288199) (lf 7674512145478718750734) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359023) (lf 14899871824) (lf 3359023) (lf 3359023))) (node (node (lf 15637749927) (lf 1026916379263352876) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092566125297806) (lf 8855464099248444571744) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958059) (lf 999883789603913748) (lf 1958059) (lf 1958059)) (lf 3473761))) (node (node (node (lf 13624254603) (lf 117656804573228) (lf 13624254603) (lf 13624254603)) (node (lf 16577257623) (lf 1080959575597416494) (lf 16577257623) (lf 16577257623)) (node (lf 9076798002144061472918) (lf 138003474546720) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023651) (lf 999907979262738458) (lf 2023651) (lf 2023651))) (node (node (lf 10182981044251920580612) (lf 1080987064931844192) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 55531042021443) (lf 8855446063959214129210) (lf 55531042021443) (lf 55531042021443)) (node (lf 122610177982670) (lf 78074720927756) (lf 122610177982670) (lf 122610177982670)) (node (lf 25636552766) (lf 14765391920) (lf 25636552766) (lf 25636552766))) (node (node (lf 4228046863) (lf 1135019264605519900) (lf 4228046863) (lf 4228046863)) (node (lf 1679437) (lf 1026940568519524436) (lf 1679437) (lf 1679437)) (node (lf 62129454227529) (lf 7969687072256372719630) (lf 62129454227529) (lf 62129454227529)) (lf 3522875)) (node (node (lf 24741897609229) (lf 1080976068271767596) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 1022395190134030348) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389500973) (lf 104463537258516) (lf 8389500973) (lf 8389500973)) (lf 3506539))))) (node (node (node (node (node (lf 548871) (lf 3441009) (lf 548871) (lf 548871)) (node (lf 59927477755949) (lf 1117005965339246636) (lf 59927477755949) (lf 59927477755949)) (node (lf 132506252353743) (lf 1022407284762116108) (lf 132506252353743) (lf 132506252353743)) (node (lf 16980484325) (lf 14765162516) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624369291) (lf 138547525812268) (lf 13624369291) (lf 13624369291)) (node (lf 135252682260630) (lf 8855401021365870575662) (lf 135252682260630) (lf 135252682260630)) (node (lf 66526963769431) (lf 1044959919126413348) (lf 66526963769431) (lf 66526963769431)) (node (lf 1126035163149254866) (lf 122060555894810) (lf 1126035163149254866) (lf 1126035163149254866))) (node (node (lf 5838675991) (lf 1117018059967332359) (lf 5838675991) (lf 5838675991)) (node (lf 125907840311491) (lf 9150611983537613340730) (lf 125907840311491) (lf 125907840311491)) (node (lf 193520556769312) (lf 990873291277369356) (lf 193520556769312) (lf 193520556769312)) (node (lf 3449251) (lf 122060286918712) (lf 3449251) (lf 3449251))) (node (node (lf 1318945) (lf 1026933971449659420) (lf 1318945) (lf 1318945)) (node (lf 12248998395249496195084) (lf 1035951066443415636) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 66528037642281) (lf 7010483402019495477262) (lf 66528037642281) (lf 66528037642281)) (lf 3195205))) (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (node (lf 131403519221927) (lf 1080983764853276716) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 1022435872199081998) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 990879889018322966) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 927843786880041018) (lf 5301739535) (lf 5301739535)) (node (lf 105015911211163) (lf 9150620984139798331438) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930329) (lf 124809065988152) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121147495) (lf 990895282852429856) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893333) (lf 112155286667292) (lf 10268893333) (lf 10268893333)) (node (lf 7896134315035445444742) (lf 1080976068271833164) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1013431976714698912) (lf 7674566187574735667212) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227925) (lf 999913479236878398) (lf 3227925) (lf 3227925))) (node (node (lf 15369314469) (lf 1035945568885194780) (lf 15369314469) (lf 15369314469)) (node (lf 8707854109071898132676) (lf 9150566962934502342742) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803273) (lf 7969849201842958352398) (lf 136905372803273) (lf 136905372803273)) (lf 3457359))) (node (node (node (lf 1368199) (lf 102258473926661) (lf 1368199) (lf 1368199)) (node (lf 62125695688749) (lf 7527109347266800336942) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308436063486509076) (lf 1022413882503069718) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 132507191877809) (lf 990900779739562006) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288604689) (lf 1135019265344110668) (lf 3288604689) (lf 3288604689)) (node (lf 1564735) (lf 8486430117691059191866) (lf 1564735) (lf 1564735)) (node (lf 121510733439131) (lf 124809469542470) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643491687329514818043960) (lf 990906277968871456) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 119859250946194) (lf 981880382318559260) (lf 119859250946194) (lf 119859250946194)) (node (lf 13490512069) (lf 8855473095452583051340) (lf 13490512069) (lf 13490512069)) (node (lf 128108474179749) (lf 999903580276637708) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211553) (lf 8560226107782356140102) (lf 3211553) (lf 3211553))) (node (node (lf 3288670247) (lf 1080989262411497500) (lf 3288670247) (lf 3288670247)) (node (lf 131406606508239) (lf 8486529214475047567450) (lf 131406606508239) (lf 131406606508239)) (node (lf 811051) (lf 14765113358) (lf 811051) (lf 811051)) (lf 3342681))) (node (node (node (lf 1646745) (lf 126452897726492) (lf 1646745) (lf 1646745)) (node (lf 3959840787) (lf 8855355985369596788782) (lf 3959840787) (lf 3959840787)) (node (lf 122609976631495) (lf 124809469181978) (lf 122609976631495) (lf 122609976631495)) (node (lf 974931) (lf 999887088541499418) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 1008923973335646294) (lf 1812111379) (lf 1812111379)) (node (lf 12752126112) (lf 8855401027962940342330) (lf 12752126112) (lf 12752126112)) (node (lf 1135030266232520908) (lf 1859804) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 208915598770236) (lf 114360350015526) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 10478020865789331144716) (lf 1116994970222805020) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 6107521091) (lf 8855473096552094679118) (lf 6107521091) (lf 6107521091)) (node (lf 8781695141208057757862) (lf 7010438366023221690382) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309873) (lf 15571058792) (lf 3309873) (lf 3309873))) (node (node (lf 3154485291) (lf 981886979388424236) (lf 3154485291) (lf 3154485291)) (node (lf 62127843434573) (lf 9150666047623862812768) (lf 62127843434573) (lf 62127843434573)) (node (lf 1663147) (lf 990879888884105236) (lf 1663147) (lf 1663147)) (lf 3424613)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 123151745450028) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 1022421578413490188) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 7010456384819777716246) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 927837189810274350) (lf 42334217805837) (lf 42334217805837)) (node (lf 1405189058262794264) (lf 8412697177994545545262) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526426865689) (lf 15235072038) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121131093) (lf 747685502832132128) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429642899) (lf 1080990363466727526) (lf 14429642899) (lf 14429642899)) (node (lf 1026930679425286276) (lf 9298194943326812946490) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025212113) (lf 5903633720499123699724) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178761) (lf 104466221613116) (lf 3178761) (lf 3178761))) (node (node (lf 53328528777241) (lf 1135020364117164060) (lf 53328528777241) (lf 53328528777241)) (node (lf 121510062301387) (lf 1035953265466703956) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835916005) (lf 990879888481452046) (lf 136904835916005) (lf 136904835916005)) (lf 3342661))) (node (node (node (lf 303109) (lf 3506557) (lf 303109) (lf 303109)) (node (lf 96218744414351) (lf 1080987063388209196) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134467) (lf 1022401787740766228) (lf 14430134467) (lf 14430134467)) (node (lf 1080995317645164718) (lf 91269531746326) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 927820697673220230) (lf 1008908580172857402) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1126003273486385306) (lf 9298276001523035996206) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1117012018962432152) (lf 1022424880169648188) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7986798679) (lf 990896382364074016) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877013) (lf 119852807585820) (lf 14563877013) (lf 14563877013)) (node (lf 8486466157489704943750) (lf 8265105227498765598796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 843875) (lf 7231862344203410636812) (lf 843875) (lf 843875)) (node (lf 3162391) (lf 122060556189758) (lf 3162391) (lf 3162391))) (node (node (lf 10846892702916925472774) (lf 1008926169741606940) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8707854107422429315212) (lf 9150593984532266614870) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855486620552901755048) (lf 7305793436785970806798) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375445))) (node (node (node (lf 598033) (lf 112159246352412) (lf 598033) (lf 598033)) (node (lf 11215841098488869093392) (lf 8043618181331607306286) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419557713788950) (lf 124809469149206) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 132506789224625) (lf 999913476552523798) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805715087) (lf 1117005966346223694) (lf 10805715087) (lf 10805715087)) (node (lf 516143) (lf 963872580610719802) (lf 516143) (lf 516143)) (node (lf 9224371956933029675210) (lf 124809335406672) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905708437736) (lf 118757993938976) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 18143888236565) (lf 1080959575597105180) (lf 18143888236565) (lf 18143888236565)) (node (lf 14027399365) (lf 9298239989218691383372) (lf 14027399365) (lf 14027399365)) (node (lf 1892455) (lf 114358605185036) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 14765572166) (lf 3162407) (lf 3162407))) (node (node (lf 3825541157) (lf 1117019159478976540) (lf 3825541157) (lf 3825541157)) (node (lf 122609439694991) (lf 8855473103149164445786) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941731) (lf 675621311724306452) (lf 1941731) (lf 1941731)) (lf 3473755))) (node (node (node (lf 1006739467) (lf 136347495137287) (lf 1006739467) (lf 1006739467)) (node (lf 12617810068) (lf 8855364992568851546158) (lf 12617810068) (lf 12617810068)) (node (lf 122609976533143) (lf 1022408385615937568) (lf 122609976533143) (lf 122609976533143)) (node (lf 679987) (lf 990895282449776666) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 1080981567373705302) (lf 10403111059) (lf 10403111059)) (node (lf 13356277955) (lf 8412697184591615311930) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195727) (lf 2056414) (lf 123710025195727) (lf 123710025195727)) (node (lf 1139548161054703836) (lf 11811618864) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 4228128795) (lf 963882476215304220) (lf 4228128795) (lf 4228128795)) (node (lf 13758980235) (lf 9298239990318203011150) (lf 13758980235) (lf 13758980235)) (node (lf 62129454243941) (lf 999881590177972238) (lf 62129454243941) (lf 62129454243941)) (lf 3277113)) (node (node (lf 11745452195) (lf 1080966172666970156) (lf 11745452195) (lf 11745452195)) (node (lf 53331750395921) (lf 9298194966416557129828) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389533805) (lf 96766955749396) (lf 8389533805) (lf 8389533805)) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169894) (lf 138546787287084) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132506252353681) (lf 124809469067276) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584210991) (lf 84672461881366) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017453136398098436) (lf 1080959575597105157) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33539064487963) (lf 8855446057362144362542) (lf 33539064487963) (lf 33539064487963)) (node (lf 103972048137830297584074776) (lf 1022431476434206768) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980582645) (lf 7674638256163890004000) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825410071) (lf 1117024657909678192) (lf 3825410071) (lf 3825410071)) (node (lf 56630687948871) (lf 927853679062138956) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025113761) (lf 5903651734897633214476) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293449) (lf 118759872987196) (lf 3293449) (lf 3293449))) (node (node (lf 123156108083344) (lf 125351037141020) (lf 123156108083344) (lf 123156108083344)) (node (lf 121510062301381) (lf 1080990361923141716) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789404841) (lf 91268994875406) (lf 132506789404841) (lf 132506789404841)) (lf 3342663))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (node (lf 7010555477762724118670) (lf 1117018059967332396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 981902380672499858) (lf 1022420479438716948) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 62129454063665) (lf 10066788374) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187857) (lf 1080966172666970117) (lf 1187857) (lf 1187857)) (node (lf 68723570860077) (lf 8043699252721969889338) (lf 68723570860077) (lf 68723570860077)) (node (lf 190221619183690) (lf 1022431477373730878) (lf 190221619183690) (lf 190221619183690)) (node (lf 16577781975) (lf 7674728328156437577760) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959660571) (lf 131948911886364) (lf 3959660571) (lf 3959660571)) (node (lf 5973286983) (lf 9150548943038434689100) (lf 5973286983) (lf 5973286983)) (node (lf 1859747) (lf 891789696731381772) (lf 1859747) (lf 1859747)) (node (lf 3375389) (lf 7674737355146901635140) (lf 3375389) (lf 3375389))) (node (node (lf 15503532199) (lf 1117012562409111580) (lf 15503532199) (lf 15503532199)) (node (lf 43435743043599) (lf 9150666042126304673878) (lf 43435743043599) (lf 43435743043599)) (node (lf 909421) (lf 999907978457432078) (lf 909421) (lf 909421)) (lf 3490133))) (node (node (node (lf 1187975) (lf 5637373957) (lf 1187975) (lf 1187975)) (node (lf 132503030849705) (lf 8855274920576303972398) (lf 132503030849705) (lf 132503030849705)) (node (lf 122610110882003) (lf 1022405086678351898) (lf 122610110882003) (lf 122610110882003)) (node (lf 1085498367919390896) (lf 14765178902) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11879456909) (lf 125353386082388) (lf 11879456909) (lf 11879456909)) (node (lf 12819325103) (lf 1035930175722389562) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956382669815962) (lf 15235416144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905574121688) (lf 127554087092256) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 33537051025429) (lf 927843783054671900) (lf 33537051025429) (lf 33537051025429)) (node (lf 15638077641) (lf 1135020364117213262) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563297027211302) (lf 14899314700) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440941) (lf 122060556337232) (lf 3440941) (lf 3440941))) (node (node (lf 7046897705) (lf 1135043453861691420) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092566125297862) (lf 9298239996915272777818) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958115) (lf 5903651739295679725588) (lf 1958115) (lf 1958115)) (lf 3375457))) (node (node (node (lf 9597722763) (lf 138547525812252) (lf 9597722763) (lf 9597722763)) (node (lf 12819161239) (lf 981880382318870574) (lf 12819161239) (lf 12819161239)) (node (lf 8191327264458147414166) (lf 1022431475360464928) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007267) (lf 990896381961420826) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 1035947767908483077) (lf 1220629) (lf 1220629)) (node (lf 14161600707) (lf 9298140900131284402234) (lf 14161600707) (lf 14161600707)) (node (lf 123160269373654) (lf 6493893502061884063756) (lf 123160269373654) (lf 123160269373654)) (node (lf 9335178535360133824700) (lf 108863462883376) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1812127759) (lf 1035940071326973980) (lf 1812127759) (lf 1812127759)) (node (lf 14698504387) (lf 1080981565829988436) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243913) (lf 6936669404126758780942) (lf 62129454243913) (lf 62129454243913)) (lf 3440955)) (node (node (lf 12550758539) (lf 963882476215304236) (lf 12550758539) (lf 12550758539)) (node (lf 101553901283135817486237712) (lf 9298240003512342544486) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7315693645) (lf 999902481301864468) (lf 7315693645) (lf 7315693645)) (lf 3359083)))) (node (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 97318524510375) (lf 1117010363385823276) (lf 97318524510375) (lf 97318524510375)) (node (lf 8855446076609906966672) (lf 1022401787338113038) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 909359) (lf 7231844335302459260950) (lf 909359) (lf 909359))) (node (node (lf 112159649513604) (lf 1135002772669693998) (lf 112159649513604) (lf 112159649513604)) (node (lf 11584825526706189451290) (lf 8855464071760653877294) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709622509721) (lf 15235153968) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072821) (lf 120957016932384) (lf 2072821) (lf 2072821))) (node (node (lf 5972893717) (lf 1135043453861691397) (lf 5972893717) (lf 5972893717)) (node (lf 118211393167559) (lf 963882476215369804) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709622460577) (lf 999883789067042828) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260685) (lf 127555966140476) (lf 3260685) (lf 3260685))) (node (node (lf 11476983971) (lf 138546787287068) (lf 11476983971) (lf 11476983971)) (node (lf 130306960629957) (lf 1135039055815114836) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789388489) (lf 122055320600590) (lf 132506789388489) (lf 132506789388489)) (lf 3490125))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 8781505959783715618958) (lf 1135033558256893996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544182333624451366932) (lf 1044959918052671508) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13577312605488242360368) (lf 104463671476246) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5435957263) (lf 1135009369739460666) (lf 5435957263) (lf 5435957263)) (node (lf 1548475) (lf 8855355991966666555450) (lf 1548475) (lf 1548475)) (node (lf 1558295504352788506) (lf 15235317828) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 66527500640313) (lf 990900780410650656) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 120409073868947) (lf 918829986595848220) (lf 120409073868947) (lf 120409073868947)) (node (lf 7047028805) (lf 9298140910026889052236) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076773038304280612) (lf 990895281510252556) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408159) (lf 1044956072983199812) (lf 3408159) (lf 3408159))) (node (node (lf 15503581351) (lf 1080987063388209180) (lf 15503581351) (lf 15503581351)) (node (lf 12322920480632667160590) (lf 8486511200076538052698) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 909411) (lf 990910674807488526) (lf 909411) (lf 909411)) (lf 3473751))) (node (node (node (lf 1253521) (lf 119855827861532) (lf 1253521) (lf 1253521)) (node (lf 16174686377) (lf 918829987132964910) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881943) (lf 936833391532834842) (lf 122610110881943) (lf 122610110881943)) (node (lf 958563) (lf 7010483408616565243930) (lf 958563) (lf 958563))) (node (node (lf 14027202705) (lf 136347495596039) (lf 14027202705) (lf 14027202705)) (node (lf 12685025441) (lf 8043744288718243676218) (lf 12685025441) (lf 12685025441)) (node (lf 139103322218701) (lf 15235481688) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072701) (lf 96768163708966) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477261) (lf 1008908577555300380) (lf 33537319477261) (lf 33537319477261)) (node (lf 5167996995) (lf 9150566958536455831630) (lf 5167996995) (lf 5167996995)) (node (lf 128108608413863) (lf 999880490666328078) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457327) (lf 122060556402776) (lf 3457327) (lf 3457327))) (node (node (lf 11879653541) (lf 1116988373152940076) (lf 11879653541) (lf 11879653541)) (node (lf 8781650092566125265038) (lf 9150612004428334268512) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1859787) (lf 84672327663636) (lf 1859787) (lf 1859787)) (lf 3490145))) (node (node (node (lf 10403045515) (lf 125353386082348) (lf 10403045515) (lf 10403045515)) (node (lf 12752044182) (lf 1116988373153251374) (lf 12752044182) (lf 12752044182)) (node (lf 9076798001593970114710) (lf 1044959918857977888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023635) (lf 7969930273233320935450) (lf 2023635) (lf 2023635))) (node (node (lf 10182981046451145187332) (lf 1035953265466703877) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 55531042086981) (lf 9150593969139103825978) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 5682263784414951669772) (lf 1843297) (lf 1843297)) (node (lf 25636487230) (lf 14899609648) (lf 25636487230) (lf 25636487230))) (node (node (lf 1288063580436119574) (lf 113255335444508) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 44535388921925) (lf 1080983764853276756) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454227497) (lf 990876589946519566) (lf 62129454227497) (lf 62129454227497)) (lf 3309885)) (node (node (lf 33538124898317) (lf 1117004865827602476) (lf 33538124898317) (lf 33538124898317)) (node (lf 132505178595533) (lf 1022398488668962828) (lf 132505178595533) (lf 132505178595533)) (node (lf 7315497005) (lf 990906277163565076) (lf 7315497005) (lf 7315497005)) (lf 3539307))))))
set_option maxRecDepth 524288 in
private def p33041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ee1b483a6a0f30f8c2b68650a0ef1b743fc82ae9edf1c5402a47f98dba179c0fa81f71edd1db63a488130ed91e8e2e583bb0ff220a43d147718faa1dc283ac55f0b6141ce309870ca0e3184c37c506f8c4e195a3fdc7fb0b9541461b99050a0db0c5c7a8506b8d5a1bf2834c43300511c163828826a0cf0f9c31e506586c23dea811c3610bf6408a156c6dd03e20b4c156500d83e217a2386c7df20c21f2437c870d0cba4032831c8350f91418625d84b90b8240ca82fc6dd03ee0504157505d80c6019c0cb505b864a3daa82cc61d0dfd415e1688f32a0ab02a46d547df906620dc3868705104a1f2c82a47098e121f7a7d1c6dd1f45415625d84b90b76198437050538d261b8280fc483089d12b62fe901e895312a403384ac88fb1aec23f447788fa19fc23b50518c4a17a21b8c37506e200a2827c6e10ec2413635586190df5155e2978556a09714cc31483250d6e15aa824c1dd03b2152a823c5330a6e0702822c19305c91fde38687f70b95351e0478d468fa31c243e850438bf6410682086e1104a1c343e488331f0541061b2861d0cba198437c903f883e12da81ec8290f9540ee043813f06ee00a2154c6dd05510dae1b7836b0051107e20f87caa07300940a250378ade155281ad01b107140ce33386f8a06314d429b8028a05f0b44158c6dd056140b635686f8a05720b43cec80b0f3940a626f860b0de9409e31d882710522012812cf7510051d762f990190c761d7441a8802a04720dc38287cb10661c3441286e10cc212da810c6130df5407e373901d904a1c3441986f88ec3400c419470b8e161d8280dc81b0fdd40660f38247042d3dfe7bf85ca8f7f1fc440587be9fff1c047ff8216a02f172c3e7880b0ff508462de85c90c7a08441dd5015884e1132809c5ef0dc1404637c900f90661c34806c8250dc1402e1b284b6a00f401c3e450099066401e41a87989f773eec3e550058f92400e41a88248ebf202c3af500183d60b2c10e87011fff1d7c405883a9ffb1ad4369428f851e01543b7871590021c527fdc68701e20a0a7fcc2ef0651089e023855b044e07027fbc42d09a13fd607686869fe71aec0884f6b8d723daa7f8c45708ba1a1a7f7c19b03523fb635082729d7b066c0d442f580920bd41b483269d6b3ad419a83331d6d3ad675e833b1d690f361e682f5064d08b611682a71fd7067c0fc4fe98c523f9e1b485e89fcb074c1444fe38286051415384cd0bd111b61b685e888cf11b423386869fc301241a6806a9fbf3b5c31b8eca813700cc04d479190421e427eecfdb09760a6c3e486630dd31c3441286e89fb71dcc3bd870d0e1220943e884b9097619842dd86e89fb30b2405481809faf0a7c7eac66f09793f4e36c86070d3a1bc27e8c2d505c93f3e1ab806a9f271b6c2778f929f9b0b345d98fcb9f521c02383c2ff0d2a023c29685410fce1c1c3abc7570f363e642e4838a9f93017c2554fc78f3e172c38487fc9f8b109c241844c9f8718b41f04fc1906a1dca7dfcb470a053ef641a87d69f771be420fc705106d106620c8063083d3db67b684d69f730f9428447758eea1dec3828709106e1f4437c85c109753e662ff8f989f6f0b2c30f81eb0dfe3ea414e4fb58c16138a7d9c4830a053ec629885489f4b1aec3434f8f8db60db426a4f838c3a0d9437c8667096d3e0636d8f8097670b3409b8b67856a07a414e4a3b827a0a82486c9cd1f062fd45b38bb317ee1a5c36c890d14761bc25a3cf750fad28ee7c78b0b0db21754154c2d1055124364e6818b1f062fd45b38bb317ee1a5c36c86f1139a24343058b4714763aac0478d4301aa0282379c6d90de53e3e15a8a3a97672ecc58582cd1f1e3ec27cfc6db085a13cc7c9c373099d3dce36d842d09e60dcc26b4bb397663e4c7b988250e1a20cc37f861f1f3d3dce7b98a3a9f273e440f88aa51476187c37f88330e1a20947b94f918dba0aa25d9c6dd1f492d9e5b382cd057e2c2a5b3c2b316ce1b6436d86dd17ee2f3c585813d1f412d9e7c98b0b16ce1c3441282c117ee0acc7c886e696cf20cc3e48f9316161bf437f86670d5a170430e861f17662d9c55281f105ae0ac409a84bf179e13cc7994fb19f5a27327d7c6fd0dfe19742db86e29f5b04dc7d0cfa10e1a2094372865d0cc61bf47d5c29b1f5320dc7d3c8290ee93e863b988331f3b0a6c33486fc9f273e743b987750ef61c3438287090fae1cfc41b87d11f253e66047820c9f271bf437f86670d461ab42e0861d17662d9c4e68137031612fc0bf8bcf020a10b427984790902141a7c1cf9317ee1b647cc8b0b1f423e0c7d2c2c7059e2a947d1c1f105513e0e3528f829f433e4c1608bf69f3f0b5c5524f9d9f3a0acc14e81e914753e7609b89cc9f370f942814f998d4a0b347c1c6fd10661c343eb8f829f271a947c988250e1a20cc37c86fd0c3e0b1c1668aa516163e5e0f88f958dba0afc1544f938d161b847c8c5fd14753e3e15c89cc9f1b1f243e5870d0e0a209441b8f8b8dc23e262db86f89f0f04f40f584b91f0b19bc1504f83972e2734244818b0a0d3e061b9842d09ad3dfe41487f89efb1a2c2fd86e29ef710a425b4f7985de0d1c34c830e9eef04f414e4f75906a20ca7b9c5fd0dce0aec4e64f718e1220f27b7c4d51edb10cc21a80289ed714cc31581bf0ad516b60f581e913bd16ae2d580690b59) (ReplayFast.packedGroup 6 0x1efe29787be90371054860481986c23f5a3aec2470eb9204e36d8f6c901700dc7f748098d5e420a400c61f20011c1e2ff87068fff0ae47d647a98a5e1ea23b9c15d0ee51ff629790d48fdb011c86647e58c2e406229ec52d0a7903e601680f88aa714bc2a941a3805e068a181c03106050c060188300860b00c4182409580560252048c02b0121024e0158092821300f408440fd805a03f20d7c03f035d03fe01680fe836300fc0d840fb805a03ea18dc04106350c76020831c8633010418c45558a5e15523aac8290ea91ec641487b08fc320a43f247b9906a1fb23cac8350f711e2e400878a8e3f200438f476590021d923c4c8010f291e0e40987888e4f204c39347438f061d0a3dbc7e10f6d1e7e3f0879e8e831f843a0473d8fc21cf23fdc80b0ff51fd640588088fcf206c40c47b390361eca3c7c81b0fcd1e063c0878e8fe71e043fa47c78f021f1a3d6c7810f591e5e3c087968fab1f543f9477f8faa1dfa3b3c7d50ecd1d463ea87508f0f208c3c3400f9042003a3a7c8210e9d172e3ff85ca8e331ff42e540558e32015238bc71700a91c4638880548e1f1c3c02a50378c2214bc81b5139859a04f414d866f053a172433485c30df61f2e41b88290f9612f229fc52d0a7d15062968540a247010c89142f98a6a0be2844c0432111436629990d8a2170ffc88551038c0a440a33dc6d90cf542a602490a8a1031b648404ff3808a3fca113c1db044d44de06b809aa09314c48244ff980923fe2814c6d9205144d630e902c9fef1b6c7fb43cd80920f3275ec1d91d7908b6042822ca26701e404d41c1808e0702195c04906550cbe024832e86530124194432780920c9a196c049065906a601b81a889a71b6c26944d18db6134226bc6db09ad133e36d84ce89ab1b6c26a409f8066027a081c035020502c602180b0816b010c05a456b8a6615aa088c045022102ce02180b2815b010c05640af808602ba04ec0330139028601980a08a9714c42a545698a6615a22b3c5330acd159629985648ac714cc2b1430d80720c32185c03906150c4601c8310861f00e4187431380720c4a155c6dd05550abe36e82ae8a9b14c42a646f78db21bda37ac6d90de91bc636c86f08ddf1b6437743c180860f022a4c6010a91421e36d9086a08f011c8234f7980723de2381c2b305d1003e381800e87f30cd41fc5131815a020404185e8a25f015407c87250e2144b62628146a257372c0b68e8ca2530cac29a82f70d0d3dc634380f51ee1449e2f081f703ea1a1c217c42f086200a2892ceab1e2a140478b4f718bc2177c04490308f5318642aa47018c3a0eec3808f710f510f0606983c12247020c057512183e20b5c11e423b8086011c11d50f78a6606fc87b511f8d32167436650a38d6618942998593214544760248476a23701ac7f0804307bd4466296852f17dd445e1ae83e5077544260869108a22b39ac0a88d34a18737cc0a78e6c8daf00841ba90c28dab1b5433986d6a227203c29542f986960d4417c480f894a203a888c14f02b63472887c12b0da1443631283dea21718941b483dca213128c23b4d539c0a056c6a94f278d6a16a43674e619b563c9c1da8f229b13362470f81771cc1441e7328e2702ee363a882c015002e0512881c62507fe195a847cf750fc5209e8478826a2031ba414e4833906a20cc82650ff8d2217d437150fd8a6643da3acc80b0eb143ee1b28f7aa1f3189420383dea1ef164c35890d8a1eb06ac1218216a1e737ac69681551cd143c631284070cad42862c986230ca5400e21584b89cbb1b8c692d00321411e9e40587a69a371dcc69281551cb91dce0a7815b1a351ba63748772a1df096c876c2d505cd43ae34d90e4a1d3177432b50e789e214a2872c035006e09d2863d0c700a9025e02a90c7012d438e31284070ca1438631381f105ae090286fc2d10501437631290db87fe194286cc6230ac9435e313825b0ca51fbe35a86ce8a9314c42a447a58fde206c3d245498d3216742a447e990161fa286ac6190aa51c4e409871300a90fe61fc87ab8f560152869c6910bea14b413a827303420acc29f90d18dc6433e3f3881b1055433611181c08e5f2084397480f894e01aa338c829101e19c2865c44b11911f0e3e1872590461c92864c0550122431e38d8710a18b1d240c850c386560f82860c4a7217f105c03548119036204433847bf8d5e11343df85528e37208c38d50bd8262036c03550bb808a011c14250b981ba01aa33dc6750cf61b3c2d386d1217242ec24e90b6a17712ac674850d19dd42e633a867b0da2129c85bcce9216b1b6c27247158932015438a87c48f571c4c40987aaa167034c035414983560a120a3c149003a051a858c26104be01aa857c4f1064a127c23b81290a5142b60f482b7053942ae7bd86930efb16ec37044bf853a1df425f50a9885a0bdc1934fbd831614223bec77d0f061f4a3e4cfbd0f911ef640d87bca14f037c0354fd782763f5a852c7830ef91fc640587f0a1470c942b150a190661dcc84fc6fb213b19a414c509b8fb2141a84ccfc11049425e31d82430471425609e84baa12704e425d5091a06217a2847c8290fb11e8641a87a0a11b1a44370508b8d56186437c508981a202ba843c5df0d0a1352842c1f1205d420e18b8552a0c31f7c83050818c061bc283fc08f05fe0e2a83ec3ff07b5)) (q (ReplayFast.packedGroup 6 0x2e72940c1bf050d49fe0778110a4fb199c2e084b6a4f7079c9035279907a20bc37f86fd0b6e49de32e86e0a4eb0acc372527185861bc2908c13d16a5081e35292368117022c1034b538fa61f44852883d24d1022e93192710a22137c5a982c50fa220f43e990a50f9a1ecc3e7879d096a051c9088fd324d2022a939c05f0205022e56c8965157e2c1421483610d2a17dc17f84450716022c0b08d1aa4e312d4271926f8c164932931d26324993ffe30f8ffea4c70b04928c5d50551488e31486b7064a158a8ffc6a524611dd627b82c105a21aec9284207840e498c91186670cde47fc589813d059a42543ba85c9054147fe908906096a72d4c27891ff244549b67d38a3aa4630b3c37e4207a462081a935c13d24d30b3437f925b8dfa170c33482a0a4870b3c9325231a4c6490c286851109e21f4c85287d124ae20f49188b13177244e416686ad05661bec30f925aa4631f4c8529230a4cf17d437052658c3e1bfa931d24324c3144492fc2d124bb0afc17252578d6a485a10dc3251ed62ab2103c7d3214a12d427c84fd0a1a144410d92571626247448d8b6f2272081c159925b9fa22ab292cd0591591495e3e990a5243e48c69189257057244e292bcad9245e2c4210dc6bb0fa220bc10d9257059e3e5c55652578e86487c7c3d2050dc9086e7c382d10fa220f43e7875f16de187437d86ab17ee437c0d581bf05ce2ab412180a904353e1e3e8883d105e1d0c7d74f778d261b923a1c2d105660b92129c69f0de1081e3e990a5249219b416481eb1eee1d0c3e787a70ebe0d941299207040e3e1a92ac6970da1494e3538810a4a30a0c17282e3021a493e06d8196a49b1a7c925c2c50de1492616481eb1475491e2de86e284a70b2412952458d421a1a129c1eb027a0d9431080a923fa3f641df9207030a08740648335038e094c08a876696a72d4c09e8ad921f62b22921c4b509c9490609c923f885212e291ec2ff0a8148ee8938f9096a712e425d842906ca2d4a91cc3710bd11c2e38585caa46f1b8491ac7610df948ce22087b18f6220da918c9d3133648be21491e8a45b127490f522b8d6e1a1a8efc62923bd48a63508fb08b8b171425b522780ee00a2912c5fd0dc1488e90884b8954b187c55252218d62485a7cbc2d31f2d487e35992169fb70ae47ed9138a43b1adc2b5521b890a113a90cc4850879485e34d86d0a42b3e3483052138d6e1592908c13d02722592907c7df0df93e1e3108f86a41b15b42b2520b873e17a2904c243240f02a43108218a40b1a2c3498b9ca4070c54229501f884e407a900c68b22bd47fe215842916ed47f61b280a90c420eea8fdc06100ca065a848c141027e0a9c84851f98b9212f28fbc05f084547ae1518146a22f187482c83e523d6445a8fac7250e2147ce304830ea3e31a4c8af900520c947be213843ca3db1ab424186fd168e141a3ffc2cd0ffd47ae0ba85088f57209c28343f78686075c3d583f6a3d31a943459010a11b17d484651e7810202d28f2c07b0135478e1888f42a3c310a48e6514386da450a0b2c73d02c9477e19283d6a3bb1a4c356848323b7474428351d98d0e0bcc18551d785a63e8a808cf8d096e16ec2e09010a39b1a4c8558f8d096e20dc8e651d59f521bf28e9c4870a0d47463ec87d70e0a3dd47c551cf9eea12dc8e6c5c10df1472e3e787e90a79472617f85f70d2a109c21e87b50f5e1fa43ca853d089a471e2b683150ac547163e884b8a38702a46d651c18ec21b8a8dfc62b0ac546f63db882ea3770bbc19351b982d6113a8dbc6e321320a6a880c137220145c626f9170a36b0d642b151b38ad6158c0ee85b4a36317d482051af82d638fa8d6cecb1d860ed46c951ab905e1b8218fc067085a3e0418f849b08ea11dc8d4c0ef1fe5469e21d8e08a34b0c541eb51a38d26457a8d0c18b1da9467e180878100a94676303869d0ddd466e41083daa333202436087b910291eee2418693084e113437087050f75465e30483091f6145ce3039172a32b0bfc89d519380fe02b28c8c705102d463e1e28f50a31b1a342b886c2a13742ac84d47678ece1c5a8c5c2cd1f9644e28c4c07f0169461e76b8ecf0d7e3a928c2c571203317dc80c513ba27641928c1c837207a41928c0cf6d1ed145fe80286e2a2fb17f4371517b83ae07243d4517985fe3d023e4c18b02721f22855d03d0e0a42aa8bbc69b04e545d6084872f0e1d45ce34e8fb0a2e3182c377516f80fe42228b6c07f015d45ae0778142a2d30ff41b483d6a2cb1abc41d91651071459e12c825500d545963f887bd0ffa11342b684810da941b6196906c8f9312e43e48506a2c714f48b0c43d0f6e1faa8afc5fb0dc1457630584dd0ddd44060f59100a2b712147b151598bf6451c8abd0050dc145561b984db099d440615c9100a2a7426414e515181a602ca8a7c7a70f9d453630586f0a29703740cb514988b612c28a3c42b228b0d8425b514389b2133a8a0cd9302e635c289fc6970d9d44f60f185aea27710f43d987cca2631a3c86ac4890d81433638b876704a543062b6853ca10713b421684cea0330bfc29e5001890e1b027f7c1eb05413f5e0b88ed49f5b03440594f8783ce1fea1ecc5db07b13db678586bf1ec520d6177832a9053121436043f980820fe204bc02b012d0846310821090470b247c34821808644c236bc0150dad) (ReplayFast.packedGroup 6 0x20b427887f50bde0c94911856d0c720f8c8ef92a506e14c7e30988251eea40b44a2931f27364e344a6539ba6f620929ccc3250d6e11d29c9d373129243044a985ef12824e4c9cc9041128d4e66860895326a2210c422842d086610d44a29135106e1c1437182b320be00a40fa82a8a72f132c83b5395928e47368e68942a7274dcc4a490c112a617bc98f894126a2403c8459135129a4e344a250c58e2643129c8c6b527014e3e2b68638a71b14cc958538b8af61b0298fd373129243044a9931f0c261be49a893898bde403a98fd37312921aac35286ad129a254498f8944a6e7184c9b986670d461aac35286ad129a25444a285332712254c4ed882520c63dd437f82c70d36210c42286dd2562449c21682b1128e04d425c53899086211436e8697224e4e1a9b9c6130df220ec41b883d0fea1c1438489db12a64dcc4a8869705821bc47e985eb0c16252c49f83ed0a0618e4240856d0ade1b34358894ca6e7184c37c88370e0a276c4a982c10d4a184c37c88390fce4dcc2bd8fd312954dce35290c112924d449b986c0a70f0b041544fe98a663fa298fc69712a61a644a585f5128619e4358849d270e11e423a810f263e3de48d3cf43234e3d8a9c3c4ed09e2251c8208940a70b43ec4a353838b261fba9c0c6dd0d0d4dfe2fe8922a6fb20e43f386c0a6f73dd4845537986e60f5a9bbc4ed22854dd68608952a6e712244a153718d760a0a3b1c0c3049e024438d8762a6df4d0c3605251a4a21bd2860c69f21814db63f38806a4971adc2b150c1a182253c301924aa6c316343118650a397127c29450c1a18225448b8893f26a217c41628fd30de6252c26d857b1286251c17f842906c2472a9afc6bf0879447e95c86faa18345c449f894326ba136c4a3842906c24d8437890c105f60bfc4a585491f6212dc4a7858f0f9e17c44a6852f0c221fec160934f127943068b8893f218217fc49150c1a6ba136c4a3894322e224fc9af894f06c210a49a884b722761f3c24087e90d6a4d4488f86cd2182252a9afd171127e4d7426d894706c2250c214935126ce4d7c4a584b722761f44240883d0d6a1b342c7936ba11625329afc42926a214f42b6856f129a1ac49af86cca6cf0d842149366a6c345c449f935d09b6251c1b0894308524d442f586070c06252c4a782ff26c21ac44a6856f2397472c25b53698fd21f3a9b0c94322e224fc9b0935ca6cf1f8c83184b6a6cb14f41c293638f3e1faa9b0c60712960bfc26d894708524d4490b935f890244ea9aec2c50de54d6e1a98312a6b3163c3695353862e44d441d87a707714d469a8894b0d2a250a9a8d35112a6181c9a953578c2617c49aac3ed0c714d4e9a8924d12a54d463498942a69f07a4491534d8ada4d2e121863aa6931ae4343532f8c261a942bd932f0df541ee1fe907aa68f20ec3f4853f034209c299ed33d10751f863f08804a59b4b3441c53458af614f29a1c7e1102d4d067ba86fa9ffb15b47fe533f8ade14f299ec7f50c75276e2f790530dce250c15d89daa677041414153398d6a0a0a99bcb470df14cd681286f8a66715447b35331825e12aa91dc6dd24754cbe8128638a65b24345f15329a65204ac088932b88b24c9a875c5a921d601aa994c0f1264f1b2c3648686a64b3fd498a529d86560c9c17a929ca64703c4343532180ee033404d531f824e040a98ec1ef037618ac11c531b82863e5c056531981ca03f21d8c5cd0bb60eaa1d4c3b10ba60ea298bc0f905121dc43955315825a040a7f3c30f061618247f341af8e9e06bc10780aca43b12a42598065243a16ca989c5d50bce0eb2988c023003e050a987c3570846192432185e8a61b18042d8530b8a32195a1efc6a10a990f661ec83dea61314047b1530786021e04390530581be108a981c39b08450cb61a6832ca60317342ed83ac9ed318dc7b452ff80d2018421052fd8ade0c0a813c5ef204d4bee19c8712a5f31ae431581bf0ac94bde1c8839d0bd14bd631486b90ac94bce07280faa5e309b47fa52ef8a8e16d2976c0eb02054bae2a3830ea5d31aec23c52e781ce055407d52e5878611bc19352e380f20272970c08502894b7e17788350b1e0c3a96ec077019a02ba84fcf751f82427a96dc67d05094b663fd87791076427a96bc6fb25ab3ea414c52d381b20272813d0270dc14b461b8929ca59f1ad4140400d9ede015439987970212003418c52cd8fce1b0a965c42b084e2e0a964c5b70df54b1e05e80bb1d2d4b1606480bf1b094b0e0e381b0a5831ae42b552bf8682335295ec6ab209a40d43fe52bb83d6086241ac34710694ae63f38838a56f1a4482752b5968e1422959c31508a94ac636e8fa4a55f04c42558063032d4ab63b086e681170afc04584c5252d4aae2138440a553035405052a7819e02ca952c629037a15aa94ec6290bd1498603c81448eeb01fc0a24743819a0282045d2610eea022c16884e50a1a14443a188251eea4a745d286ad24622a448458bcf25471ae4950c1bf05014a7e30f86faa53b13c435d8b5d253a2a448458bcf037e437a94ec61d059e1bfa6c3c1771b0d4a6e16092968e872f5c3a1925717aa4a6634586e4a52f0b44155529585764a4e349917ca523120c283528f8bee48f2946c71f0e514a2e1b0838aa50f3dbc94352898d4a1bf2943c7c509294a169418b7709122eda941c4870906))) (q (q (ReplayFast.packedGroup 6 0x12ca9f2c10304e54f8e06580bd18494f861a8830ea7bf09cc14193dd824e03a408153db8ede0a3261bc39b013930be61b815d02a630ba61bcc37029e31729ecc0c10192304a9ebc3a106214f3e0ae93cea7ab005402b809ca7a733542808cdca7a301dc05853cf82be2ffa66dccd30a02336a9e6cc3d0a0230ea9bfd37f19e14cbe2f6932ea6ff14c4299937ea77f2e4c2b78b98a6ff4dfc9df93cb8aea15ec4e253c9a7922f6c2bd8be2a79315c42ba8bdc9893010401e8c48a78f19f434285330a6a11ec23c83c306514f166788cdf0d7e32b29e1c3590b614efe2988533139a15c44e351f9a3f20a7a8b1c5f705fe458a9d9ccbf0876337a9d7c3c925b94ea62988535061d1f563ea8716a72b337c66b850119014e161cb834f061942ee33e90baa6cb00d49b2537f8a6214cc9b5c9c913a615bc4e753038a6214cc02e805b0b5d331e06c93028ecf1d9c1274c4f998e336c2258c4ea6cb03ac03c9030a68b14c4299933780ce01942d7531f86ca12ea8e6c0df084141a634e86f69b2b184c35286fa920f0d34834426d807a09b46b848df8e2e1dc47f242f78b9a175411e426d808236e417b8da10d361a848948dc311be0d341a38dcb04da36ca46fc6a10d3600fc6cb80411b721e2c6d990691b9609b635f890711be365421d826d1ac144a6095846320eb0d2c257506983ba41d2483c6bf0a76241a3c5c2ef061d11ce3c587c485ef00fc6cb80411b7230b417b812b08c60d2c257804504fa1b3c2af912888d70dcc1ee42f7808236e46168c2b05ee11ac239868685ef370c01f8d97008236e417b855f0ac2372c13b81bf1b5a368435f82cf11350bde01f8d97008236e46168c2b05ee09dc13e8ffb02210bde033832b05ee09f434345618abe15843664ff39fe61a1a82fc6b905053e460fa8f90929715340f08fb090871a349a247bb89121a9499b85068f1b3644714817d1d611dfe06791928643193432385e8857b0afc19089450d5a4ebc4a9894323c2251c8e68843108a417c15e9077027e0aa42f381f520d2133a15ec321128a1ab49d78953128647844a391cd26a20af426c893f129617ec4a89237090a0b1c7b1851b05c90af619089450d5a4ebc4a9935123a2250c8f08947239a0a4c4a484eb23ba3ecc241837d06da0f8c15e877f226a1be44a085b70c1e1eec1eb477f8642251435688390f7a05cc80f42bd884e1ab437e9237107220dc2fa85fd0f661ef4382843d089a1b9419d82ed06060af43bf878ca4e31a7c840511b86da1364269510d856243062f381f503ee204a4a5c321128a473498f894f108621144a584a5094e42c4860865b0b5201ac0ca894ca1834c7c4a791cd064225144a584a5108a210c25390b10a3e253616882e692974ecc860895326a2210c42290af082e1054203894b12821b540c9856d0b26193c174894d0566186c404939f0dc542be2948193032a252c2d386d4929701ac2d486d48cb30bfc9b243218642252498f894f129625042038625275e254c8e688430dba19649b5893f1f0217ec938894d215e488c19285950b2e4434067911aa6d71894302910b220603446768820a4e34ebc4a9935124753e0627485268cb30c844a4931f129e252c4a084070c4a47347c083730282477c1ee831f015a034403080cf21e219649b585290c021b2c2d8501d83ca0aa24a5c94b129a1aac9d78953203a251c933d1e1128540769d7895312962534355901d064225248e69351228624fc2fd923ba7361b8280ec425085a4e524a5c32112924ebc4a9931f129e407421689472086410449f85eb0bea103c9b0894aa03b1adc29986dd0d0e18749d7895326a21a8434d894b12a2499c352901ca1ab0da41ff91dea1530db42674321a75e254c98f894f0dba43544a886b30d36250c9bf882520c63dd4845894d0a66188c85185930ac61a1c4a0832121524e1286ad3af12a64ea43529351102e20dc37c908b0c3a25344a09223128615b486a51cda63e253c8e68945277e25449e1923b12a6180c938523ba47620dc9d4c70527514dfe9bf9052a47747344a293bf12a24f0c3528843108a422c37e894d058e1adc15f923aa7871a9434f86a112a6250c4a585f523c2251c279894120a64f0630e901ca77f1b744228843239a251434d86b3224e1a6c15f921f055e128c9768272a77b188c2c9865084a70b0c12953bb902a1b12808c6ad085640429dccf7712854ed69da86d5094a129c9dbd0b10cb7196c2e68658a76b144c36a53b3a1824dfc4a952038c0a103c32851cda40647342778941276344d441b870521824ea44a948098a5e20228e6d2032182254c4a3842b0d5a4732901d31f129e112427d86250d5a25249d78953275220947ba86f90dfa422c2db82c7129a1ae490189510b26250c2b187bb862a1eea9d7d31f275b253c9d5c60324994ea69a892251245480e24386ad26a21be484585b7129a1ae49d4882b0f7a1f9c360856d0506158c0829202a753414c4a153a7825204429d2c4c109961fe415853a38dc24644360536da6da18e29d0c31507c60f5a8ccc6150a5e15d48cc539f8f7220929cec4191eb94e4e2408478a71b10b423a5373a03a1b8a9b5c4ef108621142168f81027e40c4958531fa6e6252486089530bde4d4437088251eea4dac3099373129243044a988251eea40b44a2931f0cfe211442184312726) (ReplayFast.packedGroup 6 0x541e11c908904815416a7082b0aa07252c2d98fb0aa0312bc095827ea09341240e054ff838209faa7ec5f3041510de0108436a3331a3c8cc4433a10a05042198281037200a240cc6050c4a0da488583d726421e2c1d545cb86c2172c3fd90a50f9e206281fd02d085640faa7dc69f253653849f254f980f2027a9f2d3e501d609ca9f2c271035201949f250f58c46195487a90d8a9ef19cc13842018fd21fd429f82010c754d363158239269a1592a7ac2430cb553c61bc8028849710cc1bb84ce84934cf46ca8249049620eca78875f007e00ec10e54f39f4e0a82a78cd9510761fa442188390fce4cf42bd86a529d61b040928cff0ede3f92a77c13920c153b631284ef07b91c2e1b2870b240d53ae2bd94e9a59a3652a73c68d0d222e8299ec6130bda36542bd933ca9cb2b644cd813b16fd425e31592f9037e15b484b44bf827a1bfc37e85c30b82199c25f54e39ed64be41a68326a907187c05494830df54dde2169376a9c3007c0118144a9bf187c0f582cb0ff61de43e78fd50541537695c8d94a9b7470437d50bf882a42fa9f9c57b27e548761ac921ca1d7169c87552d18a664b42848c6dd2121000619b8000a62f047498b51278dba449a239c33708e547be34991eea8ab411ca2a4f4b8d4a3d2a9a9c61d26a54e5e2609396a27710a489d51958d2a46523aec6170eb9202e0ec880aa977078ca5d50b9808a42e2a6cc11d282d49162989244812b02fc04a547d86ee51f29ffc0d127fd4b7e1a992dea31b1a9c8c6431f89de0c7aa6bc351095d53561e49150a86304c4a185435824e50d2a11c51328454bbe0f092ee908717b442148098c3620229b0c60126c14b961a492e4a54b1ae495254d383be06a2963c0bf258d4b1606592c4a2f71aac8bd515589de45523d4c6ab0f511ff635587fc8fdb076c3f654bf8d6a437a49ec2bd1279033606694bea9a304b497640b181a202c2136c03b04d91e2e1a3878aa7a303349e854cf86a24ea28ddc34723753fe61a38ff89d7b00dc75e4d9f82e2367a3e1c11f0f85533609d84baa997511c2b154c98bd6283c2fe924d1719531e20f86faa5af16dc2de92d6a98b167434c87ee877f02a431082cf0df620ec3af87a7043a17241df54c386b212ca239c11905da112c1828473092951be185946f061d530606c80a0a97f01dc96e94bd8c5a02b2399d16d001b18b48c940038d6e15a2000c0410896003400180010e6548a691481a8a977192c13154b981a60f248b654b78ba60f723c1c62d07b50c06a298102800f00c43c18713000e0c02a5ac0d7226552ce0689192a9631c6ca3854af81b20e6c97154ad8352009c97554ab85e20c2aa54c6b308fd3f3e0f18fcea94f021c04285e8a94b037c0f1864f04c5528e06e8422a94318941b4949f8c0a17a285cc1292171527630283692216526e110949981a22082a4bc35d0709525634b9170847f0d241944237847e177411b54938d3e1bca834c60720d1524641f86fea91f134c26a842d09f552362c986d4a90b04a4a428111086a133aa45c2b712bd47ce8f983aca9130b441415483a906060299fc5ed267d521e067916ca90b04a4a05927f09a9520e3a0883ca90319fc141547f825a040c97680ed09a951f601080250866050c26a547b81aa44ca8ccc6af090a46627a9c67f0cf21b427a5c68b26e537066e08f53076a3d2aa3cc09b075151de7ba91348f7f0c5c2b887bea5e7044c97947c588de044224bcf6f0f8a125a17ac3d9106a511c17a862907b951d60798686a8e301bca3854738d7a12caa38c0b9012551be304854a8e671ccc084546d80620cec7b7546b80824312a34c349078a0c9aa33c3d325b951963cb8054a8c7131427154618a22517e26284f6986f036461b545d869604c422d85150955431e0aa8071018a431ca2146498c9216d2a2dc51b28b304c425954578d7216c2a2ac02326920702a29c01d0135514626284e4a8830554a20544f86a60c3aa26c34d0655512e06a809ca893035404d544785de0d1c185544586a212aaa21c0c50706024aa20c071012550fe2ce86010ca550f69918110a87709ec343543986960c9aa1bc747032150d60748110a86707847f0543186aa147c258542f81d6501a97dc04125f5004e009801700d50046008801500d550aea1581029feb3fd4081542d80be018c259542b8d363fd2a14c409101d509e03d807d0bd1509622f941ea8470d54095845f09554bae1a992eaa7db00b49f65421805a047c1a093ec812b01bc1c18094a83f04ac93f541d80660354035541b86660bb418c83010f271e1c3c954198c02438a110c221045617a2a0bc0e701f1505603280670abe16ca977c35325dd504e2888196a82304ac22f8110a81f1c5ca06c77105111f0e07d87c30925502e23480f1022150261e79122a80f04bc081540587a60c9a7e4c0631f91500e0e0801f01591e261e9916c80071e247b78003063102c60408221016150061a383d323753f3e06f8fcea7ff08940e0801f016133fe018833d1edd1dce3b98cff02a6340a62ecc5d02be054c6014c5188963142145c12105154ff603f9030a7f7318c2808c60a7f3140465353f7817630929facc31023e31e29f9c575171d4fc608e80f8a7df048c08d8c3ca7db3dbc39480faa7d7033403b80ac98bb31740a88c0ca7d3007408153db9ede1afc9ed53e7825e)) (q (ReplayFast.packedGroup 6 0x10e62bd852d0d4a1a3c41d88390fd21f9c21c8810ac27180c37a56119d7a09faae4d49907b556be2c686528c4318841ae87f6a5930adcaf992929537096c11b4a2394461a944e192c9058e0b4416a8a9b16014b2651182ab16020b34ad74a9b9536187c96486faab5f288c1558b0113861a9437e92c9906e3e9c5d98a329447288c1688a230d4a0b1c16a95c9104a56bc964895eab5f1a3cad755c99eea3f0437d85c30c3e2524ae48a50abc317f430f8f4aab5f580cad752c9a52a27a27cac82b0f6611027c8d2c90dc1288e51182abac1a0afc7cb8f950ce61ae47c882ab27ca1754139904929e34f7413f4a2394461a943479611059a0b3c5708a51084e1214a7895e0ac231a9434792352bc31b842fe89e90dc217f4ad7c6e5057224c2a78c82b104a1ef47ba95e0a48b092ca7884ce94471aecb068a23085a1b6c34796110d761a94922828115f256bc0d585f5105a1fc4a85923715f60b3c9518a50ac231aec511842d0db64914352868f059a48dc37e85bd0bea20dc4dd8fa72b930ae409b829cab03187437c550b8ae21ea25dfc1d7262d288ea8582d109ca48bc51145578c32155a546d295104a418c9204a23935e288c94a88251eea3cc41678a8d2546422c5df550bab020b1c16a95c92baa542aac0c4e52b92051caea89af059a5602a85ca8d0d4a187c37d88370e0a580c511477da07a1c143be950aac1f17f491b560d857e202e141828127ba202aac6c0652b192f6e2bd8bdaac17074c46f5609827648fab03c2b90dc958163548485084e1ef43f3844d238e20a2b01c2b725254016802923eac03039c98b53ff83b64ffaaffc0cf015d57f60ed8262abf73c5c78f86bf1e0548f62fb923cabf311043db875aabef027ca7c807d09a957d630186eeabe7426485655f180c60c2aaf7c4eb1f3d57b636d842d0d761a7c3435393820a4e4a91ec2ff0d1e1e3c3d9923d2032068435f826f01ee111aaf5c66f0531532e8c186fc8347188c0d14fbb9f7641923a6cd95211e556a132c58d2445068e2c694cb1f61003e1338265001e1d340d155e9827a2d4c25c55e7a6b60c4c1a78650abcb381c7b0843b1e81578e744814f1c0d1bde26e86f68b8b204481e85c4abc3422c2268afb062a3daaaefcf751b29577635c90d8ab3b0ffcace95b8abb73b3c729816b1d0957660ec81c0abaf184c2f794daa6834d04412500b883e402aaeac13d2ba72d4c91f55d18272573e20f923eab9b04f45a9956ea01b189c80655cb9e2e3c4421d8df8ab932bb49178b00a93b527488155c781de0a12ae2c141027e40c2ae1d4a72acd57067698e0702b63552adfd15721f556f634f915c829304140a442a5854a17a2addc58d0ca956e630283ff2a753abe6d48e3b02e23abaadbc3ff2b6b0da41d555b3869e0c4aad8c13d2a4d56be580908d15f1569e24295a6aa73529ca9c4d1782c2345aad6c7f12aed553ea6183592a9d3f1e7e39496ab57181c2a6516189121a3caad857b22c21fa4333881d0d8156a67f884a8a2c31a3c17f91612ab546562149194aa8b109caa255a7862e113290dc427243540eea8381b920755696207860509b2568e1b683acab43043c21880f4a6bf406417f935ea4a7163497c452f8a5e494aacfc4851052561c21e51278d76449aaced32107b5566ea13809eab3301842d85597a88e3ec2acac5df0d0d564e30483acab23171c3368298a69b0dcc26941bb83764d32ac7c6090755563608882828e270d0c389558b85fe525aac4c62d07b9561e2b682fb1f6156163588562ab0705dc6e244398d8210e44215581826e39daabfc14f088155f602380490ad554c63089530aaf704d4842557983360702abbc6110aea1a9c2aa5575805a00c422255738aea1a9c3615571949229349118a54aadf04f4a99475d83561d72ab6c6150c7555ae1b984ef09a555a61f39496aacf51d40a1463385fe1a5429683610be21fa43ce87fb203218cc1c255658d3609c2ab1c6a70aa5186e297861b0ff5202e405826eaac310b4343555f89da4e32414c68f105154563479514a433109c90c554b8c2a552aaaec62d06e617a2aadc2ff1085556618783a8aaaf04eca9355558d7206fc14251f9a0c63f048fc55538c5a0f5a414c6a910515546033954f80ca16d2aa6c5ed0af618e2aa5c3e70c71552642187e18fc218e2906c4851771085e3af87f5042e18ec0d5920caa8f06ac1405545890a1102aa1c13713ad55060828284aa7b0d441855017827a0d8480b552f86d254ba21bc4370299152e09b813d13710e061c0863c87bf0f7ca9e854aaa7f00840128142a4371aa490d437f86fe1112a9ec353061554ee1b483acaa7351d40a6446d8c0a11b2a9bc08f0bfe082a80bd0172a4d54d66fa8d3f02b63a9a750c5ff0ff538d60b08ea69b3f3a846cf8e34aa6710a41b284bca0cf185483355318aea18eaa97c3fd07b954b686082aeaa572fc42b88bf6874715ec5fc439387260e8c2f455298fea18f2a93c42906c212f2a92d4270139548e9bb8144aa43035c050551f8b9a176c1d342f185e20c42a8ec6170c75546e3588564a073008481c5519a84e44daa8bc0550f5a0fd2a8ac6a9090a1b12a89c049064600a28dac4af20ea46d2a88c0d92265543e11c82370c5a45b28cdc5dd0bc2179c8cd550d82560442940c6b92501542e21484bcaa13511c7d8834d2a05) (q (ReplayFast.packedGroup 6 0xbfc2a48b02ad5f0f947d956ad8d5a41c2413c3eb0bde140c41386e0ad531ad436856a78d4a1be2b52c693244a27b2b3ac6ff215620da985c761234544ee34787b30fce10f49c586c105f659d4581494b95ae127458686a512962af49bb84df15e24784587494b893a2c34b5485190a362b5c24d849f0902252c57884db2d4d252e352868f090222cc45a84292c3629548f491952276189c5878b0305f6180c34e894b2d4a4c2ab54c49d161a2b5c28c851b0a1a126c24f84812d522af4b5384db15e2051c4b196ab82723a2ab54cb0b0d1e4ddc26f8af112c62c3c2f786e1104a418ca7756a78d4a1a3c45988b5161e468c41588250fce3dd4360856d276e2c2c6ca82c7059e0b9c8b38a54ad4b097403556a38272258a8aac42d22a95a8634b86eead3f3bec6f7843b1de95a7675d8ecf087637aa07ec11f01ce03f23abc08f0bfe1d5ab48c6052d2112fe16684beac4314c4b10500d8dba4032b03c6932c0d38d60ad8e34aa0b07d4a82555d8db65572236c6db08d953b620394ecab771804add569b8d5a5942915c6db24554a3e34a928e8aaf1aac2ab55b78c0a56da80cc6952031539e34a94e6a4ab1ad492a56999fc201ac02183d8a68f1a349a3569780c216d2b4ac5f72d01354e6a98ed0ad27008c0fc534f83d64d3aafcc36d0c161374afc5691881e195a2e3c7cd0fa6204485285c7053d5a3e1ff83d6acfb019cb3e568d8152371ab45c1371d095a260ef82e8ad0f1a7c8b856858c161bd29aec69f26b95a0617f9680a68715c43dc934322615a0e276842d06e63e7c9cc851923bd1bd616286f49f8f0d747e3568187ca525ab3fc7f52cf159f602f841ca6db18442ba936cacf71f6428156538ada594ab3cc61507d618e283cc489105620bc3f38709226241e4281567785f659d62b69172a6db4db4898567383d60a62833c5f120cd553630a83eb2a99595e35b9656861b0bbc18656718c4a0f6ab37c3ed0be218f2b36c6130c7159ae2f88a009447187451153558c264d52addc6232b753e4640b88150e0a3dd47c852398c4a48e2b34c7970635599e29685f72cc159961b9966389de135ab30c61f03d61feab2fc1e90be61fea9c5c68d271559763468200acb718743dd5183a3061bea805d00b2ca1565e3119596a27313c429044bfa2723ea425f564ba14a20fc3bd87d108561bec2e084bca3eb103cb2540fda3ea03f2b2cc60321e1595e192847ea1b7189430290daacab0fac28156538c06435ab28c61d0df5593e1b984071ee652cca7656478c3e591ab26c5d30bb6194a0b2c1650ef5592e302906eac93056469656478c3a29cab22c40f0cb5590e3118566a4f7091c93d43078c120dac1838028ac831ec4aa24307860e0e9aac3c68f2b0d454e0f382472a6d1df615c9607026e454a14bc7050efa0a5c372563f89d6133ab1ec4290b7158ee162869f1f6b49347da86f2a45714cc915524b8c56492aafcd5f90ddd58e68c48dc7098a3722b1bc6230d6e16342b153418ec24232570c625293919c63118ae08b7319c42dc85bf26821b82b1ac68f05fe210aaa4c57b2a9108062bd8200ac67188cb025513aa2615aab18c1392b9e1be2aa2c68f2a8956660319598ac57017c13155978c021634acb5617827612e2915c42d245557e633c84ceab5f10e46ca5597ab2e159a9efc35d0c72471c1dc41a38c061a740d1536fa2be1d8489a4ea1885a135c7508ff6837707bc0dd51859f960a82750c36d09d52b8630095ae8c4307ac31048438af64dbc4214a2386ba3a823dcc68f230919c63388811106e20ac7c846f78dee10a43dc95f914460b1c16a82d12c562942511c2ab27be1ee457086f70f72288c34f82c5210209cc57e80f70c26585ab17c5750aa54f7e51186bb27bd58b63529070a7bf1a7c16293deac57187c09c86a52c3e1bea816d003083e40b2afcc7b9206f0aac4af47198bf21c625d5c25b2205171637c88390b8a20da57cc12d032d20661ff88188f73575437bc6f70d4a57e457c857b0bda288c347869f058a09cc138934727ba06846ca853f058e1f8c3f493df04fe1ee440e86b9035620a481b8baaac5313747cf5627859e24f2b12c2cd17663ea46ca55f994462be429c95f8ac470b346ca56218a6616ac67855f98d761a7c162827304e24f74acfcebd0509561e213959ea89701e4a2551d58fce1ecc34784472b0e1b0257cd1d52bf22be28eaca230d3e0b14139827127ba57e44dd8a2d1d7a0a1435191d4abf3288c5d6c2c51fa52d061658d948def2eb4afc86f714464eac5ee46f7944658844df8a2f056a1a7c162827103421c1c5a0860b0ded58869d58a229f5718747d554f5811e0bfc2fc87e90f3a1d6480c838d2a6e15b41f194f4ac33188c35c9604abf3288c9d58bc0a0df096c8374bad94460b145d65271890a109c34787b30fce49c422155ed829e380a938d5871051475616691d517652eb65d6927115f30aac57c527194461a748408bdd95fa0aae16882aa977b10b49584bad94462ef4b0c84dd175a49c45ee4bad94461a748408bad16813fb6a5381429f5704dc1668fab0df52eb6511869d210226fc298868f1fda57b41388a2f01ee2eb40d082b503d2109c24295f91f31587e20f84b8ac3b20f4918561b8c3e3eeab0cd0692c262f725decbc1177a1a74840561788521a3c24292332059585640887cd096d) (ReplayFast.packedGroup 6 0x2f1a2dac34d03c216d286ec82b0dc134962f7905297e30db426b4bc78ce64a82582d28122523daa325c64b0bd12c0e30f81eb05960ae469296068aaf010401f8556953b1b842f78b0494cb00b401884468b730b44b064297852e0b4414b86732c190a5e532850b0d420a5c58186a50c3e0b2c37d88370e0a581c4e2429794ca142c3508689052e0b3c54e429794ca07ac35382970a161a8434486790596413441c88370f7a1f9c38291a32c0e580c8bc86f7091244c48298f77172e17ac15990dc852f299428586a1052e2f1c57782cb209a20dc4d887052c0d0a5e28586a117e21a24350850b14ca0a5c165914e852f10a458186a50c3e0b2c2dc82970df543768c889fb0ada261c86e89c6a323187c35286fb10761d7cb2d818724120ba28bcc6a712ea4ddc8a189a509de109c242844d062e261a8a7c6a72c7a413414bc297106d2fc69178aee9723141c28181210192503a536d1912345299653282d514d92a1626c8f8e94db299428586a114da2a147cb868916062a7682785fd13d52a1628586a1150a20dc38296032c0e24ca542c6a50d12413437d85c30efa2712536ca6514da142c1668f97129529b65328bf10dee29b47cb86a50a161a843448673050206ac5c882cd2b022c1441b91f50e0a468c55d4a6d94ca1a8453682cd1f2e2b12536ca650a162fc437b86a10d1219e43398a6d059a2a74277837309ae3e5c1408283035603bc5c88143150a2c1254ecf9715dd2a1603f94ec94db1a948f0850a94cb1a8433c850b17e21bdc54e86a523c2422c5478839106e1ef438291a314ca450c9bb84ef150a29b421395a697e31a845f88a9d0a161a84344908b106e1c1491289dc97e32fc4344850b09122e5c3508f97229e2c143ff89c6a29f142c16a90af04b6142c0c382e105664e6c7bb4bf18a161a8485781870d4a1a2416a8f9716062fc4486825b05c249d4352913b904a3dd45f9c2cd0df92fc63448bab8bde1b844128f7520e12e5e35385ef0aea4e8a5c8c5ef2aee4e7c3704aa3a29e47f2306cf9f103213aa285c6a10d361a7c5f98b950c1a1bdc2858aa30c3e2e443dd450b8d421a6c34f8bf30d4a2e5430686f7091219cc7cb8b09059a1bf441c883d0fce1c243a091310ada4be45f7857517e2189c12d82d5050604145c8850b03060f8c05182f70ca92e460c589ca889f19cc3de933b089d183634f86a105562c245ca860d2baa2f32306c60d0cf22e44277837309ae1a8434d82ab0ce62e5c203862529da0f5ca59807f0cb6050c48395c6972f1a8434f869b17e60aac58489cb17e2589451c460d8cf22e44277914306e6135c350869f055619dc33a86730c5a0b5414180ef028601fca5394ed0c192e4634f86a116ca1a6c5f986a505562c244e5861d1f9a28e20c2c0a9100205240c24b0da98e400a585c2ab16292bee35292cd2c592bc6065960a95cb2e445ce8571172d2b5e9f993be958f2e7c5d0857b17292af62ba856f17e5295658491951585258e41287d59eea48c20fec1fd0715162e3ea858a8fb7252c58793ab12c62c2c30987db15f6252c5878ad714aa2af45638af106c23eec81f86a515ca2c3424e9254958f2c2c52a8abd0fb62bec4a58b0f15ae136ca3e919d16060c448bc4a558c261f6c57d894b161e2b5ca4a8b0d0d4a58b4b18883915e24ddc5728427090a44ea3edc7db158e2c2a3edc94b161e295434b87db0c1613fc8ae86f115e2051c4b1813903163a2c73484f905be440a563c94b161e295434b87db12c62b1c838866724aa457424087c915e12b1e4b1818b0fb6252c5878ad7106e20f481e870924824a442848af115ca0fac26e8f9f158d295656b8b0d14aa2c2c30996b50f7529563ed8ad712c6062c3dd965b0c3e2b1c5d58a548fb75ad43ed516bac5a27b61f68fbe8fb72af44a58b0f15ae45ac56b894b161e141c3ee87db0fae1fa43fa87e71eea490c52a89ed161a1a3c352962d0d82594c58549ed92962c3c56b86970fde15b44f690190bfe2c0ca62935516154ba68329369251d46960a396aaa2d7120424492551619252e4a58ad711662bec8578b0d2d4a20bc38485070902495a857c69309121a948ed494b91665ad457d48b392c6252c5728ad70d5a478457888b309de2b1c89a88370e0a4a544f648b391662af44a58ae515ae1ab48f08af120f313647b2494b91662af49bb8af115ae42ac41b924314aa47d458585ef0c265a8c38648b395ae468c41290631166419457848b580fe45aa459d07911662b5c8d188251eea22d4563831f06fa3e7c7b9953f0616252c276842d15ae469c9ee92e8916b5604352922d161922ce56b91a3104a3dd457288b3226a2b1a459cae520f22b5c8d188251eea13bc45986ad20e22c2c2038f5c916741e42778ae515ae468c4128f75116622d41f191a50902121458690af2d5a2c2a8d2c3e320f213bc1b98ad715ca109c8d188251eea20ac3de86ad0df2113430791a4abdf0d2c195507995ae468c417870910561ecc3498afb2bde2b9421396af1f66120c21e8ac707da0bfc5858b030c4a5ac43008b0d0d5241e2af7cafb15ae468c41787090dbe57bcb5ac18b12c506e60dc81ef047157be57d95ef1f722b1aaf7c37d2bdd483e03f8142a3571acc36951578bf6199c32e9157228941863ef9061241e1bfc3e8865d0b6e46aab59c4b50272051c74456b185f6))))) (q (q (q (ReplayFast.packedGroup 6 0x10a42fb82ff0a5a4ba483291950f9e1f343f4879d0ff61ecc80c838b070a186422281d10686031408f858a85e31a7c34d8a4503d22c540f38f97155d084633982d51015079634d867303ca08442dc8ada8423084434d81e5173a184c14b869f174217d4344899d04d70ae409b94db0cd246da108c69b03ca0b34167902b14fd079634d869f0afe19cc5c9869b05e21a7c2bf8beb04d6184c14b81e516a20fb41088b71059a1bfc41d883d0fd21c2480c850321a2120c5dd41e58d360bc434f857f17d60794135836d13ae0b34309869b0d3e1bfc41e87090e1a062c8f6850917760fac2798b708e1b19e426b81350dfe20f438487410d361a7c33c8673031647b40bf850727262eea2bfc297211a09ac30988251eea1bfc33982cd0b721156845869b0fb6490c8a78a5883cb09ac30982970bda079434d869f17b2414c4128f7508aa1bfa178c1e50d360bc434f8bd904d6184c14b857f26821bfa2bfc69f03ca1a6c1788bd9052e4d0422ac1e50d36422c5e89243059a2a4c8fe8af485e309ac30982970bda1a6c344857f08aa1c3454e8ad521fe4dcc41286ab1eea1bfc16382f116921a6c92182cd14d247f448642f1852e1a8434d867309b24ddc5da924325420bc256ac2970afe2a74386869b15aa0aec4ff9377143d2b564d5937712f52a762f682ff15aa468a178ca8926ee13b48418a6905e20bfc79e490d95d24ddc560470d8afe0a5c9a0913488ab09ac2bf82970d361a7c1088b5126ee2eec89a883b0fe211548028bf888ab09ac2bf869b0d3e0a5c1088b5126ee2eec213867909b23e3c22a831507663dac3864455a26a20e43de86ad08aa0414aaa869b0d3e0ecc386caaf015258e2108c6130bda14b417f83e706ba55a47e387990f3e3dd43d0880d21160ee41088bf9062a3dac557457f8c260a5c350869b0d3e19e4339857f107620dc3f487050e1a13bc8a1908d16a20bfc80c856d0ade2fe431485630f163d0a386c2970d361a7c8468b708aff0a5c34d869f21161be4356857f16e22da45ac93771636468c41687e9203215b497c924314e115fe34d869f0cf20dcc27784d7026a15fcb418bbb1356453c87a8b03151115fe84582970d361a7c5fc908d055620944598fc124d109ae2bf88251eea09aa2bfc69b0d3e2a745fd426b8d36422c921901c83cb0a5c34d81e5232217d41358b9d17ce1c2c8f09041176e1aac8558b6d121a20dc82d9243155509ae8c882970afe4234135882c8aff1a6c8c882970bea1a248088b79211a41044128b551eea422c5cc905b248629fa135c69b03ca464414b85f50d121c2cadf91e121561aac41b826b16c62ebc5f2905b24862a62135c7f50fd247fc8c881e5052e184c85588370dfe0b1c2fa870d052e423441587b3085212d434f86890ce60a0c13590270afe426c90484e527ba3c247698e070a0255fcb0052098252493a84dc4e51df909ae14b85f5096a1a7c34482430c6e0b8c173853d04d6061c2728e070876426a8ffd1910c2642ac41b86ff058e1f6414b85f50c7a1424121818705cd464634d869f23222b1458a5191abaa2e82868c56d0ade488c5fc470b8d5a47820f2c69b0d3e43443858ba105562c540f28bf90d5604f416695cf0df5079634d870b0d3e07941558b1521a2453c8bc8aaf17761ab416586fb129720dc7d3903d10451c2e38581e50d3646448bc82ab15b6252c8d8c6ab23c1464634d90f50d5a47841558adaa2f318a4350869b0cf219cc2789399064a126c8d950f58d360aac57450d18d361864309861f203b2fd48a78aaa8e17575434d8a15056e12fa0f2c2970d361a7c86884292bd2079414b85f50d3641041558aca83cb0a5c296869b0d3e2fec5b885ed2b9a2c547cb8aaf057e0d9430a82cf203a54cc09a82af148a0794123870aa03b1f3c80e87faa1a32e848d88b54a15f184c37f502b9f2e2b6a802c56f10112e4e2dc8b1495472a8c8324ad5a05655a254ed08d052d29ee802905293bb434480c48939f4e1c14923829c8a174a5409b95f2852f1a6c14b86a10a1620947ba86730b722c1c166904d17da453c4498aa08a171a6c14b86a10ce616e45838b930a16581c4e448938d360a5c35086730b722c1c5c9850b1606272214bc2970d42224c5628ad49127277414b86a11125277614b86a113ba29ec0f58a9d0a161a244cb82b90dc620947e08b8f85920a7254ec2970d422a7428549dd8d42142c14b8689229e2e3c4ee8a9d8bfa28424eecf9715aa1a9416686191f2e2b54a6d82b9132d224e09b8996852f42bc28586a10d120a5c912917913b90a5e34486a5153a1bdc244882b0fce1b1489887b314ca20bc38490af0d420a5c44981d70912140c1a18b90852f1a9454e86f710561f9c898856d25f20a5a857c6a50a162a7437b8489052e1a8434486730c3e0b3c7c886fb226220ec41b883d0ada1d7c382870920a616f42f585ef215e140c0c583e321ea271a54eca9d104a3dd435286fd22f21a848c882cd0556294a8c8ca9d104a3dd48ff4a9d8a16468c3508a9d13f64a544ba4a9d8d42142c14b86a523c246448bc867922864ddc277920905562a728c8ca25252a26c2562c6730b712a763448673158a2b8c8c8862315394826352850b0d4219ccb0189dd1406286c0549243100220e40d587bd2a82486a8fec2d7178d464689a9605107145e614b914f85aa) (ReplayFast.packedGroup 6 0x542c3dc86190aa61b1c0d58b4f03920a0414282d5020a2ab490d81eb25762ee490380a516de0fe427883fd1eb50526470869f052e061424881ad0dee0b3499e88e310721ef43528673229e0a545568bb903d63ffc0a4921a84931a7c14b8185092206b437b88e1059a1a9435086790ce612042428249267a2ee4471883b052a1fa43f88bf72a56406430c8553169e0c549bb847517ae13c4ae68b6e91c70614352869f0df648c430c8aad229e2fda124c8e1030a1244242869f0d120a5c0d686f7059a08045dc86a50dfa20ec41c87f10fce0a545fb918d22f6092214ac837207a20ec14b869f229e45e45568b6f2ade2f5c9bb8b4f049f0d74b334249907a1d0441d87e9090a2ee448e891b091a1afc7f290190ede2d3c7b79377018e02f45eb813d03010806352962d0bda184cad794eb265e20ec14a81d31fca032c10082490ede1d9412748e1859a061435282970bea1a2491b48df8d4a15b42b88a3f21b24be40d589e103d63ffa44ec48d091e2bc2227c44f030916062a5923f1371113e2428427089d12463448297030a12442c082cd0d4a17d491b45818556279415581ad0b022b4c0c28491052e17d415586a50d1223449b9861f1139234615d82b712b122760c28491052e17d415586a50d1216044ac8a4b05764dcc30c914f116516060c28491052e1a9415b913b21fd1246155869f15ba1a7c0c282cd142e1a9437e88371f4e2ecc4cf44558c26187c53e44539f2e0af21dfc6a52c5a4ae49c543bd9e5e05d46e241ad85560a5c22a88370e0a42342c08455107a1d0441b8fa710721f9c3de883b0fea1e9c14b86a10d361a7c56e889d035a2e6c1de86230c522e7c5638b570bda59e21dec1eb059a0614352869f0ce60ef42b685650ac606ac18a8801077e2d5c9118b7b090e114c22681771f090ef60f5861f059a1a7c47088e3030a1a9434486c30d82049424883bd03563ffc40081d3014a237a1dec69f030a121c5bd86730ad60a1418a8325020a2d5c05483bd0a02060a0d6c455107620e43f3883d0e82160434f8add113a0b3447088e30fe2061435282970d1219cc2b8950b231a4af436081ab035a049419b8285020a0a243b78f6f031a02940c1489d8d3e1fc40c282970ce62a0444e8b9b2a1606ac16a8280913b1a7c8a78a808b03115441e8709106e1c1441c8297173223442c04583a5f22a2a2c0c185052e1f9c35291310b0615c42c0868909121b143d9869f11ea29945c8914f113923d60c284890d3e2452468c6730d3e061422a8839052e20dc3828b990d4a1f9c244938b226215b42b88fdd059a1a2436285830b0220f4384883b0ebe187c0f588d10152087401f81ab2136159447a509b8d3e23d434f862312362e42468c297030a115441c87e70d4a44c42b88489271620dc3828b9909fe1a7c468909b0c4618a45b7509ba65a18945b548d1830a0a5c22a88390fce1a9489885830ae2160434484890d8a20dc3828b99107a1c2434f88d1122b245447ac91317212346339869f030a115441c8297106e1c145cc86a50fce12249c591310ada15c47ee85830b021a24362883d0e1258142b281ab100200ec46888f51721234691188d117213f7635287db1626188cb0285650ac64be457581ab062a296c91183bf159911560c286a521161be437e92432b0216dc30782cd0fb606143398fc708aa453c525445588aa3f6641590529f8f1a7c8a78a5a88ab1f6c3f39605226215b497c9570830b11540c287ff1fb911567e38185052e3f6487f88251eea1a6c845845523fa273a22acfd921360a5c0c2845521fd426e0c282971fb240ae87f901d904a40467e08f75059a15fa7eec2ab0d363f7456d4fc7830a0a5c2fa8fc720a620947ba82ab0d363f7416686ff0c3e2542802c6ad13553f760c282970bea414c22ac8251eea11527ecc2ab0d36259c0c282b70d3624e27e3c69b13392e863b086fe973317d48294b93a6c65a025b4c48325552d668fa840f0c0a1a8433b86750c4a5284881826123361e2ca8c95b696170ae44e0492189ae144426a41fd8f3a0d740fe8a22921b035c971473f83d21c36166829c8c1b0c94b2b91df254a043c1b8457f8dfe1bf42e1909c863f45fc87d42f185723f720f2c2ff0bee15fa0c2c69b0d3e19cc4868aaf030a0b1c165960d1629061634f869b16161a7c34d890d155e19cc3068bbb0d5a48c441e87412a8607940c28b7083cb1a7c34d890d155e18345dd86ad24620c7c1788bd910721ecc5d081e509b2275c5f5818b23d907960f283ff06da181434f869b17421a2433c8f93074e2fac17d870c85e31a7c34d890d155e2e84178891f13ad183634f869b0d420794178890d063e2abc5d089d7026e247c5ec93770c1a2fac5b8818b29063f6433494f30e7d247e09b923f0fa61f44852883d1476204633492308c1b4ddc279860c863f1a6c34f890d155e187c1788ba11242247c0f282970a5a1a843448b510bee405c5ec8b5516e20dcc4eb835f17763e7c7b984eb080e53b418f96832c9e464c03083638b62196a1afc61f0a5a1ab421392311f9a20ec41c87e92cce2044947901906c60d7c0e8800e8e1b109c3864b5586ba599c5a4c83b2485111621482ff08892b5607382671fdd243634d869f1f2e2c54522914f17f21aac30c8fcd13ad1c36241843c8b1718741ae92d88aff0f947e3438b86c2)) (q (ReplayFast.packedGroup 6 0x416c5db475386d256222ddc2ab15fe0b342dd8bc311be2facade875317ce237c9d58bea8ea72d0c518861311be2fac4e082ab15fe07a415a909f0ea63e640d0800f058a09c254cc34906552a1636d959509ad28fe0de92c09167091c83345bb85562bfc45987d1138258245c5438d83d62e3a1c3c38d0b760e1a48fc5330a6216c246fc8df0bfa28c246fc2ab15fe2c2c48f8a850c322f9430f8a99147e2f9c9298bdf0d22237a542c2ab15fe2a040f48a30947f28fc5184a819cba2a0433192d4947f0aac57f82b7150a20dc3828a3e950b0aac57f82b703d2184c2f7891f15031bec32e8e5c947f4a4c5c548b385562bfc166883d1165247e15582cd15fd24762f786e28e3314b40f487189237198c37149158bfa0adc37148f58d5a1bea471c1e10351238671c81711b49237e8e088b3a0b21bfc37e908b16c6187c3568be51532416c5d74885a0c63dd425d84b90b82199c37d48838d564dca3dfc5f5256d1ee636d95608edb19bc33382cb1f963fba3a0c2cd0df516d600790e48acb3af42b585b50ac9079629681e48e070da4b4746c79b4238dc0b88ea48d3f3f5492445b98d5240022c0c5ab1ecd158e1b686050cae01ec1d545558bee2e4c80c453d83ce04dc15a8b8e89234d9c80c448fa0321fa440e84892262199c8b1419d833a07e2227c605081e11361b684d9074d01ee03d91368423084480c44398592440220fd42701350d7e6c785151b7d0bf60c591d285370b3c1668a5a84931a9412441818302413214bc2cd056e536a14ac48505fe468c8de91ee849353749c54211a19e468a0fec62507ad07b6a068734838b3d7428f8ed4835b418c8e74185a1f6107cac04181a11e1ee2052c4890ded003e5628181014a003c248869f03da20dc81e923f027225a20c0c6890d3e0a5c0c28491035a1bdc00780a503020aac5898af72c5a15ec1df843915f620ec41c84850cde1fa43d98aeb26be4ddc5614181814a003c0c286a50d3e2b1457b81c509220a5c34f80a5001e060456182ff0bee06140d686f70a5a19cc41d88390fd21ee49478b0f13e607f4b198acd2d062baa0c0c185035a124437b84d9030107b6052800f0d3e061435281c5a11648c47e38b0e83030294007869f030a06b424886f70d4a0a5c33c86731f264ddc5668aeb0c3a560424284270f7e20e4b198b0e82934d0484540a5830a003c0d684910dee19cc0a480a50b7222ca052c185052e17d43528689014a0b1c91b40a5a116029441c417f8c3a187c52441498ce6453c0a485b9030a0a5c2fa800f035a124437b86a50d12423491b882b104a0b1c2278f750df2187430f8a4d2d0629220a4c491030a1a948f0800f052e42344128f750df2187c5628a4e814b406c0c282970ce6551ca85400f814a06143528297059a003c91a90fe801f0b3400792890309003e0a482cd02fe04dc0528491107620dc3f487f11f4e0a745d9829b0b7a07b40078297030a15c40c0400f830a0a5c344853d0a7e00c417e81810aae542c0e2800e83031a7c0c089e0830703ac0a141818d3e453c51f417f830a1a9414b869f0ce6254c16a914f050227440d585710c32155481a86fa829302940c281ad09221bdc35282970a5a1a7c33c861f03d60b2c37d883b106e3e9c382829d026a43fc09b854b150a25f42fb96670b160d6cb31898e820f04840c8876d051102960c286a5030648c441d81490922041c2428481014a1a7c14b81ad0dee2384166852d0cf21c0c0c381810bf20ad4b3089ad06b605fc09a89210a9505fe918883d0e8219e4339948302fe263c08284f108f10606918883d0e8207ac49d8137123e520c0c08a2b1412028c100c37329d9060e34f88e1056608444a982b513c1041e083814983060ad40a44183814a096c121869f052e061424881ad0dee238416686a50ce6237c4f081eb246220ec3f4875f2032481c5008b5914110526052825b04861a7c14b8185092206b437b88e1059a1a94296895312764d3c30f92310bf220ec41b96610ebe40f41ad92bb240e028c4c794ed0b01041e0c281ad09221bdc052869f052e238416682b30d4a19cc0a48b5923ea5a44b2386230df6080441d8839107a1fc43de87412a160ba40d58187050a04140bf921b030604dc09e8107135905260c284910d3e0a5c47082b302920a5415a82110d4a27841248a008293061434f829711c20b34159868902920804174821106be280415a897c86bf1a7c14b8185092206b437b88e10d1219e48ca835f056a26e44a98b55131e3e4c277851b1e0d0d7e49d888513c2220c1af8a2b13c228845aa968314110a5634f8297030a124447082b30d4a25f41088953049348c491e883884031a7c4e882b5147d052635285710c32447c36341078d3e2d649bb8b6101522a52052c297030a1244052848f077e061424880a5091e1a7c0d686f711c20b34471814910720a543de8bb9020e486a052c69f052e061424881ad0dee238416686a50d421a6c34486730492029410088e3107620e43f487bd0292453c14a8aad1772486c213844d020a0c5414281ab1002028c0548b6f0c5246cc2b184030ada0f6c80c8369169d052647188390fce061435286a10d3e1a24a9586c0814b092434f8297030a12440d686f711c20b3435286a10d361a24339933d1236238c41d88390fd21d7c3f887bd0fce05242d58bf72a56) (q (ReplayFast.packedGroup 6 0x15446464c6f98de154463f4c8f99e2323c2a88cca9b7f33c465f853b1911277634a89dc97cb2f9464c4db5824643126d8c0d71963004404d4caf86b2310a247c695091d310e0f1891e981b30346578383196127762fa89dc98834ecc6204c1f9886307c0b88c569a8f07740e04d45a17619f414182810252175c29885cf0a66195c329835701ba077487585b0992719f416c828117f714cc29b8bfa9723096c5c84bfb84be096c0e047ed8cfa14cc29b82830fda4b6a5fac02f039e43125f5c0c7020d2f9e33e828325b60b545ea4be5986610ec6494bdf9912327c1018c1a97ab07748234bc38a6214cc03180610b5d2ede31b8c9e975f14c429b94d2973b1b441ac913c8f2703bc9fe43038f260c0a5ccd42d172f0d542104b9386ae247a5c8c62722412e2e1aa90b296db3b7477f82031aad22f62f7904091771bdc2dd48b18d56402a457ced31ec214047ac48ad8b9a52da425c6a50d1e02940d693ba8f93029436243b7885647a210ac5a70b5201aa001c3b7008601240018215115e212c3e488a787fa0f62425c84b042a22bc02180030092229c1ec851f0a3222ae02288a59b8e395c0b88ed29097212c45d88a50006015c02e83b307ce10747ae48a98d162e5a425c3b7000608544578043009243e43e4c8a708fb3d747a883b51b910ede0018215115e14647b2421589fe016402e84ab076e22fc001847d042a22b426e8504842b120400186bb158e109410a4505885a42a223ec8a500060114240847d115a14143ec87d7109640f47ba88a7228a422c21296570fb5141602480430a063e6c1f183d9114d11f627f800300b20124022805d085a11fc35984b2876f000c02480450a0a22b41db842d08f90ede27f83b68a0b1f2445280030092010c24088a9114e0f641b483e307c2140c31485050fad22a6024848106ca212c28183eb1176187481f9041115617d445896370fb61aac8f088a890971f643eb903d1eea3e0a3e4c0030092010c240884b07b2229c1f287c8909712041f187c98f9259ea413d08b0fb51f2681e8705228a19848af4505a6f61f6a1dbc05d00b212aa0a6c6250092010c1b4907c8007000c453814d115e016402e8481095622a427988ad085208563e4884a8007000c45f82150d2622a20a4c35d26a5000e36c800302921a64298814d00b201747f884aa842b0524001814d115e012402384811096209c45d859d0a92590c17d88a90fb64dec3d787d7104a111c283815d0dc905260a68b6c8007000c45f83b300ba015c0a6821508360164259869722ba58ea001c8b10d2201240238481076e052445e86a50ad220e43f386c10ada15c400187da82930ecc02b814d00ba0854210814911610ede1d9814d09f5085628288bf042a22f41db888d904a15ae7ba85698c3a5a9a1dbd08d116108564588505117e08540a4c04721fa05243ed42159162141445f85f50a5a05344578049008e010c45d861507d62e2c3ed86b10ad215ac2b6862b2cf236f47a48ee7111a20141db82151efd2e2e2fa908b0ade59fc41d4b6d80b20174259450591620ecc0a688af0036010c022805d090213e45b688bd0d2e4574454830f114a0f94b4a82ff1b621e7472181710fba14125b6c14d00b20174a394b5980b20174257435fa2563b5a0a6c5150a1a016402e8481029a229c27884ef115622b42158b590fb618a4abe86b1095d0536289850d171614540248047002e00540218481172236d41af816b1afe053427688ab062e1f6c5b692c0972305c475f83b51d8d2e2e0248043008a391c72683b51ad92db6021862b2d1a22325acc6af002e0054021804509de053445691070c322d6437d8b0d10721ef48dc4b5982e605bc7094b4d86960d541eb4b118c4a0dcc36d95c90ca92bee01b943295e31a9c9a14ac7808a012423f4aab8ffa1f6a520c221104124661679482922f112c72c48df922e246446f8aab13a70b3c79948df91be3e5c588491791be2c4457d88df16222bc448c88df1622022c48b820f13a62db48c480a91b51274e48c88df1622022c5c58bd509e62edc56384ff09524a0c794491991be0b445884917922e2e2c5ea891911be2c444e98b4d1f1e41dc9d282b305820b1c5ac8bfa93a7237c58882d113a6237c57d8b1093a7274c46f8b1106fa2904a7c809f171f07dc1584a419482023c46f8b11171e022c6a24b8f94820df446f8b1117162f5448c8917221a53e46a389d296cf3c346a281611bf5059615a808f02ca2d9a46fc2cd11be20dc7d389d3176629025c5cb8b0fa22e4441e82c711bd2e2e4e98b8f162204ec5c54b91971e2c443e8883d2116237c5fa82cb0d724a845554b8f95f6237c41b903d17160afc09a9296971748fc5ce4b6381de1dd22b2c6b90ac92d6646f87611f0d2b1e1558b110b762b1c5ea95d517392d561b483fd07b52d3eb34805496870adc0f482cb161f187c5404b0b8d5a592a57fc5fd05761b8a563cac709b62fec26c8b4d0bf648144e982ab16220ae437188251eea3f0415c8137059a3e7257dc2cf15e33e5c5554ac79eca2b1c5fd84ed176e1ab42778b6d0c3a274c5788b1105824942578cfcd14812b1e7b284ef16da18742768bb70d5a274c52092050bfa0aec9b94ac5906e198c4494a3185723e823c9c7930639138626284e0938305b46d548df8dfe1bf482690590c3e1ab45fa8b6d1556) (ReplayFast.packedGroup 6 0x196606895fc868f07741a6855f0b5d0c361a3830c8c6b003c7fa458983a62faa29dc8bb132913d691187da87eb4f048af43af8e162572143cf752c5908fe2fb8658809f13ac5f884e4809b013402794c107364c843f68c9b017a30a2027c04f009a02dca2985310a6e19dc019823f29a60b7c138423fa7c6308c05f8c96809f00dc05b804f047e31dc05f80cb184231c46a28286847f01340278037295e31ea027c04d006e013c0198c1d18ad02361e1823e809f013c01b804d003a30dc63d404f806e013463b80bf26423082019c0330a6e14d4794404d9836030c026804f075e0c4454c87ed192a311c0618c99089600dc63880b715f2030c05c8c23016e002417d8c3317ca26440aa808d18b2506c1d9916c862319f4342831108f50ebe60d80c3018a1fb464b404f809a02dc7c3804e842b175c2e782150ca5013e01b8c80809b306c01b804d009e147c28c8c7a809f031466b404d9836031433e8685009a11ec23c84f1047e335a026cc1b006e0fd427a804f075e0134622851d18990ebe63c851d19b1013e00482fb0bbe173c1d7851d1901013627f80c3017200dc026804f001214c4299853b184231c463a83fb1c8e0bb42258c6f063a2ccc5d8879105fe1f04249453b8a3a339a27acc1b018a00dc63b8ccf0a22334a1facc1b01720314299853515320cbc61283d319a50c461a493c680ef04b4a094037818202ec03b93d917fa00dc600831102d6300a188d4b9182d00de060807706224f641fd8c1901762ff47238c0909ea30442a8803700861e4c1fa4037801214c42998037120214ec60343f5818201dc18880bb17fa4f64601816f181e08a4a6a8c1680ef0c4406480b707ea40fc03b94b518c2125c0b78cb687eb02ec1fa8c2a89eb0f1411f43f587ea52bca5c8ce287eb01dc18883f5211108fe2998535047d0fd603b83c907e9125e11480ac87eb0c4405b83f518cd0fee1ab8fdc87eb05bc056822919710c6617683188623031c64f40ff86723dba01cc0ff0e4a50da004ccbf299e32fc2988535289e002201ac0d11a89002665f8ce70a6214d401a800900724f5c60c4039997e339c01a80090cfa19dc3698f852082323466685310a6a0c443c5837d0742304460a8c131816010435f8501019216ec26f84d900724f745ff802d09ea4f3c1fa40399822010460a867d0d0a11ec600844b11e2125a01ac5310a6e070c01a81d703a206a464240359956074c0e78c9d175e321a004c0391f0a410465f8ce7191a333400480351f0a03040158cbf0a621e2ca358cc8806b3e1465f815b02a230fc7bf8c6880133e1465f8009006a056c0a88c351efe316a01accbf19ce323400480391f0a03040159041199a3f54a358ca2801300e47c280c1005619f433b86d3208232fc6738c8d199a14c429a800907f630f49d483110f16019c1be8cc325da4bec631871d02a200d21fdcf85018200ac65f85310d7e13d40a8815f0f1616ec64685310a6a4ea4188806706fa137c26c886f07ea010462493dd18710fd6298853300aa1c543d687f307f60fd431a8bb50b122f445fc94e72b7d2ed655e856f0d260c7c5e5486f98764bb463044f58d7e13d47c2400980723e14060802b0cfa19dc3699041197e339c6468ccd02b63f5400486bf09eb21bc86240098012330a01ccf85208232fc6738c8d199a14c49e99067279a00e465380090f16330a004c1d71f0a056c060802b197e010497d871d00561c4439285310a6a0c441be8093001203e201ccf85197e339c64693d320ce4f340ad8cdb09fe0304015867d0cee1b4c8208ccd00721a142998501194a1afc0eb9031098a4234660804125f61c4402a871d0e4a1f1c27a84831fca4ea4612805d00d21e4c66e847b18fe2ed227ac5d70bbe4bcc24a8c4b089201143c983db09e942367ea8cbea0633e140ad8cbf19ce323406093fb20623f54660503180e200ac298853525f61c748188092a0cf3e14060802b208232fc6738c8d0a6214d49d483110f16019c1be92ed27f601c40a880930e3a419c97d8cc30a023302833d06703ae4fe283ec4131785309e16a94d4806b024ca388071184e00d4631506783ae3292823c99113320c5c4bf4ee7808a3b9a645c041007e322a820c1230242329a81fc0c927ed337633e85330a6e0704119828298a333746288cc8a0630df418842879c8e19f41434f079e0e16ea800c65126fd3ffe2f695489fdf323c4764fe58a6214d41888ccf06fa0e84a388c129fbb14c4299864f227933c69e288df176f33c45db8cd69fab14c43c54fcb8bae14c42e785330b56310c32b4f859f0a33b27e3c12924fd3e7606e8f878262065a7c2ccbf19024ea403180672826339a7c1c0d5032d3dfe07593a91eb7019c0814f498cfa1a14022804908f53ca602192269e1b0d549f34f078a6214cc9e44ee781d240c276ec0e928213afe1cd94c09cbb007498a4035808600d254cc5330a6a2a62726c0cf032d391e0ed8225208d024603880c30121390e298853711c53516114919297f703948974bd58bae173c5fd8d4517aa194a6fdc1dd1725351612d82d51a8a0b9a66ac5710ade237a60eccd502d605b460e4b9d8cfa14c42998677173a1b3a66acc4502ee308201ac0350a6e14d403f80eb005131fe63f8cc098df31bc63a4ccd99aa0d141a18ccc99ab4afc66e4c8d8a6214d49c24c7f99aa)))) (q (q (ReplayFast.packedGroup 6 0x184c352825311ee0834489816311f6136c018919d11fe05a43508fff11d612041f184ed0a4110fe12988f7041a244c0b188fb09b60ab630186f482d31a34018802f0bee15043f587b711b21214532416784a623dc106891302c623ec26d968482c7094c47b820d1226059c462860b09ba05a446681630e6e3dd42b496a11221058e0b188eb055a23620b1c25311ee08344898167118a1374432802b005a10b40b18f8e855b05a44668031005a120c21f94770f5d05a612988f7041a244c0b388c509ba00c40168f9f11d61ab446c8483087e1ebc7ba9071191a242a0b3c25311ee059c4888169119a0dcc352837d09fe083448986d900620024015802f11b21ce43da87b70fd21e7440f928f070e44c447f83e307da15b434e86071f62242ca23862507b62c44110865482c704d40c5816282d300ac01883e50ad240241c34167841a244c015803102d21cec0b382b31816242c1f683870f361e3c159820d122600bc46c928f1fa623fa0b4c20d122600ac01780310fd21e741c383e307da0f9448588cd0c06189432888d90b3a4a3c47f416790ca00ac0178031005a05a40b3813511021d5c3d982ad1f321d6c3cf83870a0210fc46c42ad841a244c0f481e70fb60ab444a4739806200b4052843e84a72194106891304a61ce493187da8e730ad44404253841a244c39c88d90d2a23fc303873d04a61f6a39ec6630cc200ac016813b02ce47e439b4739805600b409c81670e721ecc46c84292ae9083644085fd10ca0aec015802f20fe1b8c4168759041a079c44a81e90fb620bc39e802d2af6059a83fc69311b116d60e39316842b16d410a4ee78b6a3b9a5c5c5b5171541de2da910c8c1b16d430650678b6a4eda82ac5b52d3141062da9238a07f16d4a8943078b6a0c1a81dc5b52a5940c62da9244a02b16d489344338b6a10ca805c5b5217d3f9e2da90b89fcb16d4a144fe38b6a43027e7c5b51f9d3f862da93b49fbb16d49cb4fd98b6a4b42217c5b5085d3f5e2da91669fab16d48484f718b6a3dc27cdc5b52225203e2da880e9f0b16d485e481b8b6a206a3fcc5b50ff13dfe2da90b09e7b16d483b43718b6a0dc21b5c5b506d5204e2da88129e5316d47f040298b6a00a2035c5b500d5393e36e86db028d392630f8b0c9c8f0b440a14a09840a43324f1c9e314120ae4494437b810e0dea5d0cba1123938762da8355214d378e8a0817d02ea38aa425c4ff1095158e2ee856285e304ec178477d8d261df26ecc5f92cb933065d68cc0987b04c461e4d878bee562a586c6ad1619351634995be88731a4c21c4cab8c4a32aa686c6830c69340e094819699bb04a4a09476d8c3e1db23a0c61d0e8131163479218888b1a5422240078226001a073c0e7188930ee0698c3a86330ccc18c449781a2125a32cc2250cb1336e16b92a299b3003c9c04271801e09c2139c00f04e5334e01e8e58999f1a54a7a4ccd801e4d1a664c00f27c9330616294fa997f529c7f14cb98d4e4db265bc6ad237132ae1b4959c994f4ea47f34ca5801e434a421c2cf20a91a86346884287bf1a841ef4ca38d4a53a2000c119000130662f89568801716d41ac81e32179001e07280f8800b0e0c003871d012600140058c18993b0bcca274c99a8163fca64bced51e6605d46e44c95a702559a646c62507fe18141b686db09ba3e7cadc83a705f60024990942707b620d43c591372b7505062da81410bb60dcc81d4c87826e0e32642ce5702ee371a63fc16d1ad931ee0b58e5698f304f45a990948477189c837825b0baa08ea63bc04318ee371a23dc6730cf211ea63bc0491eb20ed47a743e98246048436240a786ba0fa405383ba98eb1a949be958098df0124022842d295131a672483b51c9d319e02480431d9236441da8ec098c7010c0228c619b923f5c72c40cd87fa45a41ec80cd2601316e6928c598ec25ab229ad0db07fe0da431285350a660024a2682fb07b64c84adb4c4b8b6a436c88181e307fe18941b4910b07ae5274068834d1fc219dc342867d123e128c8878478987f1b741b483ff0c0a189429990d5064a403461f83da988f0f541e785e8988b055c9f84275801e09d261fcfad07aa5262048c20502b2024220dc3c1016602bc210841b0102189ca4f4c3da0ba12c2182c2ed06660c120d3c103004a018403481a70602556261dc3c5015d30e603c84c502891e9603180610b65154e3548615062e15d42a987a5077130de2da8193216130d63458693170118d60978634986716d4ae287b8985718543fa87a707ce4f7a36bc07f0dad30a66fc815b1a85309603c952325c5111e77e95211aa910fe2238661087d308e0f88238984316d403581e30d9d306e0aa94d8983300c41c1833b233d305e686817119e530562f383aa982758147ec4c118c06195a607c625080e13bc9bc4c0b8c061a5c3784b0f859607ac5874c09856e2a0218fc693063d301e00786ce980710a48054c018c2618ea5ffc5ff20fd0ab616082ac97fb1f4438c4bf385aa4a8a5f8c6a517e510ee21d8f3c97d700f48ba4be59f362f2e5a385688a9b18042a64bb58bde1b9a5d8c1771c512cce72f8d871c392a666818de302a23762536c317202924063538575226123c617b906e90df1a548b147f3865211fa3d6ca6d10511e4e35d800f0f711c5616b81428da717bc8274241808e010c2f385db0481) (ReplayFast.packedGroup 6 0xfb41f2898a8de726fc4b983e7130914fe34a853e84df1a5c37885cf1fa61bcc9d586d904de09cc47b92210daa238c0f085af00463d6a47bc26f280e18d409780230d6606a447b80690a3612aa137d4f704de18d490b4a399a8237dc0ad8ea88f9b0bfc3e787cd0f3a1ecc9458161088928d601e80e522e928c6031806904c528b67358e830c6e3a32488c2b5122100be018802f005634ba512c13b205928460c3850693f721bc3bc95ea829704ec22a40138022004c0a549eba83a0054a2449339cce38540b88d80922307a42ff85ca9067406441987e2896f12dc1b084b902722552485c231078217a229acc4b0a6a2b8247dc62508d521fe1f692b48b0721fc4f582d10b0521fe5088583058e21fc516890b146a42bc41e8709126624440c588fb1449242e48593ab1471242e3ff893290ff24cc2c182c7026e28c451c890b14ca4d722c1c87f13f61ad453882c50b0529c615589eb142328444994a37a7ba299a4fdc2ab13d624cc4fd8a118ffe28e24fdca3726ba0aac4f5893313f6136c4858a2493f727ec9d58a3493f728b45388a2509ba28444fd80a522d529c6155891113d529be0c587ba94cf4b3c75e827494370b347d048ff859a04f483048fb91fe142447d8a1a94cb136c5124a3b832a064c51d90eb094a147c8334a3b832a064c87586d494071b5432782e69227074c86249119266242e09c8b53247e284247fd1ed142123ee1f683eb13f658a450148f7ad1206a2475c2c109c6584a3e4c68f0f911a36346878f0a7e23660d082708b07160c17147e199aa1f8499f48cdaa5220ea462c06723ed226e0f0827491334e24b5648978ada06ac3d445b9890e16e42ba83e8910b18643098aa491031aec35c88348f1300ac0618f6e8ef7033c3c443818be21fd41c087fa8deb0314a2043f7885a13cc30643e981921b1436083e907ed16fe2e085bf2c290906a218383260d05060f8908505ae09040a0460b8a621a643434455a38a05fa1c5c17f0dfa1bfc3e8927c84370b2c94f417f907a1bf441e817f0dfd07d6358858f03471a64367417f8b82068c27f883d209a42bc93c817f265a187430f86ad19b631e421741a389fe20f482690af24f205fc996928911be1ac4307957d0c3a187c2e186ad0cd21974299877b155a2a1c44c889714de1b6434b8325244628fc2c78a9f147610bc0fa938108aa10c41c58fd90c16299a0bfc6f5043605fc41e81a28deb1bd4440817f107a41345548f970fb5068e37e86ff0d5a068a440c83d0ef649aa37ac83d24c9086e0bf883d251220bc10d417f8c0605fc37a48658d5a4a7a2c1c697227e1b4400582e482ff05fc27f84b52c750b0e44289ce84371bf4356821a82ff20f4835883d251205fc417821ba09a416437e86ff0cba16dc30f86e1058505fe41e90af105e05fc2c190590dfa1bfc32e85b70c3e1b8410d81a316de416c5dc4583907a41aa10dcaad14e6428c545417f907a1bfc41e882f0b6e05fc93b86fc82ff20f48268b9b09fe12d40bf84e48347187c2c98583214643dcb23417f885220f437e865d0dfe170425b87cd0f6655d430f86ad0d46416410d817f10ca42bc9448c0b03464a2409e88808347068c466813b110b26344d5905b12a10b0e4628bf8843720f437e883d02fe219441782c304361ab432e9289215e237c27f904d265a1ac421490590dfe170430f84b70f9a1eccaba81a3027a233210dc4ff209a42bc99690590dfa1bfc5b786ad0c3e086c5dc42c3acea16dc829417f82fe0acc41e90af251241343bd857f0dfa1bfc356888505861f6c44a90f711b1221630f83b3215e413427f932d058610be2178a5682ff0acc41e90af0ef605fc161857f24b105fe159883d251241343bd857f20b21bfc16187db159643dc0bf486589fe12d4272888510ca0b0444d42c389fe12d416184e4913720f4944904d0fb642bc82c86fd0dfe1ab444a842f21ee226a46cd05b15d1225630f817f149a29648518a56910b219441e9289112a22143d78429251242bc82c86fd0dfe197435186ad0b6e187caba8a7b034623345758a5b20b62b32466c8cd14b2302c52b48cd885e302c44dcae920b62b2a217cac920b62b9a0d1c60f0c3e170c27f84b509ca475c0d18a6f181629c20d1c6dd2afa14cc0d1860b1fd207d460583ff151230fc32b41f583ea07dc36e88df150e1a5c2178686834714cc27f81a3150e022c0de41a39816068c44d8a6907162a82462cbbb155e416c5b84895907a413443284ff096a225437f8613265a302c2724895907a4994440d04d0fb6475c5534865907a1dec92d883d0dfd20263c580cc8fd70494a07464981ee09ca1f0c1a520910dd60ec9578836f06dc2cb95dc837b1ae4314957d20960c9491181bd03ba1834341842f06ea477c1f0835701a602040358821261e442430486488c1b488c82581dd037a0c9435c86292afa183423a9657021e04ac1b88b8b07c11d6e41a83da8eaf091ca8e473d813e028400e92728e7717bc95696ac8e731aac256473781b21072383c07902851a8640490352269150615982c70d6a202a21fc59d2831094e9c4908a841b1804278840721c643c42cf8c3723963dfa0b4c6b32abd059e26d935c82c700bc106891304a623dc432816311f6136c0b389110d2e525446286f3233a0acc47f88810e0e23620b3c16902ce23120b4c43f1216)) (q (ReplayFast.packedGroup 6 0xea2713ce271da13f6676a8e8b02d63962764ced31aaa05447444e9b86b2540c2d54e359c6a3a72485c90b104130a66148eaa9c5b43dc71642f3a1e63f648608dde834709d47da82f3034538c62f785f112f9305e0ad8c1683474f8497581a29abb357474d4641a1361902685c15f02ba342a6cdc519083135766cd8e309a233a2470381551aa933e66ae8ec902b633e2470c8e11d5533e6688817119f1423e8478ed6a1ef42c40ad8f66a1eb38cc0b98ef2a1cb08cc8c450d98176030467e50d7898a47aa21bc4cb086d2d3e1f583f1169d43560ad8d349b3336647654daf9da635547ac8daf1c0d434e05a90a89d3300ec6f286c71d321714147816d066636e2868c14f02ba39ca867c113023a38da74bce971e0139062728d7a9c3738b45168e41029e386a7b8c4e52a3d307e33b86851ee1307660e8c1ea137031c84d50c782aa055c6a150c182b6348285fce5b1c6618dc7284e979dbe154477b4cf799ee3a5a85ec97d21730f9c4c74c85990a3a22694c2291f59347668e8d291d4d427e7168a2d02d6427c68086371cb542ce8558e691c5605e475950b19a6a356431b8d4ea15742ac73d81731c2d42ae0b791ae8963017402c84b09ecf3d9c6f74a41879e29027b3ce0b0c6e38026c4c16d1b5935ee7ac8efd0c6e3d9a6b4cd891af605b40b58d68a1533794732ce651d314236af18ed29fbf09bc2754e999b0605c470b4e6582da05ac6b84c7b98f63b4a70dcdef0c6e382a680ce1b1cd531ee63d8e8898ff3b2c700814f1d05312e6808c4b18fe441a54cca991da539065168e2d029e38022cdc59b00d538d66f7814f1cd538b67ef8e9c9c4f3a1c0b58e548b6b03942da4d8f9c4e05f46c74e1387524c4c1b48351194e0bbc1eb4c158baa30526f6d4cf241534fe1d4802106de47ca68ecd1d1a7e05447374d1d82a63472699ce991a66056c6f64e1182ae39926d7c15b07c9362e19a8d8b28da05c46d7403b807a00ea6ebc3512955341e0348d069a2f018c02f84ae9a0f01942574d019896384a54cd1111bb6054468347738ee62a646808d171bad34760af8d1c9a5334a40ac8e649c1b51e404e4d639c1a358c6f34e0daa6a057c0ae8d069ac738d469446f38c62383208ac1151ac50f9631886f307ca0fac4b54e0da7964daa6f0c18b17b5373607080108107020c05a4bef86e20f6a55ec5ef0be659aa1d1cabd07462fba691d17306b23832682c02d006200ac6824bed9a462fb201dc0410075362e19a833b1c81358e6c58dcd022e3782693c37107ad348e0638d2297db348c06580c31a4d15f61a591488aef15f42c2857717d92cce6b18b329af735ec0b88e109c1b16cc2d581e12b55359e01e8e2c99ef031c67b4b339666359c6b9817d1c193a5e74b8cf69e9b05ac0b98e78822b046c08a4e9781963d32716c041007e38b20d7c1af0ed13a4602381db00d53a3e6ce8e6b02ee38ca72fce9d1b3a05c47194e1b9d3a05ac7194de39bc636b475981711c7d383e0eb908c97b72f6c2dd4241867609026c5c11d0236044c70d4d859d1e397a38fc7290e3e510261bc043186d358e6b38e0f02ea05cc6b14d319d4a3aec7488e691d9604748244d239a4603040648d309a47348c0628e968c8319046c280b91a4533d68548d8b018a02fc67a4d8b9a4e02e46c550a98182032405d8cf89bcb39a46c981771c55373e35a8c069b3705c46cd4d999b7a05c47284115824204546e74cf7a58e4b146cc4bdb8aea2f6a01cc11b0071190606080bb19ed18fe32085b70c7d37462e885e3075935766f28dd102e23572853c1171ba9427e7418ecb02d6394284ed18901c13d3605e8d8a9ad70cd47a6403b807635aa84dc0bd018633d2848c0e50211423e72d81711b95374e0b88dd29a2705c468940ff808203fa846c34527b50bde86b825b05ed41fe09584b0a0d7112c476506182625112824c33b218d40d636d84f69dc30cec17682409d47173c2ef83aa9d2703a498a4e91808200fc74841c79dc2071c7774e8f8396075c7474e5f9d2607247514d1b8bd21334a9c4bf582422fd2389c1d70e25212e214884a917722ec5c44455885211523b9ca9902be1dca680c15702b2340254ccd1b1531383e7078e5f02e235e26b3cd6702f605bc0bc8d649acf2ccc0b6816b1acd402622c86869fb305440a78d0a97633f645d8816b1add3ffe11891e69fb3399c5d88d909e833d646aa83831e8117160e781d31db1001619d80048b7f16fc2e2491b856e07a42fe891b0531280e501881b04be0b9a1c2c5f10fea1e741c296770c713efe0078533269130260f48c089f6b003c3434b438bfa2d0a5c5c0eb24c11c860218b8a847b0074056408580fe021411e409586660bb41da809506361e5c3904fb181be193c1ab841c9eb7151c75e4ea9826212aa5e5cbcb2ca92ec60b68bb09bef0194b154d7f8ebe49ea137c2c504dd3506b5687b116d134be240856d10dd32362418fbf2d5927b624189ed2d5931e63098a9e98970414883816b02e235fa61fc5011d0530de068806a95db30dc4af813915d930de09b813d135d302e8268b8696df033c06882e696230114023827e95c31f5c2834aa98d563f32553d05b0fb52a9602381dd00d52a86704814f1da92a7e3568fcc95131a5c7da4a7ba29a138a538c16102be37a2532c409080601aa380c0a90e0123de9848f5c87cb) (q (ReplayFast.packedGroup 6 0x88459940998c6200cc1aa91cd1ee61392019c2c5078a0264019945119d900ce0708631013200cc5db83c50d2e13945cb8f73204a3072070c099078a19f4342867708be2a1427240338c6202649a2835917864c0c0358033285e226a019c631078a0264a6786770b9e14cc74d826f09d618c41e28099299e19dc2e785331d3609bc1ac934517864c0c0358033060213947518f7325fd00ce1e28099299e18c433b85cf0a663a6c1378bc31f0e038434b868501ea108c75180331839108e1ac93030cfa1a046638b97183d038631883c50132533c33b85cf0a66038474d4099878a0264211813129861acc365826f0f72139223fc47f09ba05e40bd8d7089bb360c0be8e1688ff36b471f81771cf5026626e809922760f1404c842306b218c4a6180650b661adc37684dd08460264a6182e7054618c41ac80650b661adc095954f078a182472791eb225a10b41b683f708fe2e642ac83ab0a8a570a26ec42309ba0264a61812b0ea51376211809906b2530c095942d078a190426e84e306163dcc01085af815e42a226ec42306b202649f386310c82553c2a285af298604ac1be86f51fb213747f846418b5e108c04c94c30c620d6403285b30d6e04acaa7942d078a1904376c4e309d61bb43dc46418c120eac38e90a88b5f026431883c517323dcc16284e4863b0bb4199831c8ab735941098e18872f43546f7409981323f7c1e240ab827a115204cc4230d961acc1ac83c50c6202640558399072e16bc3f98e4f0802529c2ad90090c810e5e35984230d960e5c727900903ba19063598284872f0f1405583970c624bfc21181e100c21acc365872706b2331c35e8f7309ca1b647d29109022a34143204783976224ca320c6411fb235a422d8e988157108c36584a30d660d643c180ab0fe70f140708099084618c41ac87830b5e0f143658fd92456139436c8ff08f070f1435984230e4e226a3a9d32121511c9e87e90f721691c761b4912288af053c60b40ab880201e438e40998d66108c36580ab0b4a0d6425183c51962026420084570e4e1ee427c472784de1a5e75084e488af1a5c1e242358f06116c3a940ab88461b2c25186b3078a02ac22c80e11c9e51d47f940e188be1164137804e8157108c2d286cb09461acc1e2863101561c8463084572202399462540ab878a108c1ac858f01561c9c30485a506fa1b2c25186b30c621c7437a90ab21523ffc07086db06da17a411a862e8e4f1acc87e940708661b6c01287f28e3b100403f8dcc8803393ca3a87b9028902ae21185a50d96128c1ac8401084616941e280ab0d2f3dcc070c26f09c902ae36584a30d660d6434b8e4f20aa51d402b80e10156050c619814488031c84200806b008a30b47f88c608deb3b2c6f58ea51a5a39a437a871d0e4e306a26ecc6d02d63152211c3c518f618c41aa8c07285a108c259812b1732516c4858dcb1bc213748f58de29bc351446304dcb8c6231ec1aa83c5180e516ca168b99096604ac4858423072e488c7b984e522e618c47f58c4b1bc2372a485c35508460e641e591091c9e242a884c3cb07323dcc27286d91217242c1735101a70244b26f2c155145931ee70883c508ba115c603942d1f0e448426294510dda44023cbc0410e2201543c3879718f5301e3598c0698f70bb497e831c98973f645cb8de48d2f1acc262845728a21a5c88043c599ce0f12282c45b19950f161e28c4b0a0a0d64a2c4505878a442463d913d285a4b8c2829110a27b0f146258c7b298604ac7ec4c7ba2120f1463d913ba85a44ca884cf652212312c1e286312986553c09782e718f647ac7cf84cd2b2636ba63dc45f18f544267b28631172e442289bd3dd2b8144be6908d1502f235226e5ce5b1b9605dc746512b9bfa377c0bc8dd4972f0f245cb4c4b9af60f141aa84b302620b9c095863117323e7c8f58fd90792312a720c0ef24c11c8e391872f8e5e34321e2ce4108b20f1467493269c83390417384a3032e033c893cf311cae05f46e35121a13e117c7084e418d66390436d842d078a1b2c34343c5878a35ea720c2db04de0f143598e410d9633a480491eb18f5444e3459026800b03140024ba18c262e825d8c13517611d5e2f98756830701fc0c14e4d825239326fac0811be9424608993189a1b044c8484703825a3e0a30bc6250e0505a624e8168886719fc68642178c2e085a135c2cd04d503f601680fc85af0b5c21950fd825e50aa81fc6b7207d0f1667383c51c4f117c7b243c5a1fa3e7c35984a32296444c1e483c508fe10c471351138946452c87e8f9f189644460a3910b85460b9a713c7751c4d43f63189107221643f2886ce951c5e05c46cb510b8db6003c7f8510988be22921dec3bd1da1441e27c8f648fe713e43f95101a702051a87fc89b00d53e9622c8fa4a1fb3e7c2828418a1ef1b6431a4f958dce1a4c7ca50f3885221ba860ce891da605b46e3502586aa03742104c2d990631540b88c2c9fd71bcc8474b9781a62e5a709d53b260217447094f6986b21b242574ec79cae3cc40bc8e888e3f031438f4e119eba3da477f4df5845e3faa6f3d021204a300211cc5cd0baa08e26edcdf51c22379c0a98dda9c2337d40ae8e109beb37d4753814f1cdd32ce7438e05029e3b42632ccb302a631926ffd4b51ac535367638dff02b6353284dd3350c791d6e1b493010eb6) (ReplayFast.packedGroup 6 0x2e7400184e5193632a40e9800900621124671845f08b613e40268c4d189233141d981170666519418c400384de1284251800304aa001c359825d085a3362003c00700662fa45c480030946128457e88fd1fae2a5c51782cf0a1626fa12ec26f0006128c250829104b90e2ea4d83da85230b7c16c8f7f008a010c8828b3284bb001c0198b8917822fa44df8a8d145d096685294908027010c02483d8800f12842518003000e1acc0098f7f008a5222055cf4f26663ba2003c26f0006004c00382d90946128416f80ab04b23e7c7d684231ec9096616c82591ee613cca598c9684b30b640198fad0116325a003c0030026128c25082df05b202ac00380d12326095e5c780ac800f004c359800700060b7c16c84e50779004e00980030946128412ac2d916223dfa0e8c25704ba01aa009c26f0006128c250803305be0b640558013052102ae12a8fd7186e01146f14013856600cc25084a300060b7c16c80130156117c2798fad1bc502ae159803300060b640558f77104a3dd479982cd2486295a055c2d905be0744758818b13a9004e055825904aa3f5c0098c37008a2cca055c0ab1eee20947ba901108b902ae5898bd703a202aa148cb9f15b223747eb8a7d1686284a128c42d2c7d08d630c86ab230500663ff8992802306b43eb400788be5222001c2350006128c232838b00071acc11a867b0c6a12841598003001e1b3c1e58593000e0044359800f0d9e15b400c87ff194a265a00cc7db13ca186439c40118d66003c367859304de13ac5958a1715ba267c5cd8b95223207a42fc84010c32172c2c58b831f3e2d5a003c00309421acc11a83cb001e1b3c2c9826f09d619ec01982b300221acc00786cf0c6a128c25086bd1eee3bf47038f09104a074c08e82911eea1da43b5876f0e9e1c943b2800721161f6c58192c304a23ba405b8aa4800f1acc31a8e07000e4cac72b40118d66003c367856d0cf618d413784810022270c5a28a3316022f840f48ccf080227ea008c6b3001e1b3c2c9856d04de13ac33d86350902004400c8401071e3e7c2828413167d1416214814a871f1acc00786cf0b2615b4137838f0a0910061638a66871f44641c7858316ca07a4200438f8aaa0e3a282c6b3001e1b3c2c9826f1696280430c8aa8803325f44e5801910de3e7c21489b888272f344198bd2880317fc2c5438f90662daa00cc97d139615544c74011958610045848f9f0aaa2b32001c23509461acc25086052142006400786cf0b521674001801120de104c39090eb154a08dc46d88d7058e1efa008c0030d6608d400c800f0d9e181433d863504de128c2508011034725644a18b431255006611a860509461acc250800f0d9e16a400c906f08261c8455282d5046d006628282350d66003c36786050cf618d413784a3094200460d185a90c0a19ec209864321d632c4008801903f217a4236838f2a723442282c2350d66003c367859d00061a4c30290a1220619ec13784a30566152442a886310ce18742fa8882800708d4359826f001e1b3c30291030cf6141425187930005152687585058826068a1e5c67b07950e2e365838a88cb196c8a5894c8347195c35986350f26068c7b8438b8d66522422c92b0846b0afc01982b3090208d41c5818708ca141456c438b85ce0b1c1c5846588ca40747bb438b95b22bf47bb88251eea0e2c3c98af2846b09bc0198b1317d22e7c4ea8235026e11543c98bd68a0b2bf43d58f7688cb1ffc4cd4463859e295a22ecaf314ae0b3c1c541e58c3a0792200ca5515ed0f2e34c91d90a91000e2ce90eb11a6242444388e511f2000c87d861d06ca2ff211ac2cd1625074658982cb155902666478902806700cc04c8baf0a6214cc31882df173a58842bb8235001200c429885330c6211246448cad1902588466b81d1024200dc5ed83ed0f2e141467642358c622e741aa84b302561fb204cc2c5013103d68918220816317bc587409980660b6416f809909d63b4c79880b108be05cc72b40b189d63d9204cc03301620b7c04c80f5046a13947698ce92642384c1e593130752117c1a88ca71cae40e40b58e88846b0da42798f73296601fc31683d708c2003c20040f5816200cc16c82df013203d4115cdc71da605d479840f586d208d427284f307b2118c01982d90c624ce45188df7096502c601982d9016203d45b7916f224613aca47910681eb00cc058952105b20b7c04c8c9708ba13ac27c86db0c6a36ba058c03305b20b7c04c80f516de02c41a5835906a208ac22f916d21123eb496e801d044a501c232422b806645bc96e8697075102c6019809905be0b6407a80b116de010c318908922de3eb496e871d045608947eb812f094604ac69f84e50d2e1b6c22d8ded243a119668290ab225611948974641a7ba423226ec16f1e6511966c28d308847117c6f143cb8bb6173427283ac81eb03d422f803305b20b7c6f143c58bde41ca07ac03305b20b7c64b40e19da239540b88dc4813318c40198355239a4c1404c80e1058203d4279814681eb57e40a340e181c200cc04c863106aa0b6416f80f51eca2e5c6f140f58c624c148e683690732139436d8de10796526a070c03306aa037c0958e9108ca0b641404099813200cc16c82df0c623f645cb8b328133389c318803306aa473416c82df260a0da41cc80990db209bc2598df70256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140419d83351e710a9636e82a48e73177c39c4c498752547c990952e8877381421d8f5e987f1bdc5c449e993d2157c3d24c3b98763b1419e8eb698770d0419d8eb88b370cdc19e8f36837b14cc0de45998b32166a619cc5d18e5107e06b841e985737cc73681551a7529b63578a6c95c306b4570487f90fe5ab260fcf611ec6380c6a884c502aa3a1260ec3eb1919063e0c7940e84b30b2c12c967298371a943458baa895b187c2564c179efe0b8a603c6990b46465a5fecdf11d3e056c69c463fa5c618fc68b852897cb12bc2944be1804e0caa5edca651a4d2f4e121856d2ad9244631595848b8f0d8448882b50b8d2f0687d87d1107a15a2105c5f3048e079c1054bb1890a58d232fc7b31889171e32f85c6973b3aac6a181511ce52e6e6aa8f1b02c2381a580cb0110512d2e34586c095d31a943568ae88cdb1a4c3458ada8cd73dac5a592808b8f19ac332866d0b8e12f25c7cb8f0ad12e66352929e972f090ca984b958d6a495c31a9176971f20dc3829298970b403c89a4a37946e4ce230bd5b7106a185a5b5c6292a352d96137853a96970414959423f8d2a08fa5a2c6b10c562cfe2f88c2a96130f9c0a44a258c322892580c56d21b52b76313825b287d2b369ee827495530b2c1238de695431ac434c9358950b515413f457d825e15f253ccc2f18e529c66fc8eab029e39ca52ad1151d3928e609793e8943705349ea4a1795423a2a0aec15d147117e62fc8f1a82bb29c4695815d1a11284e2e985db0ca10f762ec85e307b9107e1d2841e94133d9c6f290b08e731b6c2e985db06da549208fc739023e3ac2500c1c903a63b7a4fdd0d90172364a4f4c34d282a2a924e0c00905f63a8a21bc0f3086d2536033805f084124ce56d8487159d242e61f8e688ec7074c3b148f791ee3b52484c1d31411167e2d0859f00d521be43789091d59137626e8ed4921321bc731817b1b1902460488e8a92070f0432686472935024677f8d571c123c7478580e7251a024204bc0cb03a6025a39cc11f0e7123f67438e5502f23cba006c3d7001a0f6247cc6b51f69239635a828491bb0d4c55248db98760084a344883910605bc4e048839cf205d46c0411f9106047a46bc25b2965047e7a68e1481f3047c07c48bb9cd2364c0bd8eb2910705bc0b58e3c90df21bc73a816d1b4d21be0b781751af920ce79981731cb11eae6e98d5e8303339c0c047279a56344c67d44d19b5638f40b88eb083033d940c084d10e4e09bc2dd86f72c2641a445d94c9170a0b443d547fb8af63332393c1810e4e13423d5c57b0c2658b441d87f526960b82393d61304de16ec37b8ad311762dcc5078c790a7513460c087ab252e1c9c9908d1d09ee13447a9853a8e4f1f2c39347ab83021eac16882e48f971f2c3fd82bb057227a23fdca33056a2c023d5c4f70996393c09a8fb50d6a16ec37b87aa84a309446c78eae8fe71b54368869926b51f86b0882708f97270ca4589308f731ad4a4447ab971a2b4c50782b7171a286c5694797890626aa3b4c99d090e264206cc0d92982479497b47659ec2395c2258f4e8e73399c0bc8e288ddb4b8415441819eca13dc0c088ae874725944ea82b7126d06061d181810dda135433f86db0cf2134c13993dd1fea019c02f8421079242a2393ce6f1b4605b475347219e361bd6769815f1aa917e6769815d1c0d0e8e45783a3030217e41394681ac5a5ab44d545f9a5da5a1446243a3874622ba205c5ef0be624ea1d1c2e503021bb436d82d105aa0e8c174840b1eca182434085f887470b540c08f6505d21a0427d8a311bee0f0c1d146ed86da0dcc20c45f9997e529c2fc4681878e13ea31fc0d925c516fe03196968acf0b344f9407586723d12039c07500e61fea1d1c2e5058e037c12183e31f9e3a447eb86d50ace1a0444285bf10761fd431f863d0bde0e8a340c0ab2659195630887e08c87049470745bf910a1bfa205ca3126090af68eb82bc83030aac0c04405942e0ad456e4181830222ba1efc2cd2c4d06060c08f6507fe13ea0c0cf6509f606049a683c921810676468892a83033d9427d8fd11eca16fc20592e3080a18941b986db099654fc1858643030218041ef94a7033a17a2321c0eb05d219347f64181ac26358c0c095e50345060614d8fbf030117e6b4985e88303267c4be89cb13ae06044e845cb8bd2509c0ce45bf8daa193c17442078d16081a2c5c613205915de2448be48a93559435a959e89a31354268837309f514167d387051235119616692bc88c70d943e59650871f16ec37b94c915a60e3c5c6445d8ba6176c32b438b8c4a0ffc1c59102884738246ab815b1da9106e7458d5702aa3822200c4011bd234ac0aa8e6688270b342314401880237740a88d088803056c0a78d1e86c708541b143cb8bae173c7e58650877b10a42df438f961e29e21aac0d30835097672a95831d0d09561ac83550ca90946128817302e236a2128ce3b02ea35b210ac35906aa196a003c1b304fd000e13780070d66000c33b86cf17aa175c2ef85cf0946128412e82550cae42ec142821508be41f4128425d8006139467340078006001c2ef868504ba421c267942f08be14c43598291ab3e09d212ec4eb0006001c250867709461acc12e84f30d9e4ea45e18e43084209d41808ea284bb000c00386770d663a84a17804d84ea390c36740078006) (ReplayFast.packedGroup 6 0x22bc17087e10b961f2c02647e185c2013433e86770fc222be00586ce8fc30b84026851b0f9704c433e85d70b9e19dc36786571786065a2e5c04d0a2a338a026c5cb009a192e5d782708133002417d85310a6636fc04c45e58e16266a2e5c04d05d1046e08d90c4809b339c17080030cfa19dc026812f0b961792001c49d0005179625583590d9d013633e86770099172e17085378a1a33b2261c00905f6177c2e783ab12e61f2c6064037806e31c40618c0488cf330c00443a5a7de4fd21cac1e104e10b8633e86770da1055e53c8c2f18ae055c618423198ba30cc602815918ad05460178151033f4f74139418181de1c1a0aac01700b2040a0a8c181005e05540a8802f252d055636c86db09ca0e520a8c155005e003c840815109d6067c06b91e50461067e017800f21020544272879302a20554017800f210213ac30284e5098613ec170862505aa172c138415182aa179401781811bb6054439e8605033d0e566328c7c8303055429b800f072a2e2c5de839501d6021c61c86dd264200bc00784fb143654441d28180872b1b74990800f0c9652bc26284f709f2138c23383952ce1192e01785f88bcb00bc27d8a1b1a5517760528a4a8a6f055403c802f225a051c0a180170f2634aa1f0c28304e209fc35c95d882ab00bc29b825b02aa1f84300800f0fc209c4141827f0d720f820aac02f02aa34222cdc0a5126514de01782e8874b3fc42be967109f505560aa802f0e410556475912c805f00bc29b85330a62175c0aa859b1a0604a482e91fb2296035406d8d3903520e922cdc15505b600bc33e8282874b14c429985ab00120bec16f8dbf17be160a12ac5d70b9e0952188c05d00b6247a0aac02f02aa3204b10818b1e0d0556017815519260b9a0aac02f0b9e175c16c86530cae2e4c44d835700ca05549ee84b3062105560178bd50b9e175c16c86530cae2e4c44d943525b500be01781550bb2178c36d82db1c9e31b465e817918aa340c81a84f9019e037423783da87430a0c2f2827e82ab00bc16d815503071aec7da84690505055601782df05b60b140c183a1019e4c8482e91fb09ee13ec61e8d0315f20f2476384c10b360e9461581551f7e16ca2cdc3d5079231e42ee43a1830600bc16d83a1286a11fa1d2ce851ca605e479643a1805e0b1416d82df0306166c27b84c109f647ec82e800f04ea1a1c27591030c9603541d09449074a479400f8fe90b6648a2325cc3d23f6417460f847f187e3f9c6818a090d721e922cdc4f709f60dcca428ec6830700bc16f82bf28f644b47e3814709f630f41d9859b29721dec0c18f09183e3bf40e98ca48b370afc01782db1f8e44b489343cf8046040a0cfc00f08ce067a0a8c42d02a1067e27c8cfb1956566a0a8cf8f2bed03f61e786250792526c32b40d988e211a466c402f858a42dc07e93dd005e067c859402f915e067c07e826901b20afc16282b305b2166c9ee8753001e280434393dd2b52192c6628d5114aa074c35d84fb2152311c1e483d3073e2fb40a8802e8c970b541c74231846218146a5459b8b36067c07e93dd0ea5166e0cf8ec882a330ec625859b02a11916322864a915f067c07e82c509d622ba485c3c9083100be01782790d76503c27d83d31acd22be39e8ec89103045c0908e2a833f0afc07e818327ba44b445240fd833e4c8407e82d9296a356207ec2e7033e4c8415f82c511023afc8968cf709d60e941d08e35195a074c272819f26420b1413680d9057e0acc3c984fb0952557407e838e9103423415f82c5056644cca88942d05aa22ba0cfc2f3033e57022f2c6b92af209d22eec46d09d508c668f84e683f31804a69419f858a514206cc19f01b217742f285d52a320b9a06cc19f264217948f280d900be003c854940b287503f663f890b191237acb4e8c3b01fa3b3a06cc19f0bba17942ea959b01b24c84a1385e7057e003c8968143074e51d42f385dd0d7622041ed84fa833f07e46af8d6b058a4f7450082e704fe17940ed821f033e3efc0e041f98bca357c6b582bf0bba17546b68081046207e4410802324e535b69ee912d215135460908d5084ab117c12a4d6b857e357c89682f29abf3b2415f85dd0baa1794a53814301d657026a5c7931a95280626084e4838f28040e34d59829e22ee45d817502de360a6aacdd502e23582041c5e9188e020a6a8c117024a38926a5c4f720a213ea12ac25520fd021e04384cd028923ae26288eb0dba0a9c68f48eb898a23ac2704d3f84fe417c0e04ca59aaa395c7ac8f4f018a0002485c90b1d0929c65388ca9194a37aa0a7ceb31bfa053c73d4d3b873610620a8cd4b02a239fa61fc8df250a30fa69cc65b261a195a661c333067a330a0aaca0911be1afc6ac8e8d02aa382a698c6052b4529761da8a5c915f22bc1c74d2b89520602693c343068235aa690c0eb0e0d347ea5084f89a270b7416c87729a1756dc1b48835071534260a98b9c99f7189427c4cd7a85a3e1a667c6a5223e1b12663d0cf214d054e0a996491cd1054e0a9815f1a4133167528e6d02a234ea656d0c31d4932a686881571cd105866148d0b1a5a05846f549fba1b227ec6964ca79e2a353c0ac8e82994b054c6ef4c9b9c0e3a240ab8f1a97d7045c5f54c8d91ee3afc7b24c898a0257b47424c7b8c3e086263cc5d521d131ce31288ad0cad31362af8d469897)) (q (ReplayFast.packedGroup 6 0x84af847cb84b641bc32d860126b519de9ee87e10cb60d4c185802121a5178607e83da8217042c13f4083810614a22d7c6bb271912c607791a9271a04420a7c3732aa5020e2588153225a13a436d84c10bbe020c007814e8107020c9ee84e909de44b42d785e08bbf054c35a87f28b5f0d4c1858021004a040c02f85ae8963054c25885288a8b0afc13944b189d21b7426284c101161f2c2ef935b0a8a053a0a9c4e90cee13a40a984b10a521314277893312fa26b44c7899f0d5a495c4eb848510de25a43a088390f661ef46228a6d05fe27449b089ca926724cc352868b07ea27048d19225124d270641588250f7a3dd42b48981084e12147678cb71d090fd64b683f512fd24ce92b864b133a2634349925f12ce1d0441b8705122a24e2437c2d1205e42148f3886e91d723ac4b8491f8bfa17ec493490f92f626dc8a389aa920b1a943458f8d29dd23ce985958082a713a492b84b10a52131426084ef02a5153616682cf14b1054e2a682b302a61cf4139454d8db6003c0a793dd0e7a23cc85487e1173a196c134854d05aa02cc7df959891e74f745998b6f05ce096c05948ed962a0ad452248eb876e25ba474cbb3148522ee35388ae8fdb336c5e844b7ac2e12da3bac0eb0ee91f361668b0c8f57343c71183831c3d18be3d58de88baf3eb407ac00901a203d2258c4b10fda175c2948083a7ba13a426284c109da13bc0418b9f0f9a576a041c00911be1b6c85990a905aa3efc1638fff0c5e081c2f580828baf12c42eb85e10a5122be308962e912b01fc98d466d976a19b480945e1a7ba13a426284ef0fc2427a258c4e90fda178425888df12f2275490285fb0dc220947ba88950a5112c62f087ed0a5213a426084b0912b13bc2b4898a8963002436d8fb51f7e1a8c27684ef112a58b425888370aea1c1434289d0912b25ec4d5898d1612273a2f0c4e90a521314260800905e61d0c00784e90db654842f082e691070dccac447ed8bae1b523f0d0a91a5242ca2efce1b2a420bca2ebc5df24ae175a336c2b90cd9175e274852909de130426286db0bad1f3690688de8baf4f7485990a905aa175c05947cb89d2131415f873d1a111bc64b382cb12a1177e27485df0cef13b4294465395960f9c56045dfa4ae15b42ef865304e6184c32582b30df220e441b87e70e0a2ed433b44b18c2613bc37c883709621c14342d0130cfb1a4c345899c8cef275c4cf88291359194e46f897913aa266c3d689a88c971a9480245f78bee220c733817b1b2117de4418eb08bbf495c2748529098a13042ef414f80120bcc0a787430bc350ec85445df89d21b6c17980a10baf3efc3d2414f85e6053c3a183fa8b9f0024007943a8b9715b437d904d0d5a269c2c7896f132226b410889a48a6f0024a1d453380122ef2298c0092721138616689688987184c30e898a896325f44cf89d508cf17c441d88370fea1c1431c91a321710fee16388ba87970ff462442598c3e09621d2c48922d50c4651d8a0282af19fc0ab42e1a046455c83842d780a6362a157c3f3169d069e03281a684ab00b482442318c2622520abc43505ad02666ff8dda81131a74691404d8bfa3022018c5f70f990026673800900b200c402b82310a36065a018c00900b20174026803109660024018815700ae005404d8099011108c60048f49009a0c440248047008a14cc66f8c53191e41ac6654157809a0c4402480450cfa1a142988533158e12c462788f311d223b42b88cea813300c4004804d005e08c4262910481133d24026831100920114298853310ba21c443188670ae23142018c04d00120c440248047008a19f4342853300622b1c0448519189e3fba044c00900621a1433e8ac700b201740268be48063143c02680090622143402e83cb00622edc0248047175e0262018cf49009a0c4402480450a6214cc4778905121e3354628400999da00c4004864a806f534c138400980620b84026802f006e055c0448f0d175e013400482fb0a624f146df89c882af172c018408985c2013401787e1006f00c4026867d0a6214cc2d5803705ba2f541404037806201342e78677006e1bc4621806700c60fec65782e10bc24e540ab8089055e0c0411884c282af0134a2881570a7500de018804d07f632bc170802f05be4e5429d4031806200dc09682e122960954018803705c201341d2905d27cd0e962e785d70ca601346784255806200dc170804d0a6614c42d5812d0bae173c8a5865681130b849b28088811b1f6c49a82b713a102264e084e0806f0ba41708031011a013401785d70bbe17842e7865705ce435c75f80371dce309c044403797ce00da046c04d005e0232018c03104e5023629885330b5600da018c03105c201340178037809a175c2e7865326fd00c6026803106b2247c0ee82e10a6614c42d5825525b500c62e785d7006e0b842e7804d0bae14c429985ab0cae2e4c0468ebf23f600c201bc6530f9500c601b804d0a6614c42d583a50bae173c32b8b9303c2070c6fd8631001200c42338c8b193e2f7c86642e185c2143c67642e18a6e0b823e5c04d00120bec6209621009a14c42998ad70f951f862eb85cf20011f2e02685310a662b92170c7cb27ba1fb417047cb85c2172e5d7827485c301342eb85310b9e14cc32b85ab19e1013685d85cb009a0b8428f8f9c8b970b84026867d0cee) (q (ReplayFast.packedGroup 6 0x101c20782a70a1e193c17382d51d7e454417994350f050c86168908522a217da153c1470dba40e40af837b0c8e0c8432682a5054e0b921cdc06d0106197c3a384d907fa487c1cd89b5130626dc44686848737020c287865f0e8e13641cd840d0822022c47447478cbe1a063c984e88cbf01b4041850f0d0213641fe8423136a26844c989830bde1a4c5c244238736108c9ee865f1fb11a063a387e10106143c92b87f3104a3dd434089a91336456c46f465fa95e22549ee80ef0cbe058244acc6100fe22540a2474781061d1c085c0830812100c287810b1fb22de69ee8a16821713a4a57810b16df4f74211410b86e6318446d810b2325225607584228e8f59f428787471fb24f7408882f3003a4b4a3a3c53124fe3182298c0d322d9042e16a8fc305ce089444a810b1fad057e88582e880db057c041850f09fe14c41be83fd08220e6c76a8f631aae048c06081910e8e1c6c049947100da02bc6e44b6192fe1c2c4c040d9827a3a2a004c00901b1060e00481828c8b0024322415180120542152c0090549107e004841e96bb00245ca49038012240a47cc00911f10e2e004838a96af00247da4b5580123fb25a9c00928792d3e0049524948300245204b338012346a584c00919310e4e004839295cb002487e4ad78012311a1aac00906a92b1e0048c9488670024219479380121e4a31ac0090c692a56004949a951b00248204a8b80124032541c009293129fe004955c88db00242364a7980125282539c00919b10886004822094d70024a3a4a5580123fd2515c00928550c860048320943700249914a0980124c92501c00925392806004932893830024993496380124bc2410c0091041252e0048ffa9267002465f45e9801217a2343c0090d0d243e2f7966c82bf020c298839b0a1e057c25a88e9828e1f3617987cba7ba3f620afc39b02bd1ec609c931e82bf3b546ab815f057e3c72334c1b72015197e0a291eb00fe325a298c4b509d103f620b841501170b4435d82e705020a0c0868e908107020c26c808b0cbe26e407e84d912ba0b3492b89b7040e17f449740fd8a5213644c9869301fa260c27e921f136e15a441b8705244a24ba07ec4d90a521b744c9869309e203f44da85310f6103f626c84f101f9197e045808309b20aac33489690f9a1f2c29489d70d4a267c32f91f512a6252c10d47cba43e1f2c4d647cd8c3e184c4a991f513a91f2e4b4854b0f9919a6155808b0cd21f2c21491e92bd2259a3e5c99d12b21a94345813d242919a6155808b010614a4334921f0f1710a438595e912b519a626c89590cd2266c33d922d01f919a609e83c48cbf275c21489d52c5a20e441b87bd207a43ec91f898f09e226b42428cb71d9d03f6004860509fa03f41b494a10c4a440c1c59361083e1e2c60a40fd8012181427e8d0b0c4a107c881408b91d2020c26c865f01162f6435280fd21ce2d8430e82ab15ee3f34515429b8d76437a045c8e90cbe03f4041808b0a5204e4278890f0fa61f44852883d053647d43e5962d16a62c5214dd64705361bec33486a5162a4924557408b827223a432f80fd010614a4278890f0fa220f4921908b126658b42b4808b23ea29ca499caaf19b62fe2487d31f247e2d5a32fc8e901fa020c32f85288fdb06ac336c6bb0501197e26c84f10cbe30d433691f524be1fb44128f7524862a4c2b48a6a8fdb2bfc37282b913cd19b661a87ed121e17bc309866d04d620941438af4921f237c5ae8af305722e3a3f6c08b202620947ba962d2486422c3f68a928cbf04e432f886f120a1f7c8fa924324be2962474d22d01f921be09c8fda81fb020c92b80fc87d320541f4465f920a16bc46f40fd89b214a407e865f17062ea45ec880117ae47d45158a950c3e2a7c1558af690031214b1683bf10722f343d987e70c12003cac3465f8a5203f432f813910022dec5dd8bb9247e1a948fa87d12c3a2a2a400c1390d5a400c3e987d1214a20f491887cb23ea27845d9925f14b51f2e3e990a5011623a4589465f8c2604e42c58b7b17761a94b1840fd89b213f432f8c350f6203f45d38ba523ea286454182bb2bc103f600484d9186a1ab43e5860521b647d42b6880110de12144148ce11d9e3e4407e81751b8521be5148a9312c64a52400cc3514ee2834167960e8f97237c0458b7f028e2bcc242968a8f63404c4128f752c5a5ab45d3465f8b5e04e448288df23ea1ec45468a1f0cbe277a3d8ca7f16f2197e1678e488bbf184c30c8bf68b5f04e41e245318a621a64a5f82d10daa0b9c1a395050cb2089c5aa45319ea614c20a9c35d18320f9c3cc87a10775020e0a984e9288e16bc0a9808309d2497c2ef864b05f614a4277886f0f96192c43783df0cbe26b44eb899f131e31143d8969a8cbf192c127868b040e4a241fa85fb1072197c4b7424f8c9625ec4b389ab131a25442fd835d2d3607ac054883b1002093c30d800f03562724acb89ce90df130c43786f891d71be484586ad134d21be41d88370f3a1c1443788eb12fa263c60c89d491d71f84829486f92da266c60c897e8b5f13b42d747f38dc21a1490247618ec21a123f0c5ef0bf625e233bc705207a243c90088ea8bc3002431285d50bce17822e3c13b0b8d0dde15c82bb13e1020e0418528813f008401383771025020e041815324be44b427487cb09de19dc179809f0142) (ReplayFast.packedGroup 6 0x40bc84285f703ee02b211ec6df09d2345c28c850d028e3f640959129286a0444257823d114e285c23e8b61130508f600e871d047a02bc3168b4c822b036428c850d01ae1b7c68b82a709b20bc408a8321082a3182178c12b24fe04442578023003a0d645098812822b093ca9e82f11a0e345c27f84010c7e105447d9439082e045413982d9074104566ae81151b3e074c01d8cf51a0a503c1448eb50ede041c16b8cf8882f096c16a88f0882b43bc8c944018db61e0c08f82d5016602b4312801f104218040d48274854f341c68b85190a1a13a48fa8401054e1e0c0a394e105a234fa153cd1702560444a2982a6880347d49f580b310324d8430b42f18db604bc31a92ed08663da450984d6854f1464a6b84af07620d64901426b854e3f6206bc0d9094a129c286849d0a321b7c13586b50dba0b443dc94bf05ce2d4c93f81111d221a6483b902f004a035c9f08c1509d109ae17880d9094a129c21586b5093a146428684ff04d6051c2008ed51eba33bc0648635142e00e470444018d26404c4128f752d5a10043c589a088031a4c80988251eea5ab430985ef080216bc56f426b85e2184c2f780d9094a129c21586b5093a120436d84d90c6a105c163841508f220947ba86fb0cba1ab4567826b132111e62f786e7056609ca20ac6130bde1b7c3499013105620943d98f750da61bec33386ad087a105420085cb1b9d10063498b030801105655a87db05fe07d4571440184d62932178c41501b21294253842b0d6a127428c86df080212d427482f10dba0b443dc94bf05ce2d4c93f81111d221a64817802501ae4f8460a42f18826119c17885e488cf26a44378ae685e304e45868e490b6e17041788a568803105406c84a7093a143420082d10f7252fc173927f0cb217da200c41501b21294253842b093a11e4200899b15b22ddc2338a7c88f32bcc5d289b51522119e15c86ad190e3ea49184401882a036425284a708561ad424e850d0db6136431a84670802003c5a9446793522b9c59a8a870bf610e2200c69308561ab42008965129e48c441b8705122a24da200c6db0802119626388f888031e0c3a1840088573f5c8764423abde003220ac0d9094e10542c98423094a419a211c5190da9105e35a800f16a64ce220ac0d90a32129425390670d9219ec57290ef140209d4208c3750509102616596610cca40821facad5262d0dc631491df27320c9451f843106e10e6e3099674871b4be44d9437f8ada15d427a437b8be217fc49b410b95662b042428ab481b301b49d580d881fb3f4c664929a81b301b426f84db01fa143c085814706fe0dec4aa80d912e10dfe0a382c52982342207ec4df09b603f4085837b12aa25b4aea897086f709bc1bd89b7136a25744c982cd0e9a2eb44d8437b86f60dfc908896486f70d84309837b0d4a58b47dd883712b240f484a437b8c260d841378967133a0b34ad891830f9e1994b2f89388217136c66040fd8a52137c26d810b225a03f416a82c505c903f629480fd0d4a0dec1c6861f0736104c5938b3b2ba21bea1cdc61f0d4a58b441b903d1f4e0e6c55b853d13f10e6e25b839b085610a42788b1e871b291c52f8a63026e574a1bdc6a507ea187c1bd84130df620dc81e837f15e63f34513437f86c24194a7284ba86f758b441b903d06f658b441b8fa710721ecc41d87590fd217c435284090d1e556c20881370eda0e346358e83056632a41bf966088232bbc7e982b322a6279a204c61f15a23f3450643f58d4a0fd42098a7d29962a421fad62d107620dc3f4903d06f629dcaad8bad151d03f613788df07ea29a45608b3d01fa1f4c3e890a5107a204492443f58c2609bc1fa85f10c2609bc2048af5026e07ac2088ba709e22d7c1f380a906ba317c3d14411953e28a2204c5f106c204e425d87d1107a48c433294df15b62ba4278865315462b2a1faca591526171c4ef439bac621ec458b437b86c2424a085c2c109be4a6c168904529f20dea07ecb2924822cf2045d5df100501b607e806d0106143c08589b909b225f4045898f06ba0f8c92b89d70d4a0e6c877841112a50e6e4eb898f0c3a25f44cf89d52c5a3db4233408b880e27542048403133e495c4eb915b135a0fdc35d808b13a24e344b48575062a1192085c0830216143c26c842286f74bb40b0410b8d02495c07e806d0106042c26c840f17522e0c5ec880117ad042e92b80fd0106143c085837b082e43bc8a884e90db60f8c1cd918118c23ec417380a10f9a131c2e7439b96a22eec5b88aaf0d5a0d74208437b89d259f492f824f06f646041ab841d0e6e0c9c06987cd096231821bdc8df17762c543098a9f14890a9e8c98c60849f54fc04f40fd81060e6c127840f09d2143c07e809f054d0ca6807958081fb020c1cd824f081e13a428780fd2a7e0a9e2168407082a1aec9c6847906520434334424f8106143c1cd840724ae0a9c1bd840f082a193c04f830b0c96093c3458fd907ea4f748d3424f864243bc2a6824e8c9f020c287839b054e131c20385310db631842e78c9688230b3c380437b81060e6c203850f21de0dec8a88b790f050dee041850f295e101c2988b6f18c10c867f1902e854f495c041839b00da103c20382a71342260c3568677106e5602153c50f080e103c153832106f646045d38b5f15ea1ab415c82cd0e823eac09b8ac486f7)))) (q (q (ReplayFast.packedGroup 6 0x9dc7358e931bde3bc477780e70e561dc405742779f8e3bf413b82d1225a3bfa13bcca103063bfa057c11d05660b8c057828884670d5c55240ff83ae03fa117c5a900ca3a720e1c0211c1907061e191ba80cb061c0328d011cbe3bfc0e09321072e3bf42628774838301940c38e5f038607040c380651a02397c77f94b91df243d42808efb1dfa50bc86b8272838700ac9908d34838301947198eff030e397c680807f0d02199c0c887450f223bbca5c8ef9045e00f45fa8ed90e92010c87a8ca1218a1c4c0e181c71e02066c11990e5001e070462683b304f2153c77b8a6b06360bac014422f86820cd419d8efb1dee3bd40dcc3d308b646ea032ceff00ca11c42348ca116ad02be13b81c680cb171c650811100ce019477c80af07920d542878efc815f19dc77d80651df202bca1a8eef1bde00b4333826d1b3a02ec0ba8ef304ee071ca0740af867a0cdc77a8ef705de4b92032d4350b8e044433b8efb0cce14041a081b9004201941368d9d02da05d47358ef304ee071c2e0869e80cb3bec1a0850101923bbca1a8def005a017c03280670cce328405680af07660f4c77b8f6b00820fe4117827d15ae17240eb85c51e02003c2a185350b6117260648def005a545c862837d0e860e5a1fccef700823dac1078efb068201940338edf038e1c5c1fc87510c6206c474b92570b6506e62e3811100be01142e48ef302de05d47358d9d00fe1ccc8c981b90051172633b8efb06821404a1a866704ee3b7c0e3803f0b921a7e0648def005a0e5c86245c78cee3bec022818701de39ac0b6816f1b3a3bcc34f83c91df2140413d85c701d200946508a1b071e158cb4f8699289e1b5234fc0ef1cd605b46ce818701d238d46f780f101c6007401286771df6011465080af00c6034c77c850106821a7c22484710f863bf4b4f80d9061e182c2b1469f808a171c27d4677994204ac33b8eff1de6502c2e74681816e032405783c91df119de0b78e6b284a3bfa333c1211ddd17262e493211b3917260c380a302da397c7358eff01de170661c8efc8b533bfc2888efc842f31a46b7417f83ce091c10b414b8276052c0bf86670cde1f44a6685c90b8246120e8c6272016074432b459d832a064c03543b1880e44e2148c0452151020e32883b1292a103c33485a90cee020c24e805f0cf61ad451586cb0b3a2d4c1484083810614aa33bd4951f36203c041466994761946022804711c90ec636a840f0c0a1944b2284a7094a419c12f801b1b620ec4a62830e8cbf18b43158ff88c2f04f41b2869e8bcb036429245638ac616ea20fc41f2a41158e37b838e8a6b443c5a9406d8a22143403642a9801e405415443ff808a4472154c2bf05510e3e1c782ab15a50e2e1ff8a790c0a0db49de85350716158c279883487770eec3d38b48871f0b341c78b890c26283c0268b8d04de16ec1c78b89059a365441b8fa7141e2ecc4ca45a79b9e45dc92b85a726610e3e2f286df052653244ca82b90c2e16ec1c7868b0dc620947ba82d525460b3460546178c2e2e1c329c5931b9d185e30c86530c2e283a329c67b001e1acc36880030c9f18d4139463f8006495a30bc995153e2dca2f2d3ab1719172e8038d868a9b4a24b198838895b172c25681f10a9a4e1c59c44ad92de2ad42f284ad0fa642945d989f68bcb15349ae8b38895b153459c84ad09b62cb49208b1e8b97172c59a8a610a9a2ce425689f7048e09bc5d68b3716624cf416584b11569172e2a693ab1671171e06c852a8a9b15344b745af8d161a94aeb454d8ffe0aac55a453d972241bc1e08a8a8a47036429144ad895a14a427384f71ec912b64fb896f0a522ce425682bf0ffe2ad2256c4ad156a25bc29487ff167112b64b7852916720aec46184ad1fba13ac78c44ad9f2e29844b7852916720aec53986a3095914a61378b3712de2cbc9d58b350c2629bc58f44f588522b8226ed08b26591326352928909774ae489844b7a0163dfc32b4235859a08d2258c1671981108e49e84171292108c4a3813d07be11544a14479927a108c47f89468847105c4a4893d08f2108c4a78923056e254c13795bd12a224fc3c989450947121c8b5442388f224f49d5842312a5128625080030946305a23cc479202224f223cc8252772254c23c95bd127d11e6137895112864eb420b83a51291105e49e82cd26ea4d4420b894f08462e8220bc4b1026a11e44a084172762251223cc417127a0b3423c89470db64dd442284ef2ad614d408a891f1476081c4a844b1927a0b349ba89432592248a23cc3df082e251449e813d26ea2c2c856892288470adc49144178f26251c9ba922d12a21a94933437786ee23b220ac66b1399100600786b3242e1b3c25190ea86bf126c24f8f7e85f31a2c9d141fd825644a425781fd06b2284a178c50d01b10a9e26e8e8a847b096c83782d5037e08e20fbc8a7297a45a208ac0d90a32143406b81f7022a0c84a0f84c9098e318419082d11a2e464c11e82f92a0208940af411581ae03640fb85190a1a093c08a941f18c208f668b919322da0b5458295ef029d045606b80d9022a07dc26c8d170a3214347ec812b225250d408884af0046007421a835910260274b3285db224617dc13d91b508fa0d7c179898b131a15d44c441f79a2e146428686df09d208f40fb941f2072318438e919322da336c21141f785a2) (ReplayFast.packedGroup 6 0x93e000824e81af000406b4421800212da190c00106410456000811481b3000406c409f8002027a1dac00117dd0dae0008d2a862300042cc430f8002167a183c00121fd0b260008a6485230004188420d80020832134c0011c39002e000800a84a30004610423b800241da10bc00120cd084e000830683ef000481d41ed800240c20abc00102ad071e000900a82b700047f2415580023f3a0a2c0011fc103860008fd6813b00047ea406b8002203a02ec0011f09016e000881a80b300043fc405780023dfa024c0011e790116000836a805300040144043800201aa00dc6110aea22bc9d08638802f0a041ba8acc802b17cc0bf40138d1a201a000c05900ae016c02e8cb10036004c02b800100b2065c00b9105098a005200dc05900ae004c0cb8290802b040c1878017002a2a6400d81428027004c02180452152004c134401b861e010c0228a991ac60a8c12840138002005c00a851102aa004c0a2830f0086011423f82db1935004e00085170a22145427684ef0cce31dc464400180ae012400a809d0002004c07081f7038e318c28e8049008a11dc00d805d02aa0c2c21d88d481c30004009805900ae010c02281970f06055407094af02b5000602b805d000207b42108059061e065c0248045013a11dc164818b11ce084c46541ed838e07b2109c09d0092005c00a8043008a370410b844b1b6e05dc0be8e7d1c8e19da0f6c05d0002015c0f6841d0092011404e8477002e005402188c3119223bc10b83e71b7602a40bb817d11223a0438a8e6083db005400b9079028a13420e3c09d0d3d0386022804301c102760e3809d00b201742598c6f0955027604e805d00b2071c9bb84af002e005488d82130285071e00a805700b201140218017028a1e0c0cb851b008a010c00a8017028a097204ecc6300b2015c0cb851f0a36071c00a809d003601741858f40838f01140218c6100b2015c0248043032e147c1ec847d1181053628a80478a363d92000c6510b8216a402480470086011422b82dd029a1454288851703da01940e380bd1eb23d847a78e57076a00020a6c4570b520b742e085c50a3e196c2b6823b0902012402190f9058e053423e88cf111e1a945a592b91731171622b85a9061e0b6c2e0814d0092011423b85c50a3a3c7415d866710f9171602485c1008643e4024804508ee010c23e869f1191115e2e085a908ae14440218045224d115e22b85a90b8a1704024804321f2274c44788910d3e50c423e44578b82005c00a8043008a115c276814508fd115e2d480490086011402e847728b6449a134c26922090b2602480451d8238a47668c67219509a61348c6282b70c3c00b80150286010c02287270c5e05740ad82a30f1909a62e38290829b05341688b108427011ca5f414da756221c9d586d3113e0c3c02b8015013622fc15a81eb002e010c0228143026e0b2464387790eb21d7c10988c7029a234c05492071aee33cc6bc820305b635d46b9826908ae356a109c30f00ae005404d80470086023ca9b8cf304263462369c2d50b891b2e309909a89bb5ab426e40118022140a34fc049008a3d8c48b8f508d0323346ca4677809201147918e3d08963caa333c049008a1d922e4cd7f107517160238043153512eeb1686a5097511e61669058861f11e443b82c50b8a11e443b85c104de21c458882c70036010c022805d1fa640a442d8863061e213c17f874d1ad221b488284db2c25171658882db02aa09ca2e0c05900ae065c2d4cb1105a2005c00a8043008a050c85444d1808601140f68e5902ee3a2a23cc47910da184c58882c70dfe20dc3828d2510b511e62d485c500b2015c00b8015008601140cb878302862e4423c82cf05a213422d4c0490086171487c8855008a17043c18017002a050c2e280470086438423c82d10b51170602480430b8a43e442a80450b82219c23e8f510a3e0c5c23b885c8b8b17142e4805900ae199c42f867710ba13b40cb46778b92061c33b886123ba216a33bc66710be17240248043008a145c1008855062e1a840f68e4b0ada05f432d82dd1e49199e35591e110b517260218045215244142e3c4c5008622aa2e2c5c110cd0a4602182908b8301240238623258115be2fe8b0f08f110c6352937d1b290ffe341863504e90dc6911904b03ba1adc314957d254a18340de8431093e2f6a086d223209607741ff810d14ca0dc211fc56f047d16c605287968777187405483ba8b530ecc05a88428abf0dcc1008625152a43c22acc51105e115263bc883b0afd143e09080c7122511ee1af849f0936419cb2685192105116e7598d891cf50fe60678af887a30a945aa43c38db2180c54643978a6a15220f9c275242e19ec31a41bda0b606f20ddc56d090246aa087c6bb212e06fc31581bb03e640fc0879280845f151c64e8b5683db36840238d97008a35c408b81c9045e05546b081ed1a190c6e08b940e845f01146b880491b72112c6e184490ca22d62057c341024a1c5a032c0651d3a02bc719822f06363a3c73581791de6033c16d832d95f209ca18dceff1dfa0c6c0328e9d015e08bc262912d28a2138c160826f229a13dc66b847a86373bf40328e9d015e38cc3bd8d9d02fa3bcc168912c85d715641e8832c84ef0d34626855f17c1039e1e48354815f04a41178197015e0b6c77982771cd6033c0bd8d9c815f)) (q (ReplayFast.packedGroup 6 0x1b0440b8815207a1c147ba91a302fe057c278813e82ff1a948fa820c82bf25c487d896a827f0dc4881908b12ed02260d9808500361a942cc868f0112120423d84ed26ee15b43608c75103a205c40a87f10e0a3dd48d1923112d6108c1b8840705a612cc4bb40858036127c24d80570112127404284ed085a04fc0af945b0a3e1174267413f885a13b47fb84d70a321172042c01b093e126c02b81b30d4a16640bf8089090226e4042897d23ea103cb488417042e188c918856d13a220ec3f887a903560a6a042d61b232a108c4e586010a79006e0d986a502fe07442769377010a2754718813f103a20543f887f51eea5604918898f08460dc41b9862d0036274209fce3110e621d435285990d1e120427f86c50d8215d42c289d1046a42f4365850f0389021604481d126ee13b424e81b30d4a1664347849f093612043f080851f3e3dcc28d86e1104a3dd4918842301c2057a042c7e10d4a1a3c09f80850652262a09fc817102a1c147ba91a32b0225aa042c6a50d1e1b042ba8085131223cc4bb40858d1e1a94360856d0d6e08e421180e105a646fc315931d04760c8c042813f005108e63528761246107460e881b30d4a166434780890dba12044da82390d8215d44d986b70c6a151211cc2c3136907460bf81b30d4a16643478481047227540e884f106e227442ba86c105870a1c40a41d18b3210a40d986a50d1e05fc0448481131e0d94ac08839106e1f9c81e86c1097a15d409a89d10d6e0b440e8902f0506105c8f3845f108508e62cc922f036712740bf8599093e126c22481b326ee26dc214823900ae47d4b489103082e188c4c682cf1162273a11cc9d711be478445e839b0d560b3c16141b3893a05fc4eb897b0b3202248d188251eea0b440d9420da462105a0d9d2432116108c58289ce82ff12c4044c17f26ba1274044817f060e105c36c851b0a1a136c16781471e663f6422c85ce82ff022411a81b3093a0c1c20b817f13aa275c4b4893b131e0b2c2e48d9482ff12740448307082e06cc0bf8965168624da0bfc49d011206cc11a820d0b321a4c11c8307082e1adc205831305661e4c13983df0c6a351492185d9125e05fc41d4313961e0c7c2cf8954860f0b5458242398986262c4c6892912ae102c3528296841b06cc24e8089046a16641bd820d234620b441287f51eea08e44c5898d1252255c3098d9516860b1c268423986ba16648d188251eea20b43fa81b306f6022424e856911be259caa584090ada4be4211420d8366127404482350b3212044ea89d712d224ec4c7868f041908d62788370841b074420b88b30596022a0e8d2f90ada31d20dac2cd009906ce04481b70366105c24f849b00ae02243119691038e30440da8955124e2d0c4be41b58b32127c24d8057011219c431181c71822196c2b684210bd611f40d98417036a25a44e581eb0c3e14b480c87e30fee18843c983610626260a0dac1b5168608444b041b58422160a0d9c49f011206cc0e3823c8367188c2cb81b52425022624f849b093a022402b81d10c4e06cc0e38d3883670b5431381b304720b9c28f865683a3074411a8089093e126c02b8599082e083410b83e3080e147c207830712ba26cc4c1897105961a9c1ae8700860f105c17482b3060d0836044849f0936015c10682e7032a2a94336420d841a0acc2b6841703a2166411a868f0112127c24d805709020b6c183831318ea260a189c49f0936015c2788407220615647c043078d4a187cb0d918b2462255441b9103207a43ec4ab420d8936022424f805705d20e5423e41d18112127c24d805708f613b49bb842d060e180410685a1061e11f40e881c708ba135ca7c909c860f022421684ed08f6127c24d8057093a4f0c03081e1060e146422e84d7285e09d2183c4ed08f6127c24d8ff7285e0c1a11ac089093a273c3c9849d0d560c4c4bd89670b3208d44db4313893a127c24d80570b3247d49bb91030de226dc601898c8113127404489cf0b3a49bc189459d893a022446f89cf12f60c4c2cc849d0902059c5d689b713921bcc8794313893a275c2cc8793236226da044c5990d1e02244e689650d4e0c4c4ea859d0fc20b34827459da6ee47844da4313a4de02242cc8965139a126c24e89790b3a467418985ab138e15c417f8f3e8b3b166426d8235136902262cc84810b3a02244e886a524de25dcb1a8bad138902262cc849d0b3a02242ba85990d1e1204166843081131a3c240800f12d21f6c353857522e224944aa86c10be658d440e89610fe21fd4044919d2a961d5c6eb850d12ae108c316801a8b3f4ddc4ae459d8b321674352879323c226ca2cec4811151166624e899d0d4a12042ce859f133e1a2c49585990d8215b42d4899b0b5e15d415988d113321b7435b864e8b33205c40a8fa70e0a3dd448d8b990b3116a624f849b00ae167c4cf865b08f6101c207899312fe410c4b6459f890212744ce859d27562eb44cd8249132d167616782cd0b33108c7cb89588ab3015cb2c4371864a0dc2291c341068a3d1a268c10f084512dea86941f086a5992259c25b20de196c44b8238895720241e540018002156223dc00108f50bc600082f0894300042f2447d800216721e1c00107850aa600082a888af000429141d180020742036c00100d910ee00084a088030004200442b800210aa1afc00106bd) (q (ReplayFast.packedGroup 6 0x1b544bf856d0da2084434c8986860f0f9c4c78307062709bc4c6430787ce263c18389830c261a947dd897e860f0df40b383e485870f9c157cc59055b468c4bf429b8fca108a148cb651385099620f83c71a7508ee68a8cfd02e234b2118c1f113524eac1184029886a00a2118c92d12b626b415b81f1135208c44d582398d1608d680e917c84630adc2b78add20562692101c56d0da907c64ad861303e226b40da892c83e3256c16281f104e62d9407b8167205224b44c889a11fa612b40f4820d134907c60f88203107608c45f98423059e1d7c35c892d002a49ec314898083e326b44c885ef0c261a4c6928bab105a209435587f51eea269c8579243058e0b34211909703e2256a118c61311d620e43f389a704de26ac4808990840758b413789aa8247306c1f685f10c261f5c40188250a06142431e863923460d1409180c703aa4a1a0f1c803101a3dd43d08709222d073628e80d8830b4be435c928120b655445e3894b022105fe3e7883b206612e20a2c68f0d4a10a40d687af0c921102008c8df133626d443588690d4a12240c2868f0852004427a40138af6004c9ab405b8846003c0a28a4d00b605fc52884870d52073452d93ab14ae41c41df883914a61ecc3f386072b0e292a0e6c1cd02fe294402d8145149a121c283817f031629420e6c05b0d161f643828aff13b106deb0c87da82ff016c0db8a5b0d16051452681cd14ae078c0bf84ef149244d441c88370f661c148af8a47089e0bec6228a4a82ff051452681b702fe296a0f1c423036e078a0e6c1b7039a296a0f1ca4f028e04e4b59806d1d1507362f7805b0d1605145268c590dc106de007805b028a293435493ab175a45c452b8a4b14a62ec4523417f80b63d9408a851b22b6292a0a2c14514b605fc0db805b0d7a073452481e30bba016c35e814514b606dc0e68a4902fe078c5288f9f149e180c318805b0d4a222c444919d0dde294c3448a4b085213d48ca8011835a0fa400841e38c06596487181e3233a0ec411a93c282ff051452d820314a2137c52381b7039a292430190e30ada45545278a4b20ca12443e88a53107a05fa101c1cd0892080c30c87db2ae215b402d8231058e13245254231839a292427f814514b61b640c181bc8407108c0c5820300b507360e68a510476016c30e82038f76292a0e6c1b7028a296c0e68145055a296a0e6c23100b506de0a28a5b00b607340db82030463136c5278bc11495080e101814514b6016c52b87db0aea1af48ce8580836f016c52b82030fb615d40db8a508407073452b805b040629442ee8bca840707341018a4f0462292a101c6b7040620ec0e68a57028a296c26d93772106291c2ed8b3e84632f0402d4203839a15a402d41cd839a292452b8a4b00b6051452d9155149e184c35296310845073602d8a5714a207342ba81b6839b294402d8a57089255c42b681b78976292a0a2c05b0d4a051452791e1149505fe1328826828b051441b870500b61a2c91289d8828b016c2b48a4907ee209a02dca5904de296c0e68a4b0406295c91680830cd2293408a8a47084e016c203843f036e05fc6978a5280b7292c1018a57245a2934213826f14b619a408a8a4900b61f6c18b91652d360b1c118814505cd080e1378a5b149617bc11c8a491a8a293c101863120b244d4ac0908b058e293435187db093a05a40fa86d5068e0a0211cc26f14b6276c41688250fe23dd4b568a4d0d6a13c424e86d51ea611d4306856d062a2aaa118d22d0cd20a440db41cd839a292a101c8370e0a276a0e6ca5904de296c1188a570bde2944829882f0e12073452483eb1f7a108a0e6ca5914a209bc52d86930462295c5d586ab0fb6184c2f79053104a3dd437f8899149a20bc3849063105a1fd43f4888b11120fdc19292230c52293c2b6858f078a3dec813966d14a605bc1ad836707c60fc41f9853f0a0e0f6c0e6848b27d60abc1478767040634da118ca5904de296c5288239298a294c34885f51496414c41292370f7e3dd435687db04621bfa11cc26f14b60b1ca628a530bea292c11c823b8316108a11cc26f14b647748298a4d104a10ec7ba948d104d085e2b185b10ed1083631987b5088907460ec827e838b1aec5ab41bf8f7a29b20dbc1150a5506ce0d98a5f038a2ca47cb8ab305aa07441668d9510761fc40db8b2b058a09cca7881ab037e55dc59241c584de07120dbc1b314be07443098f97156606d44fa41b3836e2cac4fa8b43036506de0db81d104de2ca42bd8bad164506de1558ab303d60b2c0e881b7165609bc5948d9510761fd43ab89f4836f074430985ef036e2a020e8c1c527562c9a0e2c2ab15662cac3ff896c836f0ae44b641b385562aca0bfc6690cb614ac0a2c26104be01aa02dc6690b2606dc36a814500b6149a00cc01902bf0b1408dc11b00330aac00c8ad082374d7408d8a0c827f17b40af411b8556046c1378b8115a204fc5bf817f106e3e9c5d9899282ff0aacb118ad082bf15ec666962c827f4eac08dc4e505562b4400c826f09be4eac5c08fd316fa2c844c982ab15a22dfc2bd8a0d056a023c78f8d430b7e0282086c293059a04dc0a38e7a81130c942788235021a11da00cc0191705021604284ff1af6380428d811b1d95006e00d80858a32144c7b2401b811206cc042801b093e126c02b86a50b321a3c24082170ada) (ReplayFast.packedGroup 6 0xe40258d43017203140618da51e2a3bc41e083c90a2e03d426a84f8807300e46a1804b800a012c78d40399e063c5c0928169024e39cc002812900723c4c23781190f8a50d401280e31bf24b9478a80e904060e0c788824d04a64fb2074c02b1e063c5c09295cb049a500412994471b4a1c441be94b0807305a4739802b1e063c5c0928127000a04a4a058cb500820cdc01c8f6f0e5203a4a0b8df881d30714a1a403982d239cc03881271e06001409481d303ae03a41298ef11e3e00e40aa8f1482d305a478d416f81aa30947c1416981de1314376912c824f00149ee8df91ce6326c863804b81aa337201ccf112b963b82002c0051e3613fc093945f1d56001427f8039224a3c6c65a8e7302da369407a82e880733aac65a812b284a39cca05816f0b9e3c3a002c2911e26049c755822303aa3c0c09081691e2e046416183d32802236c96e94351e22572c78a8d430072012c00242c385223c4c0b48f1702323aac093822303aa09b4a1a803882d30a4478994251ce60d2c0938eab02da50440b48da4852307547558291284a39cc781816d02de50446d28f0f003a125c2c480648523049ca1a8f17066e3aac020822303aa00e66fc80392b960a44129cf03039e094a148cf171bf200b46da8eaa807300e4755425384a63b6a111c0c9018202ec78a8d43275e3692093c469196a0712074c12701d232d40078b0883ab4f7453885f902c203bc61c41198682088c9728f1480ab04642258f111e3e0ce4015803d03aa3bc4161830508e61e143c08791063a0c642a785510af20ecc771829100a90b0e01e8f1f1e22112c08c848106720b0c3c887c12bf61252161c1d51de20ce4015831d0632153c2a885710ae60ecc771928705234ffc05c8da483ab0ce401580c303aa1c4438792870f0e1e44182857106390a1e05d93211b490116022958e84a73c0c0e481d71dc63d6c78f424d808209b4a008f12847f1454754422f8a86238a111c337067a3c4c1778f10842309cc00781df196a03a407580ed28aa0894111847e84071c7c97341fb83c2151ca5641f18d621adc25741e386a609c411781e10a8e1ad4a2b41758a363e1a02ec1db00b903d6481890b29aa0f241cc80f482d30094a02412382460a444df86130556257c0da8930829315b43ae4123a06e14ec14981230292268a091c38f05221c2c09189ae82931e4c4af82cd15da051c4d78b65071e139491f8e870fa213e441e90a3209a26f2091c44912be0b3433d8291071e109ca6289bb0ca626f48269165062e26141c58dcf0b4e25cc2b682b313b90216108808502a6048c0a48169208626dc0ba842303c6243c2b68575071905d60a4808502a6048c0b4904302ea078e4028705234600620bad043116624ba0b4c61513ae26e43528fbb133d05260a98149133e054c0a4812313ae0df42f88211010a0d742bb863112760a44352861502d20934211814119b60a1c101908282d31e4c2f882110246054c0a489d7010a18541be85770c6224ec4b482af08460a444d6919904062744a3e94e2829302140a486a52b0220ec41b87f50e0a468c7be892b033a22cc2294149824602141ae8615042217c44ce91a3105a20943ce87f51eea0e2431e893903f6288c33295808247054c042835d042205240ba899f10ae216482183bb1326108c091908b08f2266466d8958824711241ae861510763dd43d3812307720e3c18a816882eb05d40f1808502a60d7410881f104a6272c11f89d084a71a4c54e8253138907c61be815309d618c420c81490d6608447ab8cd109f210b430541e382921acc042821102ea0d7430a85f10776108c3158b3f105a20ec8d186ff05220b1c0f1810e82eb02140a486b3042212741be8631040633a40ba4149810a054c1ae821102920eec21182c32d5a0aac0f842c3810a0d7430a8211058505260a489ac858720ec41b87a70fea1c141dc890f23460c542b68911208d05261ae913502920eec41d89d1168a108a143c9d10aa626b20bac6150be20df43188f592cfa28acaf282fb2b66525c34c879f0d9a20349c74153858a09bc36f80850c2a084414382c30522267418389c92d2a0bfc3cc879d02a63dd43ee86ff02ea3ee2183c6df0522267460e89ab06ba18541be869d20d20e14271883b0a6611e44b342c3a926136c4db899d1fa643ec2e589c8850f08441be8631050e4d74101c20300023d72143c08506ba18541088287070a0af641d8568850f1b7c1488085050e15dc4cb4287aa9a15ac40142038832366c0e64085810a263c1898929050e255c30982110be20abc1018422855f0b2c123868084070a1c4ab82110be2080cb368803055b3dd4b1142878d4a184c042898f042217c449482c1057a0936123863d0faa200a042c085131a08442f882ab12ae093421182032cda20143828f7d056e24a2126cb431251080e2b6857525f22622042c211050e021424e82ad105a1fd4101890e810b2604143861310a6214410885f1055e243c31e856d03aa090c36a848112fe468c349842710561ecc8f78441067e03dc042824d12510abe356861326690a1e143821106fa18c49ce4287850e0abc4298851130213b44c281231eea42bc8459243059a26242118cdb12ad0a1e4c191f112fd08461f38211131a0b0c143882485870c1c1f382ac84230f9c18382c313020df41f286b3093a))))) (q (q (q (ReplayFast.packedGroup 6 0x1dca0fec26127ba5434a298d1282bb047c16c803701b2038411094b5285e057208fc03701b20d7c28c80e10442096c12f811f283e50bc1d0411f8bee047c0fe8fac844300040a8421f81c20b9a108cf410365080ea9e830b069e14820ffc0d90a5507ce08684ce83e3032c0618d4e83ab25f404289d4839f064c0ca8037061e196a0e6d487224d070e9ad95b30cb505a60e1800f270605a20e1c67b298a1ad416a92570c6a299a0b4c67b0d6a495c327863f02d107060598625104105a6007867b0d6a05a429a84108373133415241698d6a07ca072c0e5262d055636d855e817f02fc1d1411d9c9e2d52073c3d501cd010633c804081ab118406a4119866e148a086c51903990426171803705c903ee35385b881f3032416b40f581862422074c6310ca9039e0688a4081c7393c56340e184c2038416c94c50d6a19ec0078401072d0386a628a36818f18141d3403785be00dc06d832c818b3c1479686bf1e69029e3398280806f00dc16f82dd04e2202c13994f10d720dd203ec139026e2bd201bc2df000a064c07082df006e031403e80c705ba3e8c12d8243014e0e8c07380e901c625a2074c2b7033a255430991a3088e339441681ff0701039e49280e3859a3cc2053cfa3032602fc03e800f014e0ad415d8ac3011e111a03ec40d0c120c241d383a900fa5122053c0a70ace27cc09b80e3081a1824184844d0219038e9548b6725da39da053c61306620ae4b5985ef10f221ec4f289e70d26409c3708f651e1215b4416851509da13bc0eb91970daa1e9c7b0810b13c6029c3f540c585be064c01b80c705ba3e8c12d80e10486000428d80e3018a02fc07383771eda1a9430980012226101407482b522b658c4575879315ed03a62b389f31bce043426c8abc81cf168c36a40e385be001416e82df032600dc0638fa3001e096c07082430746102c0719197180e15b42c88c01011a201435587051bce1a1427040e385ba0b7c7d180c70002096c1d1851d09d2038c4aa808504e6220c32c94f081c700041668f32818f064c16f8fd3006d031616f8004806f09cc0818023006d02fe05f82b9056a290a05fc9ef05762c4a029d32100a502f617781c2817708947d6405380a63b2205cc12f29ad014e0298d11019e0b5472e80ac80ab04e409b8af280a734449ee8ec6800f001c23e404b8d66000c36840418cfe295201cca7b09c90016002803901763aaa01cc005196a00e46d280bf017202f478a8d431de23c7428b8f1b083e191c1324039a64200146a180c51e2a32d478e83c90a2e41741aa40058072369402084ff000a38e40bb8f1d1ce6049c78d40399e3a010427f80391e2e32d402583310682039c78a404b808200e40298f1300aa3c548928f1b00961dfc8eb912c809700e478b80051c72112c03b8df9022600b473993211a86012c1298a3480ab00e478b80051c7213fc03b8cb507924b740738d43069e0d5cae5805480a7010401c80051c72014c75591252972038a029c04107a613fc65a80cf28ce1decaff94091a864a9c739808100a60d240734053996a3c5478d804b0cbe17a41cf9446809700e40028e3900ee37e40898f112b960e0c101404180723c5c03b80051c72012c0298f1d08963c4c063811d00ee37e4a33877b0081031e02580530892001478e80c71b4a38e403b81771ce65184a3d8b9a818f0014470405380a6001471c80771bf203940168f0317d600e478b80051c7201dc6fc811304a6572c249872f0f81014e01c8f17000a38e403b8df901ca044c0298f0302121cd439887710e4a4244246828c809700e478b80771bf2001471c80e501f201dc0258df9000a1c8c71c404b80723c5c0028e3900ee37e40728113007a112478e844b1e26012c07d8729018e508467f81191e29031e0028e3900ee37e40728113009603ec39687c700723c5c2258f131e3a112465a805309321af478195fb03a607241a68ef11dc60f3413b89e9043e1912025c0391e2e001471c844b1e26112403b95cb090a012c06385ba80973c740008f1a807303d401c8eab009613fc0028e3900ee37e4089802d007a23840b5817302aa39cc787803500ca05a486280391d56001471c816b1ce603a478a8f1d11c20cd419d8f1303723c4201cc03901e905a60e98f0282ab01dc08ed321185103d60028e3902aa3aac78e816b1ce6238407a93211e365144262811d1fa6138c54490390dd650b49f095b522d905560028e391f0e335c067826f1b4a3c740bb8f1b28a239ca093c00f023903d607a8f9d1d5503d609380f51ce5049e7ce80e9800a2384a5c8f1c80ef03a40028e39024e39cc03b80cf02ee369203bcf1b01d201dc78e4127a9a203a208cc1c11e2103a60748f1d000a046409382f10a5652e447041278232003c78e8f1b023b51442628a7a823339cc75580f5800a05ac71c40e99d56001471c942f01c705ac73940d5869607c4af7404b8192012c78a40c7a37620d47bc92df0ac22daa05dc0c1050e350a025c0c10176012c6a18da507fa1d0a025ccb5018e030405d8ef11a8636943a193d107220e741104005800a3c72020d0c71ce500e628d8f1a800b001478181691ce600e428a845f1dba50446fc811d28ba3c4c02094231e2a038c0258d4301aa340a071cf030392074c0e78ee31de2084476d404b84aa4184788403982d20014094940b196a) (ReplayFast.packedGroup 6 0x3f4052813b0a520e94139873d143a023c15a8d3c82771a94aa287af0f6e3dd43ca881f0df213747e291310c1e1ae48e340fd8f2656f4162827327ba009c13785632756004436c81b301fa2ddc09d84dd107a1c2417e413b8f264a142548273001e1ae47df8a0906d6062c2608ecc81fb09c40d086130be20fb425180fd2aaa282c1578a7481fb2dd42ba8a0b26ae07a415a88050eaa3e6203ec013058a09cc9ee802704de158c9d5801100fa057c09d814b058e202c13f93710d7206ac07e86130b1605fcad68b7481fb2ddc512932c80fb004c162827327ba03dc13785632756003c00880270db202940a2807d01fa1aec3278a0900aa051c0c58e6281fb1a945d295450f5e3dd410d928909ba2a44163928080fb009c162826f0ac602940a2868f04e603dc00786a50db204fc6a0807d1746181c8ea8a190eee2eca03ec68f26e20714163842524663652009c2c504e64f74008963b04de158c9d580272b7a1e4c2cd8013036645ac56c40138f2656f401393ab0d4a01f455f88b711722b9c00986f92512137430f82c72502016a03ec0270d1e1e4cade82c504e603dc9d58d41004e14a41d28ae68027029441c883d0fce1c2489887c90a06141c1a181d707de063a008c02702a656f40079171058a0aac13780fd0246004c9d58011027e0794211861f0d4a09c413981a527ba0f8416386fb107220dc03e903d1f4e2564411815e83cb048c35289611362040c4cb4153a756004c4bc802702a615ec5d6897482a7009c009897901fa108c3528927048e17cc1678de681fb0b14074c2d50211027600d85248027003c009407d8c0e009c35280a50c92475203bc7930461004e5d68013055601dc9d5815306fa130c4c589c712ca084c49b835d0e321f44832899a80ef004c03e81232756054c0138077131501f6155801302a6009c26d95f5126e262c4e3896503d214b451182bc80ef15dc4cd4013804e09bc16293ab00264d740b384b1249a0004086837b0b9a174c139810907ae0b1c03b89c7133624dc4da89650a5a01f416a81e9110a405a03bc31501ee184c6ca8077107620e43f887b3117602743a69545138a0c944d2409d932e376449540138ac603a42f8809d0026265a074c6a5138e266c578848f014a4cb42b68629244626a435c91c8813b0fb430985f10d4a27b47dd9161197226944d883f7138901f62b28270806302a45644027a4de09bc01882210556009c018826f158209bc9ae84db15ea0d8456d807d2a4e1f3c3ce8bad13e22ffc5834027804e12d4271935c804f00c407e826f0b76009c074897b133a088c04e84f3135627b40f2409d84de25ec4ce803112ce0b047e989c905fe16ec111809d11be0fb47ae95b31e85027616081f71fa60dcc301853d0c4a108c04e95e7059e3c8207ec26f05562bd2074c26f0b7600c416293ab175a237c1558adb15822c1c04783ed05fe0e1c3cd878f11b24a3a013c26f145209bc4ff8a15006227c41608fd30b060bfc9ae80fd2536009c26291e2806309bc018820d26ba08cc2dd8bad01d108ce13784db145103a627f820d04de27fc9ae84e304de03a40f2d3ab11bd03a6106826f142a27b450f85830d2a0fb427f85f10c620bfc0748a3d07ee281c20c81e50aaa3cec2d6856d061a492a106c031052609bc11985ff041a26744db93ab175a059c46f89c90b76054c1f6869505fe27b4074823107ee273a119c26f12f6083615a820c80632eb4018820d858a0012018c26f041a00c44ce82b5142908364e482b50b0500c6159826f006207a415a897b2756237c324820c806309bc49c89ff0062555a111c26f2756237c042926f12f508861558966842725c404289b483fb08dc17b823311e107be0cd81d906ea19c40d441ad803a51220b7d61104e9057601b806482270ad4002402d822600b2099c4f7080e13f2016c03d005a2fea08fc3fb08b503be0778fc7025205ba081c429035a20543d7868f014a212c89883bd0882075c133931682034ddc27780cc81e720ac41c8f8a819b0dcc36d84d90c12446c8a1907b019a0ff41d6824b00f203cc1848a0304260bd40f793ea81c31ebc3d98f7510563e2a06bc147290e01fc7c980f30285026e8c08e1111bd026628d80d6810f382472c8f0b0b6a3baa040c12f006e4bb402bd3dd2151008612d825f01c200dc040808700ae0b640ae815106be00840978433286a040c0078ce9150900860108081006e5702010c2610102021c04c94b5006e32cc130952101360dbc302805705b2020401b825f010e007400f802104b603840a8851328220e9c9f0936129fd0266097830080af021c040825f006e0264097805704d20d441ac8a130202031ca904101810e00dc040811f0131021e040825f01c200dc0ae81510a56193420794c10c8e071c043810103fa097c01b80e102ba0544040852b038e193420794c10c8e021c08082bf023a3b22043c03701322a64727813301de021c1e841fd85ca3474727893282bb02047b2411fa85e3472040c03701c2088412d826101024f741354081810200dc12d80e1044252d4a59811f05b2058208fc037192d020601b80e1044202043c193dd006e038411080810bee0b645384081823e096c13080ad1f5a007c00e80810c4a0f0c275846d09c9047e01b80e10442096c13080d906be047c16c815d03fa1e0c9f580ad1472)) (q (ReplayFast.packedGroup 6 0x8c4137808312ce0acc1db895d0236255c89a88390f66052208dc4d90c0a189408d414984de1a2c22782fb12b212142138649088504662f782b304e603dc352810b12ae56043fd89610d4a005441c80cb0c12003c3c9823124e22562085c6a5056609cc07b85ef002a003c15b810b125620e43fd91e10b0624bc304927100ed035635c800f0db6295200ac63101aa09bc0ea808b0c522fcc35c842316820b2c41d80150501035606a8085004a0adc493410b809a2d0407dcbf30845035606a86bd05ae18c43f982ad1049035616b82b312aa25648d1882d10561fd43d980fb01aa08c207dc6492a89035635286130fce2124423868b06fe0be4813966d113a1b0a065c95d011b47844ac408b84aa15d4352808d011609bc06a842305a6032c12995810d4220ec13b87f10fda55da06ad23110761fd406a40cb811609bc2ba86a50c261be441d87f10fea55dc0d580cb084603563ab828081970b4c3168c23058a2e5a046c68f04c9022e2ba823705761a9416282cd1bce4af4651808b0862074c19b80cb0fd50136352868b009a023416695d6811b0a4c046404d8bde1a2c86e85750bde184c352868b20361f9cabb95630aae2d2cab981c9066e0354166804d0116032c42087ea81ab15d42f786a5059a379a05ec42312b22d0c13240b984962d0c4b240b1850224dc0588924802f003c35a87ef002e163c51b40ab8afe42647d740138392004a04bc097056a2d0c1104097812e0aac02d40978c2606d41194017802e0a0a03ac17f1b8d01ae693807502323d5202ecf051b4205f471b40479eee24aa012c025157e05a45608047095a017403587db03661ae435284271052153440a82c7059e1e54335805a80d7422c41c87e7105206ca02ec047095a009455f8169158215b402e87db0d724be402d82cf0a9a06ca02ec025157e0174558856d008e12b40f2816915821a2c35288a11146422c2b8883915761f9c30090e31572121c03580fb23b501ae55c908b107a1c247de895480bb011c0128abf02d212b4560913510721ef40128abf0366042c0a440478f262adc0238ac103ca24144aa4047804a05a455f4025836607940128c5b095900960f28693202620947ba882d0fea184c2f790af24860b1c845805b021e1f6a005c00b00c63f2411f8046801704b41808af9012e01ac34d8f2715f2025c28d9315004a145428f84a500d604b434d80b9040610cc0ba80bd0016017412886b101aa02ac7a08976817b0bdc6bd8ce9138102e621983a91ba2069c4e0946e812f2be428d851f0a2a05d405c8037286a02f41d48f4100ca0934256897b109a1a2c35481e10fc225e478586131e863d746ab8e5926e60cec1028117012d078605c8af90a36147c05e8f41075200dc28a8175025a085432d804303c22db449340bd95f250d405c851b0a3e1454a6880bd05fe4b740bbce8b1cb205dc6e440bd869602f4195832707964c841ee88ad0c522d3a17fd32107b10bde7a0897885eb0814038876282eb05d4a688053a86a014a178cd1125524232171d3dd1a2106f604481bc84d304bc13440298db600a45ab401180221a5a0eac01103a90b7e0088376811b004404642dd8022177a16bc0111c6102fe00880be858b0044205404f8022013a161c01112a50b06008854a857b004496542bb802221ca15ac01113ad0ac60088b50854b00445f4429180222f12146c01115d50a1e00889b88503004449d4277802226b2137c01112d10996008899e84ab00444e842538022263a126c01112f9092e00889d4846f004443a423380222aba111c0111771086e0088aac84270044589421180222f5a106c01117ed082e00884ea83cf004458e41e580222b0a0e6c01113c106de0088a208353004451941a58022290a0d0c0111395059e00884e68187030c864405980b20ac20abc73b133501d61a1834500e903beaf2821080f701ec63c406da2a24a9c2954009802213c403684ed02ae059c00481a101de53445cd41a182ce521c0a382d1224d00260a38167001247ac0e6416782ce00148f581a1226e57043ba8de283434b747208de282cf0acc37a8b8b0bf1055e008815700da014e0298c8482af0044036847108d233a45ab411b86e613bc08d415394365432009c03d063500460088012829329b40db411d8256069208dc4d3099e10d408e41138d6a1b6c00787930a6a4ce202ad04b0292488a013c1e70eb20e041054011a6ba009c0008011096a0aac8d24027ad0e054a008c1670226009c0d08bad0556004457793ab03fe2bcc24083be8023059c01386a500222eb402a858317660b34852883f1b2a1d045e48b5b0c0600848784055859a059c0088113004e068408d8055056a4eac513411b82ae092202ac2ab028e4d7400093ab058a01547384113804e06a40b38bad02260b1c15582db15de40a408d8ab70e9a4eac579411382ce00440d48bad058e0b6c814811b2756044c2c189f90e9a289a0d4c2c50211069635a8b528117184c0458638834304349ae406180d2018420e4157890207fa0a0c1570282133a0c7c059205d05fe8c4805282bf13bc16a8f9f1ee61aec0868883116a0a0a0a2c33305da0c0a09fc8331da904ee0d483cf04e503f6a1a8272814b11640e2408f89ca004e155801280fb32341794013a7560b14008802704de158c13980f7002601f4ade87930952) (q (ReplayFast.packedGroup 6 0xb4356800b011a108c30f82cb253e20ec41b8fa70e0a028c0588b43012e091c12680152b22009a058c2811256468c49340a3817224da046c07b005a002c046824b126e02fc902899b11be25e448f9293084e1eb4415856d0fce4be44e6852f04ce02f2046c00b0c262fcc046804d0115023649c81b5056901ee016807b0496099404682b5011603ec242868f0c26002c1658b41199e09242188839106e06842c38fa7001e18241fa9270811b00b403d824b05021ab40098083801e0b1400580990fde108c2b68aa880f700b4005807b1256266c30981b480f7004c005808300f6021e5a18099084501ee041801300161ab401686930e1601ec04c86db084602c41598b5c8107004c00584490d5a00b4349870b00f61364a3e8083126e24e402680870846042c05840878db60b54a7184ef019a0612041c00b0d5a109c5a182b72c06108c41588250f7a3dd47e0857f2d5a422c163841480f726d449786130bde0a5a016c013001605a4016807b23ea108c04181a316861c2c4974083a3ea108c35682cb253e20e43f3840f056a0994580808c80f700b40b4800b01060a1c15e95e8805b05a4005807b01060a0415a8265049a07a42ff802d04a644d41ae883b1072186cb0c8254805b01ec0b4808304ca109c15a84850026002c14081e90d5a080460780a3062a021c211861f05964a7c41d88390ebe1ecc3de87e7043a0864622954508a220a40e58245067e00b2043c4ef049e021a041c0130016020c5a1842301962fcc4cc86190369032e5a184232c0620b441287f11eea44d45f8898d05aa2fcc20384b3139d020e4958939124e1a3c3d6829526de15b42c19419125101ee36d80130d5a002c8fa8083081e569408d844f084601ec046839305962d0c0d18623253e24e44948485126a06fc41c40bdaa2a20a42428bbf1f29004e07980e10016004c33e81188027048c06580f301c2002c15d82b5049658b40458613058a20ec41c8bf30ebe1fd43de87e7084602f416587570fca0abc90d95150b0a0fcc00940f3824603cc065824b01c2002cb5688390f7a20ec3af86ad059a055c082814882af1ad499c828505aa06ac14d40f381e6002c0708119856e08d2079c0f302321a443498996823303cc0d0869504c903ce331800b01c207a406580f304965ab441b8fa702320a7c2a082a08233048c07980cb04965ab441c87bd0cba04640a4d01f04c90466b56883b0fe2198434481190902112c55082551ffa1ff208cd6ad107a1c2441c87bd196e141a079c00b01c2032c15b869302ad03860658281126e316c49540cb889205a4325800b042e032c159827301ee03cc21380e1056a0b34b2086fc81c31a4c070844081e7067413240cb82d2002c0658265133a08e449540cb82d21124325800b0246112410b84a9059a404437e87d7104a20e441b8a111eee1ef47d38281203e1cfc08281352bb5026616a92571b9e28dc25284a70b4a11f4215408da3ea108c1658253056a5a6c41c88370f7a40f47d38617050e1b6cad2844f04ca01ec1c9848514da188c12a40878892101c607825b0cb608f4a2640398d66003c92b87930006193c01c8ce8801701dc35a800b010e2554042896502d201da043c0f3024601dc0058957019608c4356861d04de021c007808312ca17bcb56883b0fea2564349937305661b3c5e982e8810f021c03b826f01e6048c00589570cd22594042802509b222f44ae4087801601dc07981230cd225940428025032a064c4ab800f01321f6c8458839011a1ef428a80870daa1acc2b686a10461023603b80f302460234252840d0a41026635883110d9d0236005895700ee1f6c84588390f7a021c359906d0461021e005895700ee03cc091800f0da22564240849d14da08c2005c0cb04620234079812300ee09bc08c809912b2002c29384ef075d002e079812300ee032c0468119094a003c00585150cd200dc23e89651c220774364806519de054c0434119a4ae01da065c0f3024648b403b408d81e6048c1378407021a0ff44b28955011a08c47cf82e112b902360798123080e259413783fd12aa256462c91a280ef02344ab826f00ee25944b3868b023224744128f75019644d411840cb84de01dc4b280f302460234042802512ae17bc9bb895d1a8a2562046c07712ce1a940658231029202344ae414984de2594352868b01e6048c9bb815f002a0f7caeb408d811a09ba065c07712ca259c137868b113101de0a4826f12ce1a2c0798123019625542fd807712ba456481182070462422c55383de80ef03cc09180cb12aa05244b3826f02aa25643008961052a01da0a4c26f01e6048c4ab814912ba410c0658024829303cc091814912ce1a944ab9581106e1c14137895523462562079c26f12b21a4c0ba91e112ba05fc1188899084e120c8e880e11f6603cc4b2843d07c61ef417d8fc5062a05cc012860506da0eac4929321244a59c4412947712ad05ce4ac817f046205d4137869301e61ef480f91dd0bf605cc91b417f92b209bc0ba91e10f2625720bac95904de003c35686a50d5608c44b387db02ea25942f786131a4a20b441787f50e1205fc4ab83f720b625741ef967482ff59540dd967882eb1aac3ed86a50ca6259a065c08312ce1a9413780cb0293046c4ab9377046209bc04189670d1644d441b8705029245f44924149a6ee) (ReplayFast.packedGroup 6 0x4cc05181b920890116000801b012201b4115403f803e00dc01982e4807b388c3d58e2114ba359201ac049000207da00fc01f05b209ca00fd3dd0192077c16a803518aa007c0558035007a38bc0e4803f006e38ac0628d15018200ac44080571ae2011438890c50e3651c41be84ff21523184a318e56808b00d416a80c905b2011472894a51cb601bc1a28e5280df011472881df04d209ca022cc5506860cec72d81e31c89007e0688263015a070400f81f8807b032475e82d506ea07d4168803705b209cc13c80351c56031468a80c1005602ac4408057007a075c14481070ede13fc07f8e4b008a09b463086430afa394a022c0d101760f4c135403d9d7a396c040858d0cb100d616a80c9015600dc022803d03ae01bc1ba8ebd04f20b440b58081006a19642c68e8c8103003c0cd908f18c242a4616822f044e08b4599406f815600f40e48037221a02ac01e81c905aa075c7768c910192077c06882632976070201ec03701562204064809505121dc4a69801f05b209cc022803d05aa03140ef805702e2020c13180ad010201bc4fd823b1b86193401580af1b31020e01b80b701a2037c083808321510256022803d05aa031401b80ab110203240ef8057012a37dc5188263186e02dc06f80e502e208ec8548d99013600ac0678191010750bc04140cf91021d243a5871328da423c2a38db2812b1804037c045007a0b5406280370156220402b80e500de27ec08381710476026c0158081281e370c0418345294a423a037c261006a05ac63681c0808b0b5406280370156220406481df19060114068826300de025430081c0812b034401b8ebd29a63a5400f8199035e0a22037c1c9019e3af474a4045806e34b40158c830192015c05582d9000a27ec6c9806f01b63b2c07081d703923b5c74a819b06ea3af413c8c4d044e078c139854f03ea14e44b18ec3235a0ed475d804505da0e0c04a81450482079c58d82091825038601b8d2d005627ec06d8ecb007a032402b80ab01ca37ac0708ed701c60cd419d8ec31d760bbc97540e38056503a070c0371d9634b44fd802b015615b41a1828f0102461a06dc03d00ae02ac01b94a51dae075c0728deb01023b3c8c38345051d031601b80c5296a42a2067c1d703923b5c74a858d06e9032616c827080af0b6401b80c914e2342406280568193032416c8037019e000439085f905a23482067c2d1006e0b6406484a1028e50bc0b085f909b22432064c03505b200dc06481610bf2049c06782d10301033e01b8c6081930b449ee80eb006a0b6400280370e0e051c37a84c518c1031611493ea815700dc0558e371d4a1b1c0b580351cd902ae16c819e813735546f54093821200cc17340838106364a048c40709e2149a027c3a103a209d2008c04f20ba47ec09489eb27ba004401b8090809f3d94027867f0d0619e4504808b0022024c47e401185b600440cb81291eca520402740118022017c05580cf013619fc027825c802300447b2409b80be026c055c11101e2013c7b2409b85b60a0a049c04f0cfe202a045c2db04e500761fc94d1262a007407696652bfd01de32d86d5013501ce06782568097003c31f811d24ad00e633a804b206900ce16c803301c200e2019c2bf006600e40178076808f42bc94488de806700e402386bd005e0b3416c803704860acc7828eb30a924a243fa88371f4e022c03986130066037408f8f2d026a1afc14e85bd180100ce3188f05024232f4121865901563b942f5803f039218f431d953101920d0c2b681b1018a1d3c019870f09f64bd40b140738566090c16c8037059a3acc0459289106e1c1465e80730cc6024c7d086e3026a17ac08f80ab81ce175a049c24b04b60b0a045c2cd0a921d7c0f58fb702da31ea039d289106e3e9c35282b304b24b5c14c85c303d23d2c125825b0399011e01c804701b60b3416c80371d66011c039808b03160a02045c073008e06a2039c03705b2087c15982cd0a9232ec7598f05097e011c12181e900e6044c1484073831606343fa875905660a2c3b5871b0496184c2f9966f29fa01cc049404781560b341598fa1026e022c852857f106e1c1402340ab859a0acc28288370155038631f811309ed03766f19425023d036e01782b480730b6401c80a7806e0a9c46b8c96807300e405380db05b200dc67780dd283e49fc7b288f700be23144a68c9706d20e643998a9481bb0b6401b82a681b7036c01c82d9006e04fc93f82a681b70b6401b80db025604fa06dc5630daa00dc16c821f2d521a6499b8bc71bed00e601b82d9054e00e416c8037014e2d8c64b40a785b200dc09f403985b2036c35d842d006e325c03f8039014e038a06dc42d05b200dc26b8f7306f242242fb4003819605340018cd6819b05e472c40cb829a4aba05ecf331b9205f472c40b181ba02c205cc03d0056045c07a40b181b6033c63940a380ca2a0c08f4099830e045204bc42d04023dcc35d807f001e038a046c08f1ec9022e418883f1f5d021e37286e70cba3e22041cdc30a0236f203dc013046100e605d80d1044a076c0de9402805b3b243208752804f004c118922d0071005e127944d029d005604582b480271ab4009802d00f600540138281126e24ac49391a3104a3dd481082c70132005a013c015002600b435680270106092a013c0150026021c005401580f6)))) (q (q (ReplayFast.packedGroup 6 0x1dbc3c48d4919fa05f468a4017a902450a006c793002e0034003807122da14c422b80dd1a2d005e006800700e214c48c48457002e475c003916d00be01fc298916f25ba011a00bc007001a01c4298845722da017c03f916f25ba005c023d31100f654fc907802901d63da4716401780e20a8c92e400d801a3182009c783262201ec6a9843301d607b2006c071283e1282003c0070f26020c04e80f529a2022c006810d002e19fc7c9400d80261e4c003808301ea065404e80370efe13bc048837308d622b40068629001e028c02b8e10802f1e4c003808301ea064c2778373008e563416440078c5a1e4c009809d06e613bc003806300ce01a42018b4d001a3ca422b80371c21001e316809d09de001c7c98141086a050c5f986d6800f027427782d5002e3f1c003401781b2507c09f4013813602b4028809d010613bc06880130baa016c04f84570efe02c405280370092241c039950f05a6005a052c4ef00a2027c0c98456813f020c00980ad00a213bc04f90750262149a04fc09b013a020c0098d1723261b6c02880ad098e034402d8d07001e027c11484ef0a3644a409f409f809202ec2ae8686813b13bc038408389de01c400787ef09de0274a1780830db6027c2328526813f027444d815a813b020c06c84ef0a49020e3c984ef00e23f1c277807129a24ce416d91768037051c00d4081828e01c2039c0830102010a038c07300e24f74045801a80e701c49ee8073013a4c8420d409d81da3a2a039cf3300363a2c04e807301d901c674580cd1e66006c16d800502ee3c2c00d803700ca027c092801b19a63a2c0e980a5005601c40ac820505ea030c1078341066e4a9c8c78f5c814b4c846ab409f803600440a68f62813b0b340054073a10a01ca00dccef0022128400d85f70f0601f6095800f014a09ec5a9401b8f964c84008801b021a2a6403e8011021a027200dc07d2642004422b82f3003501f603e932115320236155807a80fb3f6400880d9001e054c13d82a680230044046402382ce33a2008c0111fb2008c00884d7086a10b433f93dd2a1a0c8403d921700fa158a011c0111fb203e407886db27ba5684011837306f2176c2f3809f001e00a429b827d2a0e02d407b85f681f34f741b683210f26044403d93a700be1ce41058a988127024c07b8e4d012503de0768fc71d1503d627784a1096e345c13540f3a6720b54208827081db3ccc0bd8dc881cf1ce449040e58206099204bc79300f501be318806e8027025c00940b18162004a063c0c700250186318806081c707bc00940e183fa004a06fc1c3002503760b4801281b7073c00940d182aa004a067c6312cf900860108012819334c400940c59a72004a060c151002502fe22e801281770d8c00940b7842a004a057c631294502b66078012815718c43d240a98c621962053d06f0025028e31895088137080400940998c624bba04ad1030025021e31885b28107165c00940818b2a004a03ac625002501b6302801280b7180400940578c6216aa028c4070025012632d8012808f10d40f940458cfe0ffa020c683008100c602880f880330adc2b74013802601140238139055653bc3ef87d1105e02fc043401380261e4c0188018802700c45bb82ab00622b6402287ff0025011e4cd8031809201143ff88ff059a0a4c01888251eea009c0234031808a1a4c8298f77122a16dc15986ff10721ecc02280310d2609cc07b8b69144e1e4c50e40498556012420989ef006213fc0228693244a20947ba908b17e64cb2024c03109fe011434989ef0bfa489491b904f104a1ab49968f7524864164217403180921ab40188045055647845798057144d01260368031008a2e94155846680630aac018804900b601b4022869300f601d457f89ee80eb01b457386ad084e20ac41287bd1eea0b54845866b0fb5012603680450d260b34024807b057204dc449883711ea170c2db86e90e190126036823100da0b34022850b143900c601881eb05260b3c03680450efa01ea018c06d0062490c41b8705135201143498aff143900c61678865106e1c14024808109de0004018820f00ea01648c491c3008a1a4c4c58aff140901d6024808109de00041688031841e002c01880748103020c0248091059e219441b87050102415c55f409189b204042554083859e219441b87050d5a011404191a3041e462409a806d00920114048907916310246054891901323712041c2cf10ca20dc3828049008a1a4c88d808112f22bfc4fe4081a3460112036c04500da10a48f488df245a0122036c0450f2626d41558af3059a142c5134057808a2d0c0da8a910c322fcc5e7403f807e0ba2024c123008a1a4c51785fd252a20947e08057152e2ecc57e8cdb00922f8a02bc045145e17f4091843917b9012691d80458496012402282a500ae0844166814a808b0114154806d11be015c10882130d4a04f4037821b24621db4b0f406f81d22fcc15982dd231501b6916804480af1e4c02240498556084a022c24b04461ab4024821b24620aac41b82131f4e0112024cbf305ba088c10686af0556084c16686fb106e3e9c12582ab042601165d981a4807f007c0844021807e008412d8261003e00dc053804500f61b7402481ff01ba02cca5983d30bc240ba024c021006e007c12d803f014e011403d86dd04be090c3268647038e) (ReplayFast.packedGroup 5 0xa1406386b9014203145f68a991a9a2ff46998d0500ea0bac8b681d30062062408b855b007900c601d8289281e1dbc0188eb48067144c004800100ca00b40298e4f028e3efc0288d990c6e423c1ac8d07010d009600782ab0012000492b801911f2393c0164019886e10cc846400f806600bc35a82e70072003c90b807d05aa1a1c142804506ea07d475e40178f2600bc00b8025018241748fd803709f609cc03a8018804b306c16f8004802f1e4c2b18017004a0a342b1818b026e0b340b281b6804b158c3c98017005e13ec0c5887f018201d482e91fb006e09cc00cc12d01aa452c0624017804a0ac425682cd05fa2d1c94440118f2600dc005836d07c647ec00b82db002213ec2628095011604b43818271027618241d581fb00320012008c2db008e004200bc793019600dc1b686db07c6017c00884c71f8e534447c804f002e09d4304947b00ee015404c83aa80bf002c36d84c111f200bc084405580da029a026cf0b1aae39647ae8f63068202e2013c00b029a065400080091af62bec04c83a91e821d942564019945a056485840159bc602a4173400b85560064140801501ba002c03d8097028e0ad40f482cd05820a1c03886a5004e094c278812308aa0992013c2cd2ca2118c41b866f24d900660468019055223fc00540198552005406e800b0f260b344db9289106e14144974015811a009c15480150f26002c02a89b7009a2fcc00c892e80ab003c0058793028e12fc09e86bb056631b401f8a0904e500560138055056a1a9400a81230f260a1c072800a802b1e4c143922d056a1a9400a962d106e40f47d38055001601bc04484230c2e094a02ac2b52c5a20ec3fa80150d4a184c162828100aa108c169810e804f0aac0134055a4620b3c41d80550ebe49ec12940599af6012202bc0572972145c000822b007e47ac15184ed00f5015e28b800100ae5444ae04057a97200049ee85171149014e0c09136804300841734051801a13b40038d170165010e006800100a213b4003852b019e01841ab804301a6229493f90c080a3003427680070a2e1454288803500a2521ca688fc72896014c07791bb0eca449c25682a317360212029c0512896534401a800d0a22145428b80ef006e54fc18583531af5014600684ed0a22063c03d805305e100d6028800d0a22015c02c82db0069015e028800d0a2e1444276807b05e251fc01b80be80a3003428a85170a225344a25802101b6037c077401784e60b6c0b7400d802e01c400682db008f53441394017855600343c980712a7e3f1c0039487002e512c14186b904fe0cbc01d94d104ea05740ec805d08fa074c66383310512)) (q (ReplayFast.packedGroup 4 0x2403b800500ca02ac026400980020aac0018273000e04b406a879322960fe4381801709f61d6c2628011194d00061558007000609cc0968271029a065400780010a2e002407e80e924ae004c06a8375050a19fc00a800d019200d200acd2101cd004e155800f000603a400480fd0002051c00993eb1909004e1558007029a003c92b8003001203f428b8001006e09cc096827100b20e5400680db0275003628b8037004d001e01f8003801a001c00180132342158a009c2ab00e2051c3c993112a7e393c35a925711f2012c01484c700fe01e4009400d800e000c00682ab0035001e00182bf000e003e0068080800f0afc16d800320ba01c40a3953f0f26024c13f8283017a1ae4a43877f003a37d41958a7f02de053c30480af00b5000e0078003000e495c0174007800e003c16d800100123b1c9d381ad05c5001e007800305b600dc727947b055644b40a3953f2622495c0c184cb005e3f1c7df8193032a145c06b800704fe0cbc00a804901c2351a00ac03b00ba005446e83a90085005603281f1217e42c403581170056582a007c00f00020aac00c8021005a014c00a827e8033003c00080190a56015c0164019801e0aac00480010032003c28982d5003e00941558009000200cc05b8049017e12bc6838d17025604bc13a80e303f6) (q (ReplayFast.packedGroup 1 0x13dc02081c50ba2178c011808f07590016003800304e604b406a93dd000a1ad407940058002001c3c980cb000609cc9ee812d01aa452c57c8703006e) (ReplayFast.packedGroup 0 0x2c003800304e604b415580010e06452c002814700e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33041 : (runProg 6 (evenMask 217) (s33041,get4 s33041 0) p33041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h63 h64 h78 h79 h86 h90 h91 h96 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u96 (R u91 (R u90 Z1421 90) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s33041 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1087,(R Z5136 u86 86),Z1087,Z1087⟩,⟨Z2060,Z5962,Z2060,Z2060⟩,⟨(R u117 Z2780 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4169 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u92 92),(R Z5275 u106 106),(R (R u91 (R Z1389 u89 89) 91) u92 92),(R (R u91 (R Z1389 u89 89) 91) u92 92)⟩,⟨Z2242,(R (R Z6346 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u121 Z2939 121),(R Z7385 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u90 Z469 90),Z4674,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1734,Z5570,Z1734,Z1734⟩,⟨Z2472,Z6733,Z2472,Z2472⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7687 u64 64) u128 128),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4850 u78 78),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1928,(R Z5765 u106 106),Z1928,Z1928⟩,⟨Z2680,(R Z6929 u47 47),Z2680,Z2680⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1158,(R Z5163 u86 86),Z1158,Z1158⟩,⟨Z2081,Z6042,Z2081,Z2081⟩,⟨(R u53 Z2822 53),Z7195,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4373,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R Z1473 u61 61),Z5300,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2276,(R (R Z6492 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u121 (R u90 Z2981 90) 121),(R (R Z7441 u47 47) u92 92),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4723,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1799,(R Z5664 u106 106),Z1799,Z1799⟩,⟨(R Z2501 u128 128),(R (R Z6778 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3380,(R Z7773 u47 47),Z3380,Z3380⟩⟩,⟨⟨Z864,(R Z4868 u78 78),Z864,Z864⟩,⟨Z1968,(R Z5786 u106 106),Z1968,Z1968⟩,⟨Z2705,(R (R (R Z6991 u64 64) u92 92) u128 128),Z2705,Z2705⟩,Z3680⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z3977 u78 78) u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1181,(R Z5187 u86 86),Z1181,Z1181⟩,⟨(R Z2159 u46 46),(R (R Z6166 u64 64) u128 128),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2885 u64 64),Z7265,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z4472,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1530 96),Z5529,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2322,Z6630,Z2322,Z2322⟩,⟨(R Z3073 u64 64),(R Z7471 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z645,(R Z4773 u78 78),Z645,Z645⟩,⟨(R u4 Z1836 4),Z5689,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2585,(R Z6845 u47 47),Z2585,Z2585⟩,⟨Z3465,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z966,(R Z4886 u78 78),Z966,Z966⟩,⟨Z2007,Z5819,Z2007,Z2007⟩,⟨(R u53 Z2728 53),(R Z7028 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4024 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1228 96),Z5249,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2223,Z6270,Z2223,Z2223⟩,⟨(R u57 Z2917 57),Z7299,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z384,(R Z4581 u106 106),Z384,Z384⟩,⟨(R u96 (R Z1653 u92 92) 96),Z5552,(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨(R Z2395 u106 106),(R (R Z6688 u64 64) u128 128),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z7587 u64 64) u92 92) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z669,(R Z4820 u78 78),Z669,Z669⟩,⟨(R u53 Z1879 53),Z5730,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2659,(R (R Z6900 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3543,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5071 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2029,Z5841,Z2029,Z2029⟩,⟨(R u117 Z2748 117),(R Z7071 u92 92),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1096,(R Z5146 u86 86),Z1096,Z1096⟩,⟨Z2065,Z5978,Z2065,Z2065⟩,⟨(R u117 Z2785 117),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z225,Z4197,Z225,Z225⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),Z5282,(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨Z2254,(R (R Z6398 u64 64) u128 128),Z2254,Z2254⟩,⟨Z2946,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z517 u27 27),Z4688,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1750,Z5575,Z1750,Z1750⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6745 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3337,(R (R (R (R Z7729 u46 46) u64 64) u92 92) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z759 15),(R Z4854 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1948 u46 46),(R Z5770 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2690,Z6938,Z2690,Z2690⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1163,(R Z5169 u86 86),Z1163,Z1163⟩,⟨(R u57 Z2089 57),(R Z6086 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2844 117),(R Z7199 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4384 u106 106),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1495 u89 89),Z5305,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R Z2289 u106 106),(R (R Z6518 u46 46) u92 92),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3002 57),(R Z7450 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4757 u78 78) u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1814,(R Z5669 u106 106),Z1814,Z1814⟩,⟨(R Z2505 u128 128),(R Z6789 u46 46),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3417,(R Z7787 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R Z913 u86 86),(R Z4872 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1972,Z5794,Z1972,Z1972⟩,⟨Z2710,(R Z7005 u46 46),Z2710,Z2710⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3995 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1189,Z5224,Z1189,Z1189⟩,⟨Z2189,Z6206,Z2189,Z2189⟩,⟨Z2897,(R Z7275 u47 47),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z352 4),Z4520,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u15 Z1567 15),Z5538,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2330,Z6646,Z2330,Z2330⟩,⟨Z3086,(R Z7476 u47 47),Z3086,Z3086⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4777 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u68 Z1851 68),Z5699,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2607,(R (R Z6855 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3471,(R (R Z7822 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z978 4),(R Z4891 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2012,Z5824,Z2012,Z2012⟩,⟨(R u53 Z2735 53),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4033 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u90 Z1331 90),Z5255,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2228,Z6286,Z2228,Z2228⟩,⟨(R u57 Z2922 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4600,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),Z5556,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R (R Z7629 u46 46) u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4824 u78 78),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u117 Z1900 117),Z5744,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2663,Z6909,Z2663,Z2663⟩,⟨Z3581,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3581,Z3581⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5108 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2034,Z5848,Z2034,Z2034⟩,⟨(R u117 Z2752 117),(R Z7079 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1132,(R (R Z5151 u86 86) u106 106),Z1132,Z1132⟩,⟨Z2071,Z6002,Z2071,Z2071⟩,⟨(R u53 Z2807 53),Z7180,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z249,Z4220,Z249,Z249⟩,⟨(R (R Z1420 u26 26) u32 32),Z5288,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2259,(R (R Z6448 u64 64) u128 128),Z2259,Z2259⟩,⟨(R u57 Z2951 57),Z7416,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4697,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1763 u106 106),Z5581,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2484,Z6758,Z2484,Z2484⟩,⟨Z3352,(R (R Z7747 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4859 u78 78) u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1954,(R Z5775 u106 106),Z1954,Z1954⟩,⟨Z2695,(R Z6943 u47 47),Z2695,Z2695⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3879,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1169,(R Z5175 u86 86),Z1169,Z1169⟩,⟨(R u121 Z2125 121),Z6110,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2859,(R Z7235 u47 47),Z2859,Z2859⟩⟩,⟨⟨Z330,Z4400,Z330,Z330⟩,⟨(R Z1499 u89 89),Z5521,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2293,Z6546,Z2293,Z2293⟩,⟨(R u121 Z3027 121),(R Z7458 u47 47),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4761 u78 78) u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1818,Z5674,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6823,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R Z942 u27 27),(R Z4877 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1976,Z5802,Z1976,Z1976⟩,⟨Z2716,Z7010,Z2716,Z2716⟩,Z3708⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4005 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1207 u32 32),Z5228,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2213,Z6226,Z2213,Z2213⟩,⟨(R Z2906 u128 128),(R (R Z7282 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z366 68),Z4545,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5543 u106 106),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2344,(R Z6660 u46 46),Z2344,Z2344⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7483 u46 46) u47 47),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z654,(R Z4781 u78 78),Z654,Z654⟩,⟨(R u68 Z1859 68),Z5705,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2623,(R (R Z6877 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3505,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z986 4),(R Z4896 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2020,Z5829,Z2020,Z2020⟩,⟨(R u117 Z2739 117),Z7047,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4040 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u92 92),Z5265,(R (R u90 (R Z1336 u89 89) 90) u92 92),(R (R u90 (R Z1336 u89 89) 90) u92 92)⟩,⟨Z2234,Z6302,Z2234,Z2234⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7359 u47 47),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4609,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1692 65),Z5561,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2432,(R (R Z6710 u64 64) u128 128),Z2432,Z2432⟩,⟨(R Z3206 u128 128),(R (R Z7651 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4841 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u117 Z1909 117),Z5750,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2668,(R (R Z6916 u64 64) u128 128),Z2668,Z2668⟩,Z3586⟩,⟨⟨(R u117 Z1064 117),(R Z5112 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2047,Z5858,Z2047,Z2047⟩,⟨(R u53 Z2756 53),(R (R Z7124 u46 46) u92 92),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1153,(R Z5157 u86 86),Z1153,Z1153⟩,⟨Z2077,Z6022,Z2077,Z2077⟩,⟨(R u63 (R u53 Z2817 53) 63),Z7189,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨Z258,Z4239,Z258,Z258⟩,⟨(R Z1469 u61 61),Z5295,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2268,Z6474,Z2268,Z2268⟩,⟨(R u121 Z2974 121),(R Z7430 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4712,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1787,Z5659,Z1787,Z1787⟩,⟨Z2491,Z6766,Z2491,Z2491⟩,⟨Z3359,(R (R Z7763 u46 46) u47 47),Z3359,Z3359⟩⟩,⟨⟨Z811,(R (R Z4863 u78 78) u106 106),Z811,Z811⟩,⟨Z1964,(R Z5780 u106 106),Z1964,Z1964⟩,⟨Z2700,Z6976,Z2700,Z2700⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3883,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1177,(R Z5181 u86 86),Z1177,Z1177⟩,⟨Z2138,Z6142,Z2138,Z2138⟩,⟨(R Z2880 u64 64),(R (R Z7256 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4407,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1510,Z5525,Z1510,Z1510⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6590 u47 47),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7463,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u15 Z603 15),(R (R Z4765 u78 78) u86 86),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u4 Z1828 4),Z5678,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2560,(R (R Z6835 u46 46) u92 92),Z2560,Z2560⟩,⟨Z3454,Z7798,Z3454,Z3454⟩⟩,⟨⟨(R u91 Z954 91),(R Z4881 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1998 u47 47),Z5812,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2722 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4011 u78 78) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1216 96),Z5232,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2219,Z6246,Z2219,Z2219⟩,⟨(R Z2910 u128 128),(R (R (R Z7291 u47 47) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4569 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1634 96),(R Z5547 u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2376,(R Z6674 u46 46),Z2376,Z2376⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7511 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z660,(R (R Z4816 u78 78) u106 106),Z660,Z660⟩,⟨(R u68 Z1864 68),Z5722,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2645,(R (R Z6883 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3531,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R u68 Z999 68),(R Z5059 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2025,Z5835,Z2025,Z2025⟩,⟨(R u117 Z2743 117),Z7058,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4133 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z1385 91),(R Z5270 u106 106),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2238,Z6330,Z2238,Z2238⟩,⟨(R u121 Z2933 121),(R Z7367 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z461 u26 26),Z4644,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1706,Z5566,Z1706,Z1706⟩,⟨(R (R Z2451 u79 79) u127 127),Z6725,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7677 u64 64) u128 128),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4845 u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u117 Z1917 117),(R Z5758 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2675,Z6923,Z2675,Z2675⟩,Z3594⟩,⟨⟨(R Z1070 u86 86),(R Z5130 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2055,Z5866,Z2055,Z2055⟩,⟨(R u53 Z2760 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1088,(R Z5142 u86 86),Z1088,Z1088⟩,⟨Z2061,Z5966,Z2061,Z2061⟩,⟨(R u117 Z2781 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4181 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),Z5277,(R (R u91 (R Z1390 u89 89) 91) u92 92),(R (R u91 (R Z1390 u89 89) 91) u92 92)⟩,⟨Z2243,(R (R Z6348 u64 64) u128 128),Z2243,Z2243⟩,⟨(R u121 Z2940 121),(R (R Z7387 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4676,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1735,Z5572,Z1735,Z1735⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6738,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3317,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4851 u78 78),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1937,(R Z5766 u106 106),Z1937,Z1937⟩,⟨Z2681,(R (R Z6931 u64 64) u128 128),Z2681,Z2681⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1160,(R Z5165 u86 86),Z1160,Z1160⟩,⟨Z2082,Z6054,Z2082,Z2082⟩,⟨(R u117 Z2833 117),Z7196,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z281,Z4375,Z281,Z281⟩,⟨Z1476,Z5301,Z1476,Z1476⟩,⟨Z2278,(R Z6506 u92 92),Z2278,Z2278⟩,⟨Z2999,(R Z7442 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4751 u78 78) u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1805,(R Z5666 u106 106),Z1805,Z1805⟩,⟨Z2502,Z6781,Z2502,Z2502⟩,⟨Z3412,(R Z7779 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R Z885 u26 26),(R Z4869 u78 78),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1969,Z5790,Z1969,Z1969⟩,⟨Z2706,(R Z6997 u46 46),Z2706,Z2706⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3982 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1182,(R Z5188 u86 86),Z1182,Z1182⟩,⟨Z2160,Z6170,Z2160,Z2160⟩,⟨Z2891,Z7266,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z346 4),Z4480,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 Z1533 90),Z5530,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2323,Z6634,Z2323,Z2323⟩,⟨(R Z3074 u64 64),(R (R Z7473 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4774 u78 78) u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u4 Z1837 4),Z5690,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2599,(R (R Z6847 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3467,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z970,(R Z4887 u78 78),Z970,Z970⟩,⟨Z2008,Z5820,Z2008,Z2008⟩,⟨(R u53 Z2729 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4028 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1231 u86 86),Z5250,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2224,Z6274,Z2224,Z2224⟩,⟨(R u57 Z2918 57),Z7302,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z387,(R Z4583 u106 106),Z387,Z387⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),Z5553,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z6690 u46 46) u47 47),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7596 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4821 u78 78),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u53 Z1881 53),Z5735,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2660,Z6901,Z2660,Z2660⟩,⟨Z3546,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R u68 Z1015 68),(R Z5104 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2030,Z5843,Z2030,Z2030⟩,⟨(R u117 Z2749 117),Z7072,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1100,(R (R Z5148 u86 86) u106 106),Z1100,Z1100⟩,⟨Z2066,(R Z5986 u92 92),Z2066,Z2066⟩,⟨(R u117 Z2787 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z228,Z4199,Z228,Z228⟩,⟨(R (R (R Z1417 u26 26) u27 27) u32 32),Z5283,(R (R (R Z1417 u26 26) u27 27) u32 32),(R (R (R Z1417 u26 26) u27 27) u32 32)⟩,⟨Z2255,Z6422,Z2255,Z2255⟩,⟨(R u57 Z2947 57),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z522 91),Z4693,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1760 u106 106),Z5577,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6747 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3339,(R (R (R (R Z7731 u47 47) u64 64) u92 92) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u15 Z762 15),(R Z4855 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1949 u46 46),(R Z5771 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2691,Z6940,Z2691,Z2691⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3876,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1165,(R Z5170 u86 86),Z1165,Z1165⟩,⟨(R u57 Z2095 57),(R (R Z6098 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2845 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z311,Z4388,Z311,Z311⟩,⟨(R Z1496 u89 89),Z5307,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R Z2290 u106 106),(R Z6526 u92 92),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u63 (R u57 Z3010 57) 63),(R (R Z7452 u64 64) u128 128),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1815,(R Z5670 u106 106),Z1815,Z1815⟩,⟨(R Z2506 u128 128),(R Z6790 u47 47),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3418,(R Z7788 u47 47),Z3418,Z3418⟩⟩,⟨⟨Z917,(R Z4873 u78 78),Z917,Z917⟩,⟨Z1973,Z5797,Z1973,Z1973⟩,⟨Z2713,(R Z7006 u47 47),Z2713,Z2713⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z3996 u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1192,(R Z5225 u106 106),Z1192,Z1192⟩,⟨Z2198,Z6210,Z2198,Z2198⟩,⟨Z2898,(R (R Z7277 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z353 4),Z4528,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u63 Z1568 63),Z5539,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2334,(R (R Z6650 u64 64) u128 128),Z2334,Z2334⟩,⟨Z3092,(R (R Z7478 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R Z650 u78 78),(R Z4778 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u68 Z1853 68),Z5700,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2608,Z6869,Z2608,Z2608⟩,⟨Z3472,(R Z7824 u47 47),Z3472,Z3472⟩⟩,⟨⟨(R u4 Z980 4),(R Z4892 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2013,Z5825,Z2013,Z2013⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7036 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4035 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u90 Z1333 90),Z5260,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2230,(R (R Z6289 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u57 Z2926 57),(R (R Z7342 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4601,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1659,Z5557,Z1659,Z1659⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6702 u47 47),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3201,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z706 15),(R Z4838 u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u117 Z1903 117),Z5745,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2665,Z6910,Z2665,Z2665⟩,Z3582⟩,⟨⟨(R u53 Z1038 53),(R Z5109 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2038,Z5850,Z2038,Z2038⟩,⟨Z2753,(R (R Z7081 u64 64) u128 128),Z2753,Z2753⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1135,(R (R Z5153 u86 86) u106 106),Z1135,Z1135⟩,⟨Z2072,Z6006,Z2072,Z2072⟩,⟨(R u63 (R u53 Z2808 53) 63),(R Z7184 u46 46),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨Z250,Z4231,Z250,Z250⟩,⟨Z1447,Z5289,Z1447,Z1447⟩,⟨Z2264,Z6462,Z2264,Z2264⟩,⟨(R u57 Z2952 57),Z7421,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4701,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1764 u106 106),Z5582,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2485,(R Z6761 u47 47),Z2485,Z2485⟩,⟨Z3353,(R (R Z7753 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4860 u78 78) u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1957,(R Z5776 u106 106),Z1957,Z1957⟩,⟨Z2697,(R (R Z6945 u64 64) u128 128),Z2697,Z2697⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3880,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1172,(R Z5176 u86 86),Z1172,Z1172⟩,⟨(R u121 Z2126 121),Z6122,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2865,(R (R Z7237 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R Z332 u79 79),Z4402,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1500,(R Z5522 u106 106),Z1500,Z1500⟩,⟨(R Z2294 u106 106),(R Z6556 u46 46),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3028 121),(R (R Z7460 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4762 u78 78) u86 86),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u4 Z1822 4),Z5675,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6825 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3427,(R (R (R Z7795 u47 47) u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u91 Z948 91),(R Z4878 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1977,Z5807,Z1977,Z1977⟩,⟨Z2717,(R (R Z7015 u64 64) u128 128),Z2717,Z2717⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4007 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1208 u32 32),Z5229,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2214 u47 47),(R (R Z6230 u64 64) u128 128),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z2907 u128 128),(R (R Z7286 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z367 68),Z4548,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1581 96),(R Z5544 u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2345,(R Z6662 u47 47),Z2345,Z2345⟩,⟨(R Z3102 u92 92),(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z655,(R Z4782 u78 78),Z655,Z655⟩,⟨(R u68 Z1860 68),(R Z5713 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2634,(R (R Z6878 u46 46) u47 47),Z2634,Z2634⟩,⟨Z3527,(R Z7834 u47 47),Z3527,Z3527⟩⟩,⟨⟨(R u4 Z987 4),(R Z4898 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2021,Z5830,Z2021,Z2021⟩,⟨(R u117 Z2740 117),(R Z7050 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4041 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u92 92),Z5266,(R (R u90 (R Z1337 u89 89) 90) u92 92),(R (R u90 (R Z1337 u89 89) 90) u92 92)⟩,⟨Z2235,Z6310,Z2235,Z2235⟩,⟨(R u121 Z2930 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4612,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1694 65),Z5562,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2438,Z6715,Z2438,Z2438⟩,⟨(R Z3207 u128 128),(R (R Z7659 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4842 u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u117 Z1911 117),(R Z5754 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2670,Z6917,Z2670,Z2670⟩,Z3589⟩,⟨⟨(R u117 Z1065 117),(R Z5113 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2050,Z5860,Z2050,Z2050⟩,⟨(R u53 Z2757 53),(R (R (R Z7127 u64 64) u92 92) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1154,(R Z5159 u86 86),Z1154,Z1154⟩,⟨Z2078,(R (R Z6026 u64 64) u128 128),Z2078,Z2078⟩,⟨(R u53 Z2818 53),(R Z7191 u92 92),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4243,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1470 u61 61),Z5296,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2273,(R Z6478 u46 46),Z2273,Z2273⟩,⟨(R u121 (R u90 Z2976 90) 121),(R Z7431 u47 47),(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4713,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1788,Z5660,Z1788,Z1788⟩,⟨Z2493,Z6769,Z2493,Z2493⟩,⟨Z3373,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4864 u78 78) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1965,(R Z5781 u106 106),Z1965,Z1965⟩,⟨Z2701,(R Z6979 u47 47),Z2701,Z2701⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3884,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1178,(R Z5183 u86 86),Z1178,Z1178⟩,⟨Z2151,Z6146,Z2151,Z2151⟩,⟨(R Z2881 u64 64),(R Z7261 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4408,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1520,Z5526,Z1520,Z1520⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R Z6597 u64 64) u128 128),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7467 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z609,(R (R Z4766 u78 78) u86 86),Z609,Z609⟩,⟨(R u4 Z1831 4),Z5683,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2576,(R (R (R Z6838 u64 64) u92 92) u128 128),Z2576,Z2576⟩,⟨Z3455,(R (R Z7807 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z956,(R Z4883 u78 78),Z956,Z956⟩,⟨(R Z2001 u47 47),Z5814,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2724 53),(R Z7024 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4012 u78 78) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1217 96),Z5233,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2220,(R Z6250 u92 92),Z2220,Z2220⟩,⟨(R Z2911 u128 128),(R (R Z7292 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4572 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1635 96),(R Z5548 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2377,(R Z6678 u47 47),Z2377,Z2377⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7530 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z663,(R Z4817 u78 78),Z663,Z663⟩,⟨Z1871,Z5726,Z1871,Z1871⟩,⟨Z2646,Z6885,Z2646,Z2646⟩,⟨Z3533,(R Z7840 u47 47),Z3533,Z3533⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z5063 u86 86) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2026,Z5838,Z2026,Z2026⟩,⟨(R u117 Z2744 117),(R Z7064 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4135 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u91 Z1386 91),(R Z5271 u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2239,(R Z6334 u46 46),Z2239,Z2239⟩,⟨(R u121 Z2935 121),(R (R Z7369 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z462,Z4653,Z462,Z462⟩,⟨Z1712,Z5567,Z1712,Z1712⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6728 u47 47),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7681 u64 64) u128 128),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4846 u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1919,(R Z5759 u106 106),Z1919,Z1919⟩,⟨Z2677,Z6924,Z2677,Z2677⟩,Z3595⟩,⟨⟨Z1079,(R Z5132 u86 86),Z1079,Z1079⟩,⟨Z2056,Z5869,Z2056,Z2056⟩,⟨(R u53 Z2761 53),(R Z7141 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3827,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1090,(R Z5144 u86 86),Z1090,Z1090⟩,⟨Z2062,Z5970,Z2062,Z2062⟩,⟨(R u117 Z2782 117),(R (R Z7167 u46 46) u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4183 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u92 92),Z5279,(R (R u91 (R Z1391 u89 89) 91) u92 92),(R (R u91 (R Z1391 u89 89) 91) u92 92)⟩,⟨Z2245,(R Z6358 u92 92),Z2245,Z2245⟩,⟨(R u121 Z2942 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z493,Z4680,Z493,Z493⟩,⟨Z1736,Z5573,Z1736,Z1736⟩,⟨(R (R Z2476 u46 46) u47 47),Z6740,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3331,(R (R (R Z7704 u64 64) u92 92) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4852 u78 78),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R Z1945 u46 46),(R Z5768 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2683,Z6934,Z2683,Z2683⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1161,(R Z5166 u86 86),Z1161,Z1161⟩,⟨Z2083,Z6078,Z2083,Z2083⟩,⟨(R u117 Z2835 117),Z7197,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4376,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1481,Z5303,Z1481,Z1481⟩,⟨Z2285,(R Z6510 u92 92),Z2285,Z2285⟩,⟨(R u63 (R u57 Z3000 57) 63),(R (R (R Z7443 u64 64) u92 92) u128 128),(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4754 u78 78) u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1808,(R Z5667 u106 106),Z1808,Z1808⟩,⟨(R Z2503 u128 128),Z6783,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3413,(R (R Z7781 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u90 Z899 90),(R Z4870 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1970,Z5792,Z1970,Z1970⟩,⟨Z2707,(R (R Z7000 u64 64) u128 128),Z2707,Z2707⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3984 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1185,(R Z5190 u86 86),Z1185,Z1185⟩,⟨(R Z2161 u46 46),Z6174,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2892,(R (R Z7271 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z347 4),Z4493,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z5536,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2325,(R Z6638 u46 46),Z2325,Z2325⟩,⟨(R Z3075 u64 64),Z7474,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4775 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u4 Z1838 4),Z5691,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2600,(R Z6852 u46 46),Z2600,Z2600⟩,⟨Z3469,Z7818,Z3469,Z3469⟩⟩,⟨⟨(R u4 Z973 4),(R Z4889 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2010,Z5821,Z2010,Z2010⟩,⟨(R u53 Z2731 53),(R (R Z7031 u46 46) u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4029 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1253 57),Z5252,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2225,(R Z6280 u46 46),Z2225,Z2225⟩,⟨(R u57 Z2920 57),(R Z7303 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4584 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),Z5554,(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R (R Z6697 u46 46) u64 64) u128 128),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7604 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4822 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u53 Z1885 53),Z5741,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2661,Z6902,Z2661,Z2661⟩,⟨Z3548,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨Z1023,(R (R Z5105 u86 86) u106 106),Z1023,Z1023⟩,⟨Z2032,Z5844,Z2032,Z2032⟩,⟨(R u117 Z2750 117),Z7076,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3831,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1101,(R (R Z5149 u86 86) u106 106),Z1101,Z1101⟩,⟨Z2067,Z5990,Z2067,Z2067⟩,⟨(R Z2805 u86 86),Z7173,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z243,Z4200,Z243,Z243⟩,⟨(R (R Z1418 u26 26) u27 27),Z5285,(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨Z2256,Z6426,Z2256,Z2256⟩,⟨(R u57 Z2948 57),(R (R Z7397 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4694,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1761,Z5578,Z1761,Z1761⟩,⟨Z2481,Z6748,Z2481,Z2481⟩,⟨Z3341,(R Z7737 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z767 15),(R Z4856 u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1950 u46 46),(R Z5772 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2693,Z6941,Z2693,Z2693⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3877,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1166,(R Z5172 u86 86),Z1166,Z1166⟩,⟨(R u121 Z2121 121),(R (R Z6100 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2848 117),Z7220,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4392,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1497,Z5308,Z1497,Z1497⟩,⟨(R Z2291 u106 106),(R (R (R Z6530 u64 64) u92 92) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 (R u57 Z3011 57) 63),Z7456,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4759 u78 78) u86 86),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1816,Z5672,Z1816,Z1816⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6792 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3420,(R (R Z7790 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨Z924,(R Z4874 u78 78),Z924,Z924⟩,⟨Z1974,Z5798,Z1974,Z1974⟩,⟨Z2714,(R (R Z7008 u64 64) u128 128),Z2714,Z2714⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4003 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1198,Z5226,Z1198,Z1198⟩,⟨(R Z2210 u47 47),(R Z6218 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2901,(R Z7279 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z361 68),Z4533,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5540,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2336,Z6654,Z2336,Z2336⟩,⟨(R Z3099 u128 128),(R Z7480 u47 47),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4779 u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u68 Z1854 68),Z5702,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2611,(R Z6870 u46 46),Z2611,Z2611⟩,⟨Z3488,Z7825,Z3488,Z3488⟩⟩,⟨⟨(R u4 Z982 4),(R Z4894 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2014,Z5826,Z2014,Z2014⟩,⟨(R u117 Z2737 117),Z7038,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3737⟩⟩,⟨⟨⟨Z175,(R Z4036 u78 78),Z175,Z175⟩,⟨(R u90 Z1334 90),Z5262,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2232,(R (R Z6292 u64 64) u128 128),Z2232,Z2232⟩,⟨(R u57 Z2927 57),(R (R (R Z7352 u64 64) u92 92) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4604,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1663 1),Z5559,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2428,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2428,Z2428⟩,⟨Z3203,(R (R Z7632 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4839 u78 78) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u117 Z1905 117),Z5747,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2666,(R Z6913 u46 46),Z2666,Z2666⟩,Z3583⟩,⟨⟨(R u53 Z1043 53),(R Z5110 u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2044,Z5854,Z2044,Z2044⟩,⟨(R u53 Z2754 53),(R Z7114 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1141,(R (R Z5154 u86 86) u106 106),Z1141,Z1141⟩,⟨Z2073,Z6010,Z2073,Z2073⟩,⟨(R u53 Z2809 53),(R Z7185 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z251,Z4233,Z251,Z251⟩,⟨Z1452,Z5290,Z1452,Z1452⟩,⟨Z2266,Z6466,Z2266,Z2266⟩,⟨(R u57 Z2954 57),(R (R Z7422 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4703,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1765,Z5584,Z1765,Z1765⟩,⟨Z2487,(R (R Z6763 u64 64) u128 128),Z2487,Z2487⟩,⟨Z3355,(R (R Z7758 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4861 u78 78) u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1959,(R Z5777 u106 106),Z1959,Z1959⟩,⟨Z2698,(R (R Z6958 u64 64) u128 128),Z2698,Z2698⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3881,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1175,(R Z5179 u86 86),Z1175,Z1175⟩,⟨(R u121 Z2128 121),(R Z6126 u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2871,(R (R Z7245 u47 47) u92 92),Z2871,Z2871⟩⟩,⟨⟨(R Z333 u79 79),Z4404,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1508,Z5523,Z1508,Z1508⟩,⟨Z2295,(R (R Z6568 u64 64) u128 128),Z2295,Z2295⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7461,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z599,(R (R Z4763 u78 78) u86 86),Z599,Z599⟩,⟨(R u4 Z1825 4),Z5676,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6828 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3428,(R (R Z7796 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z950,(R Z4879 u78 78),Z950,Z950⟩,⟨Z1984,Z5808,Z1984,Z1984⟩,⟨Z2718,(R Z7018 u46 46),Z2718,Z2718⟩,Z3712⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4008 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1213 96),Z5230,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2215 u47 47),(R (R Z6232 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2908,(R (R Z7287 u46 46) u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z371 68),(R Z4556 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5545 u106 106),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2346,Z6666,Z2346,Z2346⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (R Z7487 u47 47) u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z657,(R Z4814 u78 78),Z657,Z657⟩,⟨(R u68 Z1862 68),(R Z5714 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2635,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2635,Z2635⟩,⟨Z3528,Z7835,Z3528,Z3528⟩⟩,⟨⟨(R u4 Z989 4),(R Z4899 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2023,Z5832,Z2023,Z2023⟩,⟨(R u117 Z2741 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4043 u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u92 92),(R Z5268 u106 106),(R (R u90 (R Z1338 u89 89) 90) u92 92),(R (R u90 (R Z1338 u89 89) 90) u92 92)⟩,⟨Z2236,Z6322,Z2236,Z2236⟩,⟨(R u121 Z2931 121),Z7365,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z436 u89 89),Z4613,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u65 Z1698 65),Z5563,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2449 u79 79),Z6716,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨(R Z3208 u128 128),(R (R Z7666 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4843 u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u117 Z1913 117),(R Z5756 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2671,Z6918,Z2671,Z2671⟩,Z3591⟩,⟨⟨(R u117 Z1067 117),(R (R Z5128 u86 86) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2052,Z5863,Z2052,Z2052⟩,⟨(R u53 Z2758 53),(R Z7133 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1155,(R Z5161 u86 86),Z1155,Z1155⟩,⟨Z2079,Z6034,Z2079,Z2079⟩,⟨(R u63 (R u53 Z2820 53) 63),Z7193,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R Z277 u86 86),Z4247,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1471 u61 61),Z5298,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2274,Z6486,Z2274,Z2274⟩,⟨(R u121 Z2977 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4715,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1789,Z5661,Z1789,Z1789⟩,⟨Z2495,(R Z6775 u46 46),Z2495,Z2495⟩,⟨Z3375,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4865 u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1966,(R Z5783 u106 106),Z1966,Z1966⟩,⟨Z2703,(R (R Z6981 u64 64) u128 128),Z2703,Z2703⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3885,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1179,(R Z5184 u86 86),Z1179,Z1179⟩,⟨(R Z2157 u46 46),Z6150,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2883 u64 64),(R Z7262 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4412,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1521 u26 26) u32 32),Z5527,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6600 u64 64) u128 128),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3052,Z7468,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z615 15),(R Z4770 u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u4 Z1833 4),Z5684,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2581,Z6843,Z2581,Z2581⟩,⟨Z3456,(R (R Z7812 u46 46) u47 47),Z3456,Z3456⟩⟩,⟨⟨(R u91 Z958 91),(R Z4884 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2002 u47 47),Z5817,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2725 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4016 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1218,Z5247,Z1218,Z1218⟩,⟨Z2221,Z6254,Z2221,Z2221⟩,⟨(R u57 Z2914 57),Z7297,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4576 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1640 96),(R Z5549 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2382,Z6682,Z2382,Z2382⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z664,(R Z4818 u78 78),Z664,Z664⟩,⟨(R u53 Z1874 53),Z5728,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2647,Z6895,Z2647,Z2647⟩,⟨Z3536,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5067 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2027,Z5839,Z2027,Z2027⟩,⟨(R u117 Z2745 117),(R Z7065 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4156 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z1387 91),(R Z5273 u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2240,(R Z6336 u46 46),Z2240,Z2240⟩,⟨(R u121 Z2936 121),(R Z7380 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z464 u26 26),Z4660,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1720,Z5568,Z1720,Z1720⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z6730 u64 64) u128 128),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4847 u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1924,(R Z5762 u106 106),Z1924,Z1924⟩,⟨Z2678,Z6927,Z2678,Z2678⟩,Z3596⟩,⟨⟨Z1082,(R Z5134 u86 86),Z1082,Z1082⟩,⟨Z2058,Z5954,Z2058,Z2058⟩,⟨(R u53 Z2762 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3828,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1091,(R Z5145 u86 86),Z1091,Z1091⟩,⟨Z2064,Z5974,Z2064,Z2064⟩,⟨(R u117 Z2784 117),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4184 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5281,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2248,Z6394,Z2248,Z2248⟩,⟨(R u121 (R Z2945 u89 89) 121),(R (R Z7392 u46 46) u47 47),(R u121 (R Z2945 u89 89) 121),(R u121 (R Z2945 u89 89) 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4683,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1744,Z5574,Z1744,Z1744⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6744 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3333,(R (R Z7724 u47 47) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z758,(R Z4853 u78 78),Z758,Z758⟩,⟨(R Z1946 u46 46),(R Z5769 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2684,Z6937,Z2684,Z2684⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1162,(R Z5168 u86 86),Z1162,Z1162⟩,⟨(R u57 Z2086 57),Z6082,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2836 117),(R Z7198 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 Z290 15),Z4380,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1487,Z5304,Z1487,Z1487⟩,⟨Z2287,(R Z6514 u92 92),Z2287,Z2287⟩,⟨(R u57 Z3001 57),(R Z7449 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4756 u78 78) u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1813,(R Z5668 u106 106),Z1813,Z1813⟩,⟨(R Z2504 u128 128),Z6787,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3415,(R Z7784 u47 47),Z3415,Z3415⟩⟩,⟨⟨(R u90 Z905 90),(R Z4871 u78 78),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1971,Z5793,Z1971,Z1971⟩,⟨Z2709,Z7004,Z2709,Z2709⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3993 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1186,Z5223,Z1186,Z1186⟩,⟨(R Z2162 u46 46),Z6186,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2895,(R Z7274 u46 46),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z351 4),Z4508,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1553,Z5537,Z1553,Z1553⟩,⟨Z2328,(R Z6642 u47 47),Z2328,Z2328⟩,⟨Z3076,(R Z7475 u46 46),Z3076,Z3076⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4776 u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u68 Z1848 68),Z5698,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2602,(R Z6853 u47 47),Z2602,Z2602⟩,⟨Z3470,Z7821,Z3470,Z3470⟩⟩,⟨⟨(R u4 Z976 4),(R Z4890 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2011,Z5823,Z2011,Z2011⟩,⟨(R u53 Z2732 53),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4032 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1254 57),Z5254,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2226,(R Z6282 u47 47),Z2226,Z2226⟩,⟨(R u57 Z2921 57),(R Z7304 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4596,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z5555,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R Z2398 u78 78),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z7622 u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4823 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u53 Z1888 53),Z5743,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2662,Z6908,Z2662,Z2662⟩,⟨Z3550,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5107 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2033,Z5847,Z2033,Z2033⟩,⟨(R u117 Z2751 117),(R Z7078 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,(R (R Z5150 u86 86) u106 106),Z1129,Z1129⟩,⟨Z2070,Z5994,Z2070,Z2070⟩,⟨Z2806,Z7179,Z2806,Z2806⟩⟩,⟨⟨Z248,Z4212,Z248,Z248⟩,⟨(R (R Z1419 u27 27) u32 32),Z5286,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2258,(R (R Z6446 u64 64) u128 128),Z2258,Z2258⟩,⟨(R u57 Z2949 57),(R Z7412 u92 92),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4696,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1762 u106 106),Z5579,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2482,Z6749,Z2482,Z2482⟩,⟨Z3351,(R (R Z7740 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z771,(R Z4857 u78 78),Z771,Z771⟩,⟨Z1952,(R Z5774 u106 106),Z1952,Z1952⟩,⟨Z2694,(R Z6942 u46 46),Z2694,Z2694⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3878,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1167,(R Z5174 u86 86),Z1167,Z1167⟩,⟨(R u121 Z2123 121),Z6106,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2857 u127 127),(R (R Z7226 u64 64) u128 128),(R Z2857 u127 127),(R Z2857 u127 127)⟩⟩,⟨⟨(R Z329 u79 79),Z4396,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1498 u89 89),Z5310,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R Z2292 u106 106),Z6538,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3013 57),(R Z7457 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4760 u78 78) u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1817,Z5673,Z1817,Z1817⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6798,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3422,(R (R Z7791 u46 46) u47 47),Z3422,Z3422⟩⟩,⟨⟨(R Z938 u27 27),(R Z4876 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1975,Z5799,Z1975,Z1975⟩,⟨Z2715,Z7009,Z2715,Z2715⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4004 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1203 u32 32),Z5227,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2212 u47 47),(R Z6222 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2904,(R Z7280 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z365 68),Z4544,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5542 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2342,(R Z6658 u46 46),Z2342,Z2342⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7482 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z653,(R Z4780 u78 78),Z653,Z653⟩,⟨(R u68 Z1857 68),Z5703,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2613,(R (R Z6873 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3498,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z984 4),(R Z4895 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2018,Z5828,Z2018,Z2018⟩,⟨(R u117 Z2738 117),(R Z7042 u92 92),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4039 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),Z5264,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩,⟨Z2233,Z6298,Z2233,Z2233⟩,⟨(R u57 Z2928 57),(R Z7358 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4608,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1689 65),Z5560,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2429,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2429,Z2429⟩,⟨(R Z3205 u128 128),(R (R (R Z7642 u64 64) u92 92) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4840 u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u117 Z1907 117),Z5748,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2667,(R Z6914 u47 47),Z2667,Z2667⟩,Z3585⟩,⟨⟨(R u117 Z1062 117),(R Z5111 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2045,Z5855,Z2045,Z2045⟩,⟨(R u53 Z2755 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1151,(R (R Z5155 u86 86) u106 106),Z1151,Z1151⟩,⟨Z2076,(R Z6018 u47 47),Z2076,Z2076⟩,⟨(R u53 Z2810 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z254,Z4237,Z254,Z254⟩,⟨Z1453,Z5294,Z1453,Z1453⟩,⟨Z2267,Z6470,Z2267,Z2267⟩,⟨(R u121 Z2973 121),Z7428,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4710,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1782,(R Z5653 u106 106),Z1782,Z1782⟩,⟨Z2489,Z6764,Z2489,Z2489⟩,⟨Z3357,(R (R Z7762 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4862 u78 78) u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1961,(R Z5779 u106 106),Z1961,Z1961⟩,⟨Z2699,(R (R Z6970 u64 64) u128 128),Z2699,Z2699⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3882,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1176,(R Z5180 u86 86),Z1176,Z1176⟩,⟨(R Z2131 u106 106),Z6130,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2878,(R (R (R Z7247 u64 64) u92 92) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z334,Z4405,Z334,Z334⟩,⟨Z1509,Z5524,Z1509,Z1509⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6578,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R u121 Z3039 121),Z7462,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z602 15),(R (R Z4764 u78 78) u86 86),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u4 Z1827 4),Z5677,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6832 u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3451,Z7797,Z3451,Z3451⟩⟩,⟨⟨(R u91 Z952 91),(R Z4880 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1990,Z5811,Z1990,Z1990⟩,⟨(R u53 Z2721 53),(R Z7019 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4009 u78 78) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1215,Z5231,Z1215,Z1215⟩,⟨Z2216,Z6234,Z2216,Z2216⟩,⟨(R Z2909 u128 128),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4568 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1590 91),(R Z5546 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2347,(R (R Z6670 u64 64) u128 128),Z2347,Z2347⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7488 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z658,(R Z4815 u78 78),Z658,Z658⟩,⟨(R u68 Z1863 68),(R Z5715 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2639,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2639,Z2639⟩,⟨Z3530,(R (R Z7837 u46 46) u47 47),Z3530,Z3530⟩⟩,⟨⟨(R u4 Z990 4),(R Z4901 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2024,Z5833,Z2024,Z2024⟩,⟨(R u117 Z2742 117),Z7053,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4044 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1384 91),(R Z5269 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2237,Z6326,Z2237,Z2237⟩,⟨(R u121 Z2932 121),(R Z7366 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z440,Z4629,Z440,Z440⟩,⟨(R u65 Z1700 65),Z5564,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6719,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3209,(R (R Z7672 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z716 15),(R Z4844 u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u117 Z1914 117),(R Z5757 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2672,Z6922,Z2672,Z2672⟩,Z3593⟩,⟨⟨(R u117 Z1069 117),(R Z5129 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2053,Z5864,Z2053,Z2053⟩,⟨(R u53 Z2759 53),(R Z7134 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1156,(R Z5162 u86 86),Z1156,Z1156⟩,⟨Z2080,Z6038,Z2080,Z2080⟩,⟨(R u63 (R u53 Z2821 53) 63),Z7194,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4248,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1472 u61 61),Z5299,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2275,(R (R Z6490 u64 64) u128 128),Z2275,Z2275⟩,⟨(R u121 (R u90 Z2979 90) 121),(R (R Z7440 u46 46) u92 92),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4721,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1796,(R Z5663 u106 106),Z1796,Z1796⟩,⟨Z2498,(R Z6776 u47 47),Z2498,Z2498⟩,⟨Z3376,(R (R Z7768 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4866 u78 78) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1967,(R Z5784 u106 106),Z1967,Z1967⟩,⟨Z2704,(R (R Z6989 u47 47) u92 92),Z2704,Z2704⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3886,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1180,(R Z5185 u86 86),Z1180,Z1180⟩,⟨(R Z2158 u46 46),Z6162,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z2884 u64 64),(R (R Z7264 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4416,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5528,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R (R Z2321 u47 47) u61 61),(R (R Z6626 u64 64) u128 128),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3072,(R Z7470 u46 46),Z3072,Z3072⟩⟩,⟨⟨Z644,(R Z4772 u78 78),Z644,Z644⟩,⟨(R u4 Z1834 4),Z5685,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2582,(R Z6844 u46 46),Z2582,Z2582⟩,⟨Z3462,(R Z7813 u46 46),Z3462,Z3462⟩⟩,⟨⟨(R u91 Z961 91),(R Z4885 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2003 u47 47),Z5818,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2726 53),(R Z7027 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4020 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1226 96),(R Z5248 u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2222,Z6269,Z2222,Z2222⟩,⟨(R u57 Z2916 57),Z7298,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4579 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1646 96),Z5551,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2388,(R (R Z6686 u64 64) u128 128),Z2388,Z2388⟩,⟨Z3158,(R (R Z7577 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z666,(R Z4819 u78 78),Z666,Z666⟩,⟨(R u53 Z1877 53),Z5729,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2649,(R Z6898 u47 47),Z2649,Z2649⟩,⟨Z3540,(R (R Z7843 u46 46) u47 47),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5070 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2028,Z5840,Z2028,Z2028⟩,⟨(R u117 Z2747 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4168 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),(R Z5274 u106 106),(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩,⟨Z2241,Z6342,Z2241,Z2241⟩,⟨(R u121 Z2937 121),Z7383,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z466 u26 26),Z4673,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1729,Z5569,Z1729,Z1729⟩,⟨Z2454,Z6732,Z2454,Z2454⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R (R Z7686 u47 47) u64 64) u128 128),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z4849 u78 78) u106 106),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1925,(R Z5764 u106 106),Z1925,Z1925⟩,⟨Z2679,(R Z6928 u46 46),Z2679,Z2679⟩,Z3603⟩,⟨⟨Z1084,(R Z5135 u86 86),Z1084,Z1084⟩,⟨Z2059,Z5958,Z2059,Z2059⟩,⟨(R u53 Z2763 53),(R Z7159 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3809⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33041 ok33041)
