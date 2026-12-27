import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s12668 : Store4 := (node (node (node (node (node (lf 548875) (lf 8523341855) (lf 3522881) (lf 9298194935630231552044)) (node (lf 14027071633) (lf 52232775721031) (lf 783713205641134110) (lf 1144016568390189114)) (node (lf 8412490009117514285188) (lf 909355) (lf 138547525812302) (lf 828740403070435342)) (node (lf 12550840499) (lf 66527500640313) (lf 138546787237916) (lf 1153030368069730352))) (node (node (lf 581639) (lf 1630279) (lf 3514795) (lf 95665565319214)) (node (lf 84023517438318590189256710) (lf 14564384921) (lf 94566926090284) (lf 1144031961552699470)) (node (lf 12416524455) (lf 17248886961) (lf 1144052852877934716) (lf 140750106034196)) (node (lf 4228325399) (lf 14093884496544902529118) (lf 9371720695450234617886) (lf 101161378742328))) (node (node (lf 1384593) (lf 14564270279) (lf 3424627) (lf 9297996781644673400884)) (node (lf 14563942553) (lf 827491) (lf 1135002772535476270) (lf 720654015100207116)) (node (lf 103365905588364) (lf 2023669) (lf 94563234840604) (lf 140747555454998)) (node (lf 12416516248) (lf 3383707) (lf 1134993975838081054) (lf 140753059151976))) (node (node (lf 86871083442310) (lf 52232104501263) (lf 3383707) (lf 1026922976333381690)) (node (lf 10671546511) (lf 128108608413863) (lf 1135009369605242938) (lf 140750105968652)) (node (lf 1450033) (lf 2007221) (lf 1035926877187244060) (lf 140750240350270)) (node (lf 138551150149804) (lf 3457325) (lf 1144001175227400222) (lf 138551150149804)))) (node (node (node (lf 1204359) (lf 140200551768223) (lf 3162439) (lf 837765193437495342)) (node (lf 1220755) (lf 103367511432038939215052822) (lf 963857190736281630) (lf 139646433083468)) (node (lf 96218610196643) (lf 7315693645) (lf 125353252028516) (lf 1153030365788028942)) (node (lf 1482805) (lf 113643491687329514818043960) (lf 1144031961552699420) (lf 140749300285488))) (node (node (lf 1630343) (lf 117661167575174) (lf 3408231) (lf 963865985822670894)) (node (lf 963857191877664902) (lf 69825364418639) (lf 1035922481221517356) (lf 1035945570093285462)) (node (lf 15637749925) (lf 17181769904) (lf 837756396002066460) (lf 87970997305366)) (node (lf 11437512784544570687510) (lf 115457101795695841518534718) (lf 810734802398773278) (lf 104466221858878))) (node (node (lf 7379454317793767374980) (lf 15638077641) (lf 3424633) (lf 963869284357554228)) (node (lf 1532051) (lf 107598678076773038304280644) (lf 98964972617780) (lf 103364831576076)) (node (lf 26941189349391) (lf 2007157) (lf 810743593928343580) (lf 140749300826160)) (node (lf 1414197357364863026) (lf 3260685) (lf 1134993975838097438) (lf 972886377337913414))) (node (node (lf 5435957263) (lf 12396576851988690042896) (lf 3506559) (lf 8412679170193105797178)) (node (lf 10805829777) (lf 135255433986214) (lf 1144016568994218042) (lf 846758103335731214)) (node (lf 11215841098488869093392) (lf 8121147479) (lf 102259682131996) (lf 6789194542823244169252)) (node (lf 4228341791) (lf 3424565) (lf 9297942734051098345516) (lf 4228341791)))) (node (node (node (lf 565253) (lf 139650795946142) (lf 3490127) (lf 9297996778346138517550)) (node (lf 1220629) (lf 135254427492502) (lf 1134993975837704197) (lf 1135024762163740748)) (node (lf 1035920284480454790) (lf 7315497005) (lf 126452763656294) (lf 720658413683654676)) (node (lf 103916265447573) (lf 2072701) (lf 138546787581980) (lf 855785090444673080))) (node (node (lf 1253511) (lf 5973286983) (lf 3359083) (lf 1035923579860729902)) (node (lf 5972893717) (lf 17248755921) (lf 1144008872278605868) (lf 1144039658134372452)) (node (lf 3154485291) (lf 958563) (lf 1026907583170199580) (lf 1153018271696814102)) (node (lf 3825639465) (lf 17114775742) (lf 8486340030305348829214) (lf 108864268386374))) (node (node (lf 81000833945388945089052676) (lf 51132458639373) (lf 3219847) (lf 102259816497210)) (node (lf 34636696838159) (lf 127558718357668) (lf 98964972961844) (lf 6789140486433576091660)) (node (lf 61026184060943) (lf 8389566565) (lf 963865983540641820) (lf 140749837697080)) (node (lf 12819341499) (lf 3195157) (lf 9298122870339612098590) (lf 140751447769168))) (node (node (lf 9731956877) (lf 16443449493) (lf 102263641554972) (lf 9371909862027747311674)) (node (lf 97867676287139) (lf 15638257865) (lf 125353251864652) (lf 103364831592462)) (node (lf 11879686313) (lf 1040503) (lf 1035930175722176540) (lf 1153022670817132582)) (node (lf 1040447) (lf 3522871) (lf 7896044227642150830124) (lf 1040447)))) (node (node (node (lf 1613957) (lf 21475344432) (lf 3178841) (lf 95665565302830)) (node (lf 12147957909) (lf 66526426882073) (lf 1144001175697211422) (lf 139646433427532)) (node (lf 3825606697) (lf 8523735119) (lf 138547525812344) (lf 1153018271562596372)) (node (lf 9002857885867424759956) (lf 14020088513050675347548) (lf 774706002561171486) (lf 7969885253729721565240))) (node (node (lf 1253509) (lf 7047094345) (lf 3539307) (lf 837768491838160948)) (node (lf 10805780629) (lf 17181638864) (lf 95666437734446) (lf 140747018821646)) (node (lf 26941055131685) (lf 811091) (lf 1144001175226662940) (lf 828744801116946454)) (node (lf 8120639513) (lf 2105597) (lf 86866653708318) (lf 140751985410136))) (node (node (lf 43433863667727) (lf 12249124504285601103884) (lf 3441021) (lf 102262635069498)) (node (lf 1288081174635470870) (lf 108203214782563847118798918) (lf 102263507484730) (lf 828739303558807564)) (node (lf 104465417232550) (lf 2072821) (lf 837768490630152220) (lf 12617777246)) (node (lf 139100906021037) (lf 3490079) (lf 9371972897029367824414) (lf 139100906021037))) (node (node (lf 10805715085) (lf 134154915709076) (lf 138547391594524) (lf 1035930176930496570)) (node (lf 99517145063587) (lf 909421) (lf 139647037456460) (lf 140748226936846)) (node (lf 434227) (lf 17114783975) (lf 117653516156956) (lf 1153030367398641702)) (node (lf 4228341791) (lf 3473723) (lf 963864884029259820) (lf 4228341791))))) (node (node (node (node (lf 548883) (lf 105015911243935) (lf 3547567) (lf 1135001672419835948)) (node (lf 14027202705) (lf 52232775720983) (lf 837756401035460638) (lf 9372080998813587701818)) (node (lf 1368103) (lf 811051) (lf 139647037456462) (lf 103363623223310)) (node (lf 12148170915) (lf 13872496543863466164312) (lf 139646433083420) (lf 1153035865627951152))) (node (node (lf 1171591) (lf 47834058006599) (lf 3391845) (lf 1135002771931119662)) (node (lf 118208171548823) (lf 1777865) (lf 94566926106668) (lf 126451891093582)) (node (lf 15637749927) (lf 15638077617) (lf 774706000279355420) (lf 828750302433181718)) (node (lf 3825524759) (lf 14093884496544902529086) (lf 7895990176750040891422) (lf 140749837140024))) (node (node (lf 1646737) (lf 14027399365) (lf 3252619) (lf 963869282075770932)) (node (lf 14564139161) (lf 843875) (lf 1135002772669693998) (lf 846754804666581004)) (node (lf 103365704188044) (lf 2007219) (lf 963864884028997660) (lf 828753601639153702)) (node (lf 101716906541208) (lf 3178761) (lf 1144001175227039774) (lf 104459913625662))) (node (node (lf 95668115988614) (lf 12322920488879407095878) (lf 3408255) (lf 1035930175722340410)) (node (lf 12819095703) (lf 135255501365446) (lf 1135009369739460666) (lf 855760901323079692)) (node (lf 3288719405) (lf 2023543) (lf 98964099989532) (lf 10738188380)) (node (lf 1564735) (lf 3408175) (lf 9372080983420424912926) (lf 1564735)))) (node (node (node (lf 89070240841860) (lf 105015844126878) (lf 3260743) (lf 7896044228741662457902)) (node (lf 1237139) (lf 103367511432038389123694614) (lf 1035914784774340638) (lf 1026938369496236108)) (node (lf 127005338427555) (lf 7315693613) (lf 1135032459349426276) (lf 1153035863346249742)) (node (lf 11363716797751741530148) (lf 1024123) (lf 125352379449372) (lf 855787295641944120))) (node (node (lf 598033) (lf 126457260597382) (lf 3424615) (lf 9298122879135705120814)) (node (lf 963857191810515078) (lf 52232641437727) (lf 94566926450732) (lf 9298194958719975735382)) (node (lf 12416589993) (lf 15570960560) (lf 86866519113756) (lf 87970997321750)) (node (lf 11437512784544570589206) (lf 141304358953151) (lf 9371756724247253647390) (lf 140750240579646))) (node (node (lf 1006739467) (lf 15638143177) (lf 3449251) (lf 1035926878395613236)) (node (lf 12483543186) (lf 107598678076773038304280612) (lf 963869285229969460) (lf 855771899526365196)) (node (lf 26941189316623) (lf 8389599349) (lf 837765192095219740) (lf 103366442352696)) (node (lf 1414197357364863018) (lf 3162383) (lf 1144001175227056158) (lf 108857960136774))) (node (node (lf 3288473613) (lf 1712329) (lf 3539327) (lf 8486466146488078221370)) (node (lf 88521290481808) (lf 1908841) (lf 8926117964) (lf 720658413281001486)) (node (lf 11879702701) (lf 991351) (lf 102259816349724) (lf 1153022670682914852)) (node (lf 8523341883) (lf 3408183) (lf 810742498980167724) (lf 8523341883)))) (node (node (node (lf 1155205) (lf 4228325425) (lf 3178833) (lf 9371783754641110941742)) (node (lf 10182728842672787832836) (lf 135254360244374) (lf 1134993976442454046) (lf 1144031961552699468)) (node (lf 1035923583082487942) (lf 8523735143) (lf 1135033558861054054) (lf 846759203250028564)) (node (lf 103915996881045) (lf 1711436586065756268) (lf 139646433427484) (lf 855785090578890808))) (node (node (lf 1384583) (lf 5436416069) (lf 3391851) (lf 9298194936729743179822)) (node (lf 10268893333) (lf 14564335777) (lf 810743599364210734) (lf 1135033558257041510)) (node (lf 3959791659) (lf 958515) (lf 1035914782559158300) (lf 7010591492808599076886)) (node (lf 8120639541) (lf 17249067261) (lf 837756400163045406) (lf 140750777450566))) (node (node (lf 94567664820356) (lf 59929625468941) (lf 3375485) (lf 963872580610654266)) (node (lf 52228882882575) (lf 1099005867796758692) (lf 98965107179572) (lf 846766899294666764)) (node (lf 91277957943850287122169894) (lf 8389566517) (lf 95665565057052) (lf 104466222415934)) (node (lf 104466222637234) (lf 3277077) (lf 9371909846634584522782) (lf 140751984640088))) (node (node (lf 10805715087) (lf 16376332484) (lf 9060335644) (lf 8486529196882861523002)) (node (lf 1351717) (lf 15638257833) (lf 138547391594572) (lf 855771899660582926)) (node (lf 11879686289) (lf 7986798679) (lf 102262634922012) (lf 891816091453014054)) (node (lf 4228243487) (lf 3359035) (lf 837764096744439852) (lf 4228243487)))) (node (node (node (lf 122887) (lf 1613893) (lf 3211609) (lf 1135002771931103278)) (node (lf 810731505810817156) (lf 1549287205854838808) (lf 1144001175831429150) (lf 1035945568885194830)) (node (lf 7046832169) (lf 8523735087) (lf 139646903238776) (lf 828743701605318676)) (node (lf 9002839869819446395028) (lf 17181942004) (lf 7895981169550786134046) (lf 891813887597920312))) (node (node (lf 1384581) (lf 7047159881) (lf 3285391) (lf 837768491972378676)) (node (lf 12416393365) (lf 14497218720) (lf 1026916381478387758) (lf 140748629237798)) (node (lf 11068532859376786292748) (lf 811059) (lf 783720896249823260) (lf 103364160094230)) (node (lf 12416614568) (lf 3416479) (lf 963857187447865374) (lf 12617236572))) (node (node (lf 81605370651179753903570950) (lf 52232238784583) (lf 3473789) (lf 1135009369000869946)) (node (lf 10805829783) (lf 108203214782563847118798886) (lf 1026922978548154426) (lf 1153022669072302092)) (node (lf 96768768655502) (lf 16980549813) (lf 98961147199516) (lf 17181409440)) (node (lf 139100905971885) (lf 3522847) (lf 9298194927933650157598) (lf 139100905971885))) (node (node (lf 11879456909) (lf 16376168596) (lf 139646432673797) (lf 9298194943326812946490)) (node (lf 99517413499043) (lf 893027) (lf 117656804573262) (lf 1153012773601722382)) (node (lf 3959857203) (lf 17114783959) (lf 139646433067036) (lf 140748629196838)) (node (lf 8523341883) (lf 3522875) (lf 94566053675052) (lf 8523341883))))) (node (node (node (node (lf 1204357) (lf 140200551866543) (lf 3227973) (lf 1144008871808794668)) (node (lf 1543675923) (lf 48934106488855) (lf 86870478913566) (lf 126450682937420)) (node (lf 6912598055) (lf 13355992209000642658346) (lf 117656670634070) (lf 140750105985038)) (node (lf 12148170899) (lf 13872496543863466164280) (lf 117655797940252) (lf 1153040263674527792))) (node (node (lf 1237127) (lf 56630687948871) (lf 3457381) (lf 1144009971320078382)) (node (lf 711652314142883974) (lf 1777817) (lf 963864887183458348) (lf 138546787582030)) (node (lf 11879653541) (lf 17248690353) (lf 783713199668314140) (lf 103364831658006)) (node (lf 4228177943) (lf 14093884496544902398014) (lf 9371729702649489375262) (lf 140749837156408))) (node (node (lf 1384601) (lf 14564270277) (lf 3375481) (lf 98964100186164)) (node (lf 1302675) (lf 1876069) (lf 1144009971790233646) (lf 720658413146783756)) (node (lf 1433647) (lf 2023603) (lf 94566053412892) (lf 103365234393126)) (node (lf 1531963) (lf 3260681) (lf 963857187447881758) (lf 140750239809598))) (node (node (lf 1140973581) (lf 12322920488879407095822) (lf 3441023) (lf 102262635085882)) (node (lf 12819095695) (lf 135255501365414) (lf 1144016568389681157) (lf 140746884349964)) (node (lf 3288703017) (lf 8523817079) (lf 1135006070465789980) (lf 17181179998)) (node (lf 516155) (lf 3522863) (lf 7895990184446622285868) (lf 516155)))) (node (node (node (lf 106501) (lf 139650796044462) (lf 3457357) (lf 8412553062806469427246)) (node (lf 12013723795) (lf 135254427492550) (lf 86870345056286) (lf 1035945568885194828)) (node (lf 783718705347707014) (lf 8389501005) (lf 1144039658604183652) (lf 140747018567694)) (node (lf 11363716797751741530132) (lf 1040507) (lf 126451891093532) (lf 103366441812024))) (node (node (lf 79791760605869320014184452) (lf 1035945575462789254) (lf 3457383) (lf 9371909855430677545006)) (node (lf 1677910037) (lf 69825364418591) (lf 1135001673023848492) (lf 1135024762164019286)) (node (lf 15637815465) (lf 17181573296) (lf 86866653331484) (lf 140748227002390)) (node (lf 1515577) (lf 17181958390) (lf 837756397210255390) (lf 140750643232836))) (node (node (lf 1155085) (lf 44535388872717) (lf 3473785) (lf 1135006070466347060)) (node (lf 51129237020685) (lf 134155989721284) (lf 1026919680013271092) (lf 87970326216716)) (node (lf 61026184060967) (lf 8121131109) (lf 95662612267036) (lf 855785095008075832)) (node (lf 1414197357163462698) (lf 3260687) (lf 8412679154799943008286) (lf 140750776664134))) (node (node (lf 5435957261) (lf 1712273) (lf 86870478536732) (lf 963872582892437562)) (node (lf 11208532131) (lf 66527500755045) (lf 9060335692) (lf 6789077437138304417806)) (node (lf 11879702697) (lf 8523800679) (lf 963872580610506780) (lf 7231952430489609371686)) (node (lf 516143) (lf 3424567) (lf 837764093791649836) (lf 516143)))) (node (node (node (lf 1220741) (lf 175926021652528) (lf 3244369) (lf 95662746730542)) (node (lf 10182836929063844724740) (lf 1777753) (lf 1134993975837704199) (lf 126451891093580)) (node (lf 1035923583015338118) (lf 7449927759) (lf 1135033558995271782) (lf 103364831641620)) (node (lf 6936804533563976614036) (lf 1711436586065756252) (lf 1144052852273938460) (lf 1153025970560024632))) (node (node (lf 1646727) (lf 5973286981) (lf 3441003) (lf 1135002771931463726)) (node (lf 10805780631) (lf 17248755873) (lf 837765197128482862) (lf 1144052852273938552)) (node (lf 3959808043) (lf 974947) (lf 86869471903772) (lf 7305739397988488773654)) (node (lf 991289) (lf 17249067261) (lf 9297996769550045495326) (lf 140751448539216))) (node (node (lf 9664831620) (lf 12249124504285802504260) (lf 3391869) (lf 1026922976333365306)) (node (lf 52231030431767) (lf 134155788124324) (lf 1135006071070359604) (lf 738667310877016076)) (node (lf 105015240155303) (lf 7852564533) (lf 1135002771930857500) (lf 114361827065936)) (node (lf 103916399665325) (lf 3162391) (lf 1026907584512950302) (lf 17180639324))) (node (node (lf 11879456911) (lf 14497120404) (lf 125353251864604) (lf 1026922977675739194)) (node (lf 55528894341157) (lf 15638241449) (lf 138547525812300) (lf 87970460434446)) (node (lf 797232803100295312) (lf 974951) (lf 1135009369000722460) (lf 140750106181670)) (node (lf 8523341871) (lf 3391803) (lf 9297996777246626889772) (lf 8523341871)))) (node (node (node (lf 188423) (lf 11953832472922519257092) (lf 3277145) (lf 963865983540903982)) (node (lf 1237015) (lf 1777879) (lf 783720902088310828) (lf 117655797940302)) (node (lf 11342766245) (lf 7449731119) (lf 139647037456504) (lf 103364025876500)) (node (lf 9002857884217955877012) (lf 140754468896956) (lf 774706005379743774) (lf 1153030368606601272))) (node (node (lf 1646725) (lf 13490512069) (lf 3482023) (lf 7896044232040197341236)) (node (lf 14563877013) (lf 17181638816) (lf 95666438078510) (lf 140748629434406)) (node (lf 103365905588388) (lf 679987) (lf 837764092583575580) (lf 140750106050582)) (node (lf 12416614552) (lf 3514795) (lf 1026907583170576414) (lf 17181409372))) (node (node (lf 81605370723245044590043142) (lf 44535523106831) (lf 3539325) (lf 1144016568389828666)) (node (lf 10805829775) (lf 108203214782563297027211302) (lf 1035930177802911802) (lf 103363489005580)) (node (lf 104465417232526) (lf 2007269) (lf 98961281417244) (lf 104464342810686)) (node (lf 138551150198964) (lf 3162407) (lf 9371981904228622581790) (lf 138551150198964))) (node (node (lf 14026940557) (lf 1761367) (lf 139646903238684) (lf 9371981919621785370682)) (node (lf 125906229436579) (lf 1007725) (lf 8926462030) (lf 1153018271159943182)) (node (lf 483379) (lf 16577781975) (lf 117653516173340) (lf 140750106263600)) (node (lf 69823216705583) (lf 3375425) (lf 1144008871808434220) (lf 69823216705583))))) (node (node (node (node (lf 1335429) (lf 140200551866527) (lf 3260741) (lf 837765193303277614)) (node (lf 10134659219) (lf 52232641372183) (lf 86870478929950) (lf 8053702732)) (node (lf 88859811084653856798556166) (lf 8389501029) (lf 1135024762902249558) (lf 1153025967741452302)) (node (lf 12550824099) (lf 13872496543863466033208) (lf 1135024762163740700) (lf 140749300269104))) (node (node (lf 1368199) (lf 98530627489893313900199942) (lf 3359079) (lf 8486466139891008454702)) (node (lf 963853893275631750) (lf 68725718491165) (lf 1026915281966759980) (lf 139646433427534)) (node (lf 12416524453) (lf 17181769936) (lf 810734797835190300) (lf 855771900197453846)) (node (lf 11437512784544570687526) (lf 14093884496544365527102) (lf 810734799445983262) (lf 1153049060304551992))) (node (node (lf 1646745) (lf 14564335817) (lf 3408249) (lf 98964100202548)) (node (lf 1532063) (lf 57731139018789) (lf 98964972601396) (lf 846759202713157644)) (node (lf 26941189349415) (lf 16510779570) (lf 1144008871808172060) (lf 96767761416240)) (node (lf 11585104751532957909034) (lf 3293449) (lf 86869472296990) (lf 1153035867104346182))) (node (node (lf 3288473615) (lf 1712209) (lf 3473791) (lf 1135009369000886330)) (node (lf 10805829785) (lf 127558852591782) (lf 1144016568389681159) (lf 720657313769357326)) (node (lf 3288702993) (lf 8121147495) (lf 1144013269854748700) (lf 6789149506826970382372)) (node (lf 4228341807) (lf 3309873) (lf 783720901215895596) (lf 4228341807)))) (node (node (node (lf 172037) (lf 139650796044446) (lf 3457359) (lf 837765196256067630)) (node (lf 1466515) (lf 118761685827734) (lf 86870479274014) (lf 117655797940300)) (node (lf 8486285992611741450374) (lf 8389500973) (lf 1144039658738401380) (lf 140747018584078)) (node (lf 11363716797751741415444) (lf 1007675) (lf 1135033558256893980) (lf 140750106329144))) (node (node (lf 1187975) (lf 126458200121478) (lf 3539303) (lf 9298185929530488422446)) (node (lf 5972893719) (lf 69825364353055) (lf 1135001673158066220) (lf 1144031961552978006)) (node (lf 15637881001) (lf 974965) (lf 963857187447488540) (lf 1153012774138593302)) (node (lf 466997) (lf 17181958334) (lf 7896044219945569435678) (lf 108864268369990))) (node (node (lf 42334217805837) (lf 51132727140365) (lf 3187075) (lf 1144013269855305780)) (node (lf 1302559) (lf 134155989721252) (lf 1035926879268028468) (lf 87970326233100)) (node (lf 34637904994319) (lf 8121131061) (lf 95662746484764) (lf 101165807943736)) (node (lf 11585104751532957909034) (lf 3178773) (lf 963857189729648670) (lf 140750776680518))) (node (node (lf 5436219409) (lf 14564237461) (lf 95666437472284) (lf 9298122885732774887482)) (node (lf 12013854883) (lf 15638257893) (lf 117656670355532) (lf 828750301896310798)) (node (lf 11879702673) (lf 8523800663) (lf 1026922976333217820) (lf 8560118003799113007142)) (node (lf 516127) (lf 3473719) (lf 837764093925867564) (lf 516127)))) (node (node (node (lf 1351813) (lf 21475344440) (lf 3424599) (lf 963865983540887598)) (node (lf 12147925139) (lf 66526426882121) (lf 1134993976576671774) (lf 1135033558256894028)) (node (lf 1384489) (lf 7449927727) (lf 138547391594616) (lf 855771900063236116)) (node (lf 9002857885867424759972) (lf 1711436586065690716) (lf 774706002426953758) (lf 1153029269094957112))) (node (node (lf 1187973) (lf 5973352521) (lf 3457387) (lf 1144009971320422446)) (node (lf 12416393367) (lf 17248690337) (lf 95666437718062) (lf 140747018625038)) (node (lf 1417261) (lf 974899) (lf 1134993975837704220) (lf 7969822184643240591382)) (node (lf 8120639541) (lf 2105599) (lf 9371783745845017919518) (lf 118759873019992))) (node (node (lf 11543879812) (lf 12249124504285802504204) (lf 3416479) (lf 1035930175722324026)) (node (lf 52231030431759) (lf 1892455) (lf 1144013270325116980) (lf 1153018271025725452)) (node (lf 105015240155279) (lf 16980549861) (lf 1144009971319816220) (lf 12617777244)) (node (lf 139100906021045) (lf 3277079) (lf 9298185920734395400222) (lf 139100906021045))) (node (node (lf 14026940559) (lf 16376332436) (lf 9060679708) (lf 9298185936127558189114)) (node (lf 95119098552483) (lf 1049465172316979368) (lf 139646903238732) (lf 87970460450830)) (node (lf 1466419) (lf 974935) (lf 1144016568389681180) (lf 891803991993270310)) (node (lf 8523341855) (lf 3440955) (lf 9371783753541599313964) (lf 8523341855)))) (node (node (node (lf 319495) (lf 125357748953220) (lf 3318163) (lf 1035923578652573742)) (node (lf 5838725143) (lf 14564384969) (lf 810742499852582956) (lf 1135024762163740750)) (node (lf 11879653543) (lf 17248886993) (lf 1144052852743716988) (lf 103364025892884)) (node (lf 9002857885867424645268) (lf 16980541628) (lf 9297933719155262193694) (lf 972878680890736696))) (node (node (lf 1253521) (lf 14027399367) (lf 3359091) (lf 837768494790950964)) (node (lf 12416458905) (lf 17181573280) (lf 95666572296238) (lf 104460249186366)) (node (lf 96768634421388) (lf 111830139851395718072385586) (lf 94563100622876) (lf 891795195766030358)) (node (lf 101716906541208) (lf 3547567) (lf 86869472280606) (lf 17181409374))) (node (node (lf 783713206245908614) (lf 52232238784527) (lf 3359103) (lf 963872580610670650)) (node (lf 12819112095) (lf 135805324288167) (lf 1035930177937129530) (lf 103363489021964)) (node (lf 104465350049934) (lf 16443547829) (lf 963869282075574300) (lf 104464342827070)) (node (lf 138551150198956) (lf 3391789) (lf 1134993975838441502) (lf 138551150198956))) (node (node (lf 11879587985) (lf 48934106587159) (lf 139647037456412) (lf 1135009369001230394)) (node (lf 125906229502117) (lf 892971) (lf 9060679758) (lf 7010591488410552565774)) (node (lf 417827) (lf 139654554501334) (lf 8053702684) (lf 1153029268558086192)) (node (lf 8523341871) (lf 3408193) (lf 963864884029276204) (lf 8523341871))))))
set_option maxRecDepth 524288 in
private def p12668 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf261e4809290eb08a4115887386fa0a42438c07100c10cde3ed87f7066d21be1ff83fd0fd61f6c19b486d901e21ae3f681c6831705e40d7818a90d30be44074867863604d41a148638082218a432c36706960e14226844707e60eec02882f90725218e01f81c090c302d4054485983de216242fc81f0fe521761a5839487930f241e94859813e0ddc42c485b861a0e5a42cc1af10af05e40d4485586c20d1a429c205076121460da8386909f0e641f283a4909b027c054874090970df41a3484986a60e62052c0b30149211e07f82ce82a704140a9484586fa0b921f7c3ef034d07260be81c882430484089483184ee09d41ae821e904f058c10a4825817e070240bc1810331115e15784568fcf02d405247df81fe0b52383c1d7073d083e0e8820e88c30c1c1a8839888af07dc1d3444f86f20eb2225c30f0725112602c870688870f941c9443d872610ee41581c886af0d5c1cd40a1869a028221cc40b088910de1dd8446884f0c341cc4423871604d440b43c18116029217ec38b07810bee17e82fa85b30e2c3f342c9871a1f7a113c3731049073e0fd81ce843b007441841cb871e072a050c2c10591014616182d88023004410e400d801a014204ac01d0141016e00780948037006c02d405d80360172083c01f020d024e00780928043008411343a5871a0e9216dc2c305b50f7e22b83de8843115c211440b88c2109a203c43b080d0f2621d83c8879b10ec1e644058876102a201c44308090fc620183f087b7100c1ed43d988420f6221ac43d086d107e225844887d3112c1f443e7883e0f9a1eec44f07b90c1621c8304878f10d4182402d878e00b21e1c3c300590e9e1c683a6838f0e3c0e341c9871e07220e6c38f03990e661c58398872f0e2c1cb47e387161f8a1d4c38d07510b2e16082ca9033008c4134813804a2062403c3191025040608e8100900b005440247ef802a201a086c0270219043e013810e8223009c0884115804e0452115c029045508a60148228845b00a4116422f805208ba089c0270225015e009805680ab004c02a409b802a026a031c02300c5029e01280a68157009405540a9804a02a202fc02300bd01860118060814b0094052421f8032087a208c38b0fdd01de0118076877b0e3418c826507520ef4208407780ee0182421c023004e056a420c84105520abc2e848418b920ab434f471780520a3a365c6cb0e2e03343ae483f85860c5c1ba810505b50d0e1c58342907b0d44183839387160e4a1f0c43d07c120ee1f684588fbb1f7410b42c783da05e40d782c1062e0dd408282c7034e0bac1f882db080610ba3cec2250f390e8e09a87d6872b0e2c1ca434387260d0c1d1440f887a103a41cc1f503d612d241bc45d08020852189c38b06260e4a41ac3ef0ecd1dbe09987d68edb004c00b816b027d1d9e0bc81af034d0b1e00b80190ece1dbc163876c8f4f1e9c3b582c70f2d109621e8424906710641eac44f07a9114620d83d188a20f42418c08501411106136804887db112c1f6433f8896110419f43cb889e0f2a417c0c100fe01220cfc02d033e1072287c50d0a1e0122416c7dd0429117e0618048885b05ac0ae44178896105a1fdc40307f50fbe1f783f3887a10b20fcc38f02fa07e40e343a388be0fcc19bc38d07460cdc0e3482b8fee114a3ebc38f03ca1f5a406c2c3101920a610087e9871a1fa2413c07500c108660b08218904b089416c4823833e00b23e2c29d0521134e10283ae886f10dc182436d818e16a4269836d104607bc3e2482389a60db40e887be8bd70dec1d644d390461344269882503a6031c2d4856306da19142f581d90c9a0a9c0f787c28bd719142b184d10bd6078402b804f076a1b8c0fb864e904b061c06448239042158c0e8836d0f761156153864487770eec22a4821877219321d3c319074d207e22a845707fd206604580aa86db2064324864705560db240cc8190c9e20761bd881b876e0eb2084c10902bd07fe18d838d06e207fc1d148198c8e0abc1b6c0c70b510c4e1f2838d06da0c4c1d142dd85860b7240bc39908630c14229846108610326064800a902b10ac232481386de0aa41d0440d887a1032408c3710741203e1c683a287cb0d0c22f43bf877e0f92215c44b085506f60de8304901b089416e43a1871a0e821e2c35907350d0e2308452833f10ec1e24195832a0d0c0cf480b8302074a404c01501760122080c0ed0201201e044809a900b022405d809a900702fc075480186f20d1a3ffc07901d5014e009805288670c1416d843308ae10a23fec11d004e03b408847fb804e047c0894409889e10223fcc38d06e208041d4443f849201221e0c2fb07320c0e22983c107e610fc0e38303067d0bee17d82ff067e071c220844b07ed0316062800a8fef11841f941cf871a05f41b881cf0fda0e8a3fac16304311fce0d782168fe306040ce4401877e100206cc09f01b11fbe1a9830f07251fa61b883a487eb0e343f483c108a61f9c1fa83bb08c60e941d3832f05f20e4a3f3c1c906661f9a3f6c4630fd7115c1fa47e9871a0fcc22f81c9066e0e923f3c1cb05fe0e4a3f2c3cb089e104a0dec457086506ee0de804503751f8e1a5830d07251f861a781b7070d1f7e0b1831b03ea08541d187dd87fa1f6e230845e8fb30d641cf43bd877a11a23ebc17d038d179e09a81330bcd) (ReplayFast.packedGroup 6 0x198c15585eb0cd519ce33183a10b620abc32b83c50cf61e7c3ea43a1910a0e821edc1b7069e0e121d0c67b074219f41db83a10cfa19e41a583af03c6195c2b882a7084e0eec46e43a18cc60f6c335836f05520c6432b830d0742118c1dd857109bf0a9c1cb44dd86ca0e821edc3db0ce6137426f80c511d20a7413b8273113a0a3c06d841d057a0aec07e831f059d23a61ed835d0ce50f6e14e88e906820a34148889d01460f6a474c29d058a09cc44e828f043e036c12182ba831f02440c748e786e210e23cfc2a70ae1062e1a783e9083e062c3cf830a91cb02e43f748a5914a20f221dc34b036a0794470843a91c70d2c413844711c31fac1dd87d705fe0e4a02ec06900b90ea61b783a887370ed41cd48bf82fa22fc1d1439b87360eb61a083ac8da70bbc168440b88c2102c36948df83ca23743f581c8838f04d40e348dd836a10ee1ff8216872b10ec1ca48db815e20ca46cc27704f60a8c10f48d7861a10d246ac21f04f50c2e1a7830a91a7086c14a827291a3107c4414245848a09ea467c02501460d52165c34d06120b2a466c1b50f29232e0da81a8919305ac0ac4257809e0c4412b48c785220df444e48c5853a21de147829106820df444e827883f707ec0da830110ed230e0da82169183099c12a43a986320aa41d4485782fa117e0fd845e9097230442540ab8366215a046c08d015523060c180c4917f04141fb83ed034d22861f28806871f0e3c09988a0917b048c089486d83fa0c6c09a886c91770bbc194489983d60fd203dc89900f60cb20a9c13102c6054a45cc017002a067245bc30f0a9522d640f863a8edf112c22987f70edd22ce0fa88b088bf117c2a548b18636203a441c3f708ca220a452c81f042d21463df870501a61cf221bc437104d074e10281d2904f0dac428413b861e112c0b181310276116a31dc1ed104d03ee07d813e860704c40b188a485f70e2c0f2817d06ee0bec1818392884706141a343c3861a0c7421142e9804e00a4174417f83de085a083c63b0e56198200fc1a9035605fc00f83c3020d15be395856e8763078c1d8433f85860cfa457c1e5039122b602786dc82770f8409d433f86e60cfa455c2eb0e551f7e0c187de91530de417248a7821603c2452c04f062204ea451c14301f60322450c31108691bc6378872501a61d62434c0cd0ead1d8e37a872901a61d8a405c1d5101501ee03d80528407080c40540438086011c075479f85d603cc167405180a20e123ccc07f01d51cde3cf8737050e1e62059c1ed0b4902a644380a901660662180c3710fb61fdc40783010fad14ee1b2834b07fe0ff41dd87db10d20e4a0e0c36b0a75065600b803b002a00e40e081948fbf03ec07841f9872620ac0fc41cd871e0732369c2ed107d152e1c984530fee07ac1b887d706021102221c04f0da51106221880e86ab09ac220430b83660dac1c24011846a004206cc3550615012e1b2804a814b0ab406c4087810e02920edc31903b5101e0be840687cf02bc1f34227862a089a10ec0ad04391496292854a87630de41d8435f86be1f7a44fc23d0451227611e822a8203005c0804407826607ec0e34185830a101a43fc44310fd226e0b5814088bf0be417f886c825704ac22f489980fa014a169c35d05a5017612f80d300b910fe096843e912f0d7416747f980fa0152203c18300150476076811c8023101c008423f847e08aa234c0b901d50f6e13a827306c21fba06cc0d907b611ac3fc43d9855a0f62039c07300c10f6641480d907b211a2025c34b1119003612780cd009601940064045808a0104075449b847e08a220ac0cf01d5101e203829a80f301e402a412f825e0122209c04b00ca006a201c269082a104c20183cb0022000400d44998936126402448058322201244ac0e500bd0e761ac839c91270d2c1c9445186e207c40d7882d101d02c6058809308a20a6a21fc083087d050e09e814300f60152445c0170026050a440c20907610f5e0178054812b0f5c04a41cd886a0fe40e64833812a20cc14d441d81661072423c173065920d61ba81ed107e041441a43dd82e204bc19443c387ba0f0a408c16b06511cae1af8846833f067c14d441d810e026a203c4070839029e04380b3014d02f605e87ee8a9f1bdc39580d10ebd1536039805e8a4b14942ab88850aaa20442a881d70a9a0c341c984530fb6201c2a74525902215441db83af040e154c0da8525013e2224155854e9023153c40e8557110a155444088110a9a0c344454891817e070a43fc371101d111643f844490230c64408485583022152383c3b30bd50d6e1ad8706911f0df442a488d88860e82445c4630776075c1c942278586089a444c7410f4a221e05b80a88817102c2294881855e031c292430b861606dc07a8880887307c4407405188720142442c3590a91220e4078301038d15261dc839a8a7706d41c2439f85de0c9a0edc225100e0aa4233840f04c5075e44381d70aae0d241d9839a83af0d244428555073e154c1a78549110a15540eb81db0a96220c29d48878aaa22161a58552910704cc0f58333065e071c1fd846b101e0c642a740d984020362440c2cb070a1084223487f8fb60e82038c07100a921f6085815887cf021402d416986be0b52016c02d07ce05a243dc34104ed21e610483ae90ef0ff410b40c38186070208ec11d0219)) (q (ReplayFast.packedGroup 6 0x2b404282870002025201dc36f08bd00e61538426806f0d840cd402185e60ca200dc005025d00061e684050036000401040198572005e0408468802b1d84109875080270bc41934007874620ac3f1400591ba004c26888eb002613541a58005091a004c47584d5107a09ea002c01309a2004c1758019099a005426b8005000e00ec1768131099d004e4758015000a00e401b803b007a070c08684c50a3e146c0db801705d6006428781750962004c0b081ed07c5005e00a851b002e0b54286401791d6005428f8353091a20f2009c013002e04fa00cc01700320b4a086c01700320664169803b0072070c0bb8195033204342888007000a043c25e82c70a11066601d8039038605dc0ca82eb037e14244748198837f001425e81bf106a14420ccc005032a12f40098017007600f4162817505ee12ac09f8321089d065601d803d036e0654162883d08ba10040cc82f70762085a0ccc195036e005c00c83b70f4d065600b8019032a0b4c0db801300320edc3cb86db09e209443d14195807600f416a87d505ed05de4758005002e006426081770a1606fc168851305d620d20bbc03b0072070c0bb410d86f20014003803b021a0b920bbc3b711d60014260800700760434163844f0a2505d60028017026e058c07a81750ed105a60f2833882630434454401582d200540fa8371116611ac20087f4802b05dc4458177026205a40cc8195002a006424f84ab06ca22cc232841f0fc20a5413c4199911612b20bbc13111d612b428b81690262004c00b836502ee13840ea813f09aa07d44598161036e20b20bbc36502d20c6c09881fd026a21b4437817702f6135445181ad042d05a6002813111d6130209dc1fd069104c616a8131062205a4002813b0966127425d80f5000a12741c88013002e11bc0f0844282770c4409d82c9094d04ee09882c904f607fc20841318622001416a813b02620cd424e4131862205a416a813b061a0c6c16484a709b604c40cc42c983fe20f209dc181114606b4002813b097607c4452413b8302228c0d681690626129c23a82c9009e0cbc09d431383ea0c6c0c088a3035a05a4186835106260f8c220816306de12a444784a48623005400b831106c20d0c0ea87f086870c4400c835f02d20c340028343096a136c18d81f506a221fa1a1c01906be05a4186800510720d241a184ba862310c4188831b03e205a4186887e88630d441a9827a862307c400282d5097620f422987db0622203c18c84b8862300141b284bc82d30c440b484c70942001425b831b0026005c09f816108a105a61888005002e00640b484b709e212840fa8351060e06540ea886709b10d2609a8430833307f40cc4335897612d41a888b686230e3400282d5096e13c418d8131066909ee16a84cc837f005c00c86d2800b128c23e800509260d74475850b01ea0d842758479009e00e40098017007606fc45a86d0800b001413d847d06c20d2427584a306220d9400a801907261164229841f0fb609d427d82950fc2132c40384c889470b54475827b000a1db41b284ad11720d2c25184fb063213bc252427b802a0064279850906ba09ea279c4f311d6145a279c4eb061200141a884fb0a0a0dbc27e831909df0aa444644eb89ee0a7427584530eda221425084f30822237426344eb89de00143ed880709d513de00a801904e910e61b2843884f30d6413c449386c20d6426a448d88b2107c0e0448383e206d410a447d802a006413d4005800a13dc00282d508fa143216ac01700320d7416a447d800a23ac28f870b002a006413d836109ae03d423e8013002e0a9c02786d4800b001400a8019119a1234429848304ea0a541cd88e309252336466888091d7005400c835904f523a60da81af09a100160678853000a032a46ec01500320d8413d485390a6233600a8019068209ea45fc37b052122e6183830f094d22d626a81b30a2d2256115829289f7005400c829d04e9057e013802302bd10de21b84890552121a21bc2ad055e13ea11ec23d043d09c6138834682af10dc1c9407580ea055a435c1fb0ad920de23881fb08ed0c4e18383510625055e0ab88948fa3237c31b47c783a20772387c8df0aed1c2e3b684b082eb00ec01b81748813102401043e3906e20f21efc3df07c5137638582610f8d09763e887cf04ba1c3a21ac31909b90ba61bc82e884a7094c21a474185020a143a0480d820a0dd4214854b8fd60e8a218c31b0331108e02786de86eb0dcc406433b86c2108a19cc375117d0cd61608307086220f217ec33906620cd419d82fc83ff07fc229434386a2152a0ccc34303320ccc4354199901e0cbc1a1412786c206740cc81271049203618a880c90930a9c18688488fe710043f9485783aa215a451c361002e00540cd485786c2060445c88a2909b0bb411347e983d2230a3eac3b7089d01ce06e80728cc7198c22e41ff8fb607fa372c04f0dc91e7e0fd86668cfb0c6418d86088cf70224065467983e21fa20fcc13303f10f0e15383c28ce70dc442b466b916a112a331c4010caf06d40bf45b1836a15c629d8216874f07c446643a18cd60edc33e83a10b6207dc442867b0cc60abc1d38463077615c432b84df861a137a335c6730cfa17ac339867d0cf20e842d8866b0f3e027c152874110c20af23cfc66b074221342d8412f849204ba33cc3a10b62) (q (ReplayFast.packedGroup 6 0x180408182a5082603dc0cc4007876e0ebc0f1881b089e21e400380370c160e8432f866d063a194c1a581b50cd617c4082836306820a9c3f1840b08b6116433483f303160b6c455863c806f00dc04a834b014e110c30b817d054e0e52053c68d072e189a04ac6290d521a3c18e82c3021900de30e869d08861a6a003c3b7075e078c40d83450682113c43c80070742025401b80a7061a0a9c3f1845b081a0fcc426822706ea0bac13d82cd064e086c46040a78696089430381b50cd6063443285ed04f20bac176872b0ca900de1d08225062a183c32c810507be0c3415383750be610a41dd88490732118431f83330cea0634053835f01fe06b41378036812b18243328651062e0f7c15387e30bde102c22d84590cc20fcc0c58107107d001e1db83af03c6001c1a5827e800f0edc43c844f075e078c003809505860c5411280e5061a0a9c08684bf02fa037c06282bd045e073415f82a3054a1ebc2f387f902e203ec0ee410d826a0e5c0868333038d03964068618812b0e2c3188695026a0c741d1830d054e0fec17e8304800f001c31086a30d0e0c5c1868330800f0e2c1a58007012a00e422c817d036a0cfa04ac4430c29001e30f80070d0901ae035809502361a0c33786670552196c07280570bea077c211411b80d605bc035847900d6025423781f10752118c3f580e503f605b2072c16b108603141e180e502b6042c076837f066a050a04ac06b041a0254341866f0cce184433e838d03e20dbc1d482a908ce11ac35f84010cfe06d43c988630cb6015437187c3049e094c1de814909050256035816f08f2025419b86a50d3e188c1b488b30a96118a04ac1fb0c6901ae0908145012a04ec33884e509ce13a432e868106ee031418682a7069606d4449845908ba107c20081c1070e0bac14c829703fa04dc0b583c30656078c06f87f9042a01ac08d802c83fb19742fb81df00ae22b209dc13b0cbe194c336837103e20c640fe413b82760a9c22f8665032306d40f885708277196432881b5055209a2090c095041a04ec30984e90cba1a040f680c5054e06d43d4879103be07740c883610fbe001412282df024104ee33e813b0c16194c336837103ea07f6186831282770dbc09d836f0cb2181c0da833882770a9c42d84530fb6201c4598608812b04ec23e809508e904ee0fe813b11be0b621e1c8c902160dca16cc51d0d32031415388af07f6117442484610c9e1ac4002818501fa11020fec3cd03fa0256153885b012a114a0fec1fb0d0d072e21a83e510b904ee16c813b0c5a07ec314413b82761a8435781e706960e5c349413b83fa072c1fd846b078604ec34743c386ca22c216cc2d90fa20f341f742d985b20cdc0f383c2866f07f421341c787f2071a16cc2d90d4e001c34442d9826a0dbc18d81fd11620cdc23184530fd60b621f7c62503f618821e1c3a307f2237c2184397854e0f0a053c65904ee0a9c11780a70f920fbc3e542fb869605f417d88e284ff05f413f433183ca05f4457843d07f60cc422e81cd072e04d4153861884ff09fc471410785d6041a23ec8df0d5d11e60fd86ac88eb07ec347446f8f3e1a92218c6370d3204d418e82a708610bee0f2827f85f6238413f83eb02e910b60f6831707bd0dce0b5842d119201c43fe813e867f0dcc1f6841f067e06a413f838687df0a0c140873e831b0ddc08281ed07de0dd2048c0910319117e450885a88a31ee439e82830f7d0f7e18183df02a5111617581fe888706d40b443c385fa0f0a220c8a706fd091612280c511aa03f4167443f82d60cb2218c2fd0219109e1d487ed0395104e07880c4882309d41218830880f021446d42d385a61d72202c86b0b090f8e33d82c8867715d419d8590870b0d94222838486930d242ef43cd855222621d8c2250f610d56298853505da14ca1a4c1fb0b690d0e0da8268867707ec2ca433983ea1f74459417386ca07ac0bd88d10fc101ae3a3806b0d9905be35a88df0d0505b630184070cfd01260b6816f009105c60b8817300910cd600281dc82770c3409d41c783ce071a197c2e511290c862c1857f03f615aa189c34b08810c4629a853903f614a208ac1210229066e1b0819a860315140fd853c85ef04a407842f38d8a0334388425d8d8203343734015802a1d220c1c83708fd045608e8115030604ba12dc25b09ba0972037c06900de1bf2178c72d0eca034c37c42d5818e07720c3c18700150b4e39480d10de903be3fe80ef006d0b460e881de8327064c09f42c98d9221a438a41a1834206943a142c7804e047c02442c586fa1ff2000c23104c2000212dc25d04be096c384413391be164a088c34b0381006e05f80810035019609981ce80030194000403b82f60d4c01d40ef81de0442091c0270246012213dc1050c1909e60bc8638839704d40fe81ca848b091413b426983e21f7433c4091812209da04bc0970015084e10383ae81d3039c074804883ff089c40a8806837f075407f8142800b001419d40c5800a03120cec005119d066e002884a833300141aa4185800a0612095c0050255065e002843e832b001441740c9800a0322005c00500150126002804882ef097c06982690fca104a0bac36b119504c61b08816825f0d840cb412d86c20672087c0dd0a9902a61b080a8821b0e2c46b409583e20c0201ec005049604b4417400181a6) (ReplayFast.packedGroup 6 0x20741db83af00aa01f404d815f03a20bc40148027091612242438481044a04143b9409b830620741db83af00aa0024065407d830620741db83af03ae01561038006809f013c00480cb009e01f40c18007103a079a027c07d009e14040178183006203ac0148023004a00dc14782b3056a096a027c07d018e125c280804f00fa0abc1558521103a141a027c07d030600bc01186f700b2015427a84c30d9e05ac02784ae80fb002403e80cb030600541b0854880fb060c03e835b002901f61ad83d703d200c4004809b005e03ac01380250066070c03e80f701cd01f60c18023004a01f20f4c1d10fb1079e29084e303f614620e6c029004a1f4c3a087ce81230d64048416b82d6210a0afc20502bd060e0e68183018e079a0b9c29d02e5079e0118473039a11fc012846d055e075c100875f041e1bc20ebc031005e03aa0e6c02f00620734075846d076e008c01282f0839b0edc43c8477075e05d410381a108e1019618c8064830f21ec13b8275051a0d7411e408f811e061c06541c9837607743c781af836a06bc0e3413d842a207c3f140ed82d6056c076813c838f072432681c7078907260e681d706da18fc2d481e90c9e07241fa41d786da16a41c881dd038e113c325881d0c9208bc32382ab0761073600a8562838f073432781c708a6075c41041cd839a114c0eb83b50c9907363ed81e6838f158c0e681c683cf191c2b180150b52115c1db864e83af158c22a885b0c89071e00a87db038d07362b180150b5207261578646838f20a42d440fb851e03ec4638272815f14d40db852681270d04139406f8126016c0c480148007000c3a440118492048a001c0030e62003604580db0fcd000e3a480030f0601cc37e878700221c640568085001a075a008c0110efe000c13782b8801b03341e4800c80231e240018783002208cc03986fd00de034c12f8402802309340eb400381020acc3c487850f0e02bc14181cd0efe08d40e387190392236c001801104a2075e03c86d6839b073404e889d09360df43e241cd8f120acc3c28283015e1e1c04087810462071c38c81c900e61bf446d829b04c2000c20484188393033c23441c78506021420380b101a6033437e80710dad06e6180854682f305e439b41b38332012419641ab851e00da0d3c09f00f505ee0dc821682e7009438b409182e60a540bd888307d20d3c0db809082d304bc4428690825f1a3c097805f0ca606ac2dd889308ba10043f4412f825e017c0e38693060e0c3c34585f901fe0edc0d3805382d6014c09f412f80be194c3218353035616ec09785f9061e07e2097c6430d1e04bc0e38693076e017c329835306f21a340d981690c2e204417588e1088e0c2a097c1c710361a4a02fc68f038e1a4c1db81c9035616ec0da81cd040a185c33585f903ae079c0c0808d025e218c1ee882500bd04be1b08617025e04743b8810510021a320f3c1d7038e1a4c1db81b503761e3a0ebc1d1039b071c34983b7036a06ac2dd81ef0f2a218c401876083930d2c34741c7835616ec10081c70a761a3a0e3c1ab0b76195c34741ad84020dc41a981ad07260be440787f308d506b6100885e835700dc2bc41a78ca6185c34781a1826a1f5c3fb83fd03ce230a0bac52502e2155c0fd855282e306840ba83c502e106860d081758a4a07940be81d70e0e154c2aa88e111c60fac14a8175013a22fa0d0c3b302e1064e1d6867b04ed02ae0f680aa8227044c15682af0bfd06361b8858906d2164a055c1f1015505e614282830f3502ae0f2861280f70dac055405380a601ea0bbc58d0ae615fc406858482e315542a9855105f61492095c1dd0256077a02fc05f05e105be06a872282db237c2db4153861e0c3429f41438b8e04ee18c88e6825705ac0c9889a8243173c40385c6823716ac0d985e08227166c1548598821b07ac29440e5855e0ab42be40a9835e0392036c24f00d9023604680a880db01b40bb40838106091c09540e781ce1d3207bc1af036a16a2073c1a10e4501f603e86cb01a20bcc169407d84ba1bd2029c05500fa211a023c1fb0b5900560dd8047078a031c00a80db008e03da00ac2d5008e1e3c08680e7002a01fc01b811b053e03741598113008e029c12d802902e2014c083411b822621dc01b411391ca043601b8047017b0a7415e4015802a036c05e41078f7a1b840668720817b005401b804711ca0cb41598876802b02f43e38047002902f63ad8047877200dc06381dd017a011c47280db1189011e02382c8817b01e40834047883a02f4023828e820f0a743fc82ba81f70d0414840a7835e029a023c7c506fa231411580470fdd03de0ee875a81cb06d432440a7836a191a050c1bb0ed5025638d86d9019a1e82035c34b0cd500de0638007910a01ac1db881b10f20ebc2278341068a0d8c0f18007006e19bc33386110cfe0e8418a8225020a06d416e818d085210bc1f9833302f210841df83f1089a19040a981ab0bea028433b80950cb502861af872b113e0bac17a838902260a0c3bb409585da0c241c488d3014100de01b862b0d5a110c355403783c600dc16180950c46130c31a861b062a037c06281c9057e0af41fc82a507e60e3c0cc8227109a17a407b82eb112e18ba04ac443101a1a9201bc1e30d6618cc28a869702fa06d41d183f907ee0f841f680df018a0c0c0d382bf057a)))) (q (q (ReplayFast.packedGroup 6 0x4aa075c885069103a644282d081cf22143e340e5910a1252071c8850921038644281de81bb22142e840db910a18aa06cc8850d3d032644285c8817f22142c840bd910a1ab205dc8850bbd02de4428586816722142ba40b1910a163a056c8850b0102ae44285e2814b22142ca40a3910a176a04ec8850d55026e44285c08133221432d4097910a167a044c8850bad007644281dc8017026c072858280130024044800b003a01dc40c806305760afc43e8271076e0dfa046c88503c101560fa805481170edc024c8850091021644281c880cf237c2f0405583e602ca015c2bf05720cb419380c1005500d60088168806300440474021835e085a008c097015e0154018801101b602f2008c26b04da02341508033002200d41a28021047e0a4a008c0350652004417b403586460b1c092832f068a03c2018c09705620adc03380850132025c3fc82b1056e019c07180e1018e022c00583b9064a06740ae8031037606bc0ee878a806300c401a80f9027e03c40ef81148133025c15882b700ce038c07080a3018e022c00583b7015604240194097853a0aec006801c811b21cc147823f0571019e439828f047e0aea016c0670059021e0da85ce805f00bc39b873905021cd2042c087030e204a040c00f076e00641d782a50546074403ec01b041500fe42a803f0756003a01fc07d10aa031c0c081d3007e0de404681150e4a1d140d2875280fb031c0c08017024d00fe0638081030200fc1e0888f010900fe01f807d017e1d6a03ec03f00fa04c201fc03f010206041b08325063e025c05d80b7025a026410180610149026608e88450109025e04c8130810b08fc147408185660ac43ad407d81721d6a024c1df001d006e1db80970092010419480610036056a036c01500da2394037c2b5008620c2036c01501d602043cc832c80d31eec38f80cd0dbd01760b482ab0d11016e06c8732807b00f44428564807b00f42af829d019100f601e85670aba0c642ad830d0552012c0e3403d876e00f440e855f042621e4227855902ea1584406855c807b071c048881d0abe06d40dd855d05561e92017c09d02f100ae01e802f0571007614e80fa8037092c091400f801e006c015805d0f7203d439e806d0e420214056845110a220ca00dc071001e00ac02e87b900da03d439e8721010a1144058400f80ba03d4228805d0f7203d439e806d0e420214056801b00d2003c08b829b08360f4402d818911221d6a007c01b00ba1ee407a873d00da1c84056800f003a067a034c01b00ba1ee407a873d00da1c84056800f003a067c3c7805d0f7203d439e806d0e4202b414d841b07a206c41f3401b80ba1ee411b823b04621ed43e087b30eb6006c3c780f50e7a068c073877480bb1d6c07a80fd0f7e0acc3da80f50e7a01b4390806f079e0f5410e82870f66090407b80910f7e01f408b83cf07960f4c07a873d00da1c84056800f003a037406f87050f5601a402e8823029e03a43be40f781ea1cf4036872100de0f3c1ea821d04fa00dc07b406f81ea1cf40368721010a02b4037809101ef030403687ff020d01b6080875b00da1ed447280f701ea0acc1ce84510f7a043406f87ab006e023c109820302ea07d42c4410d81221744153812e82031d6c07a80fd80e62142036c26705721d6c03c86e10f7e1ef407a873d04de1eb4119806d00e61c1207bc75b01ee0a74472836104e503de13780fb01eb00343ad40b18e42041c05840e9847208dc3e0803d0f71039e170823e81b31e4c06986fe80bf03f402f40cb861a055a04dc2af05561622047c0cb0b0e10142c4856d0b0a0d2c0d0809b0ede05c40478543110208241bc8372819710141cd8588819303ec20e8186818b0d2c3318038815f0a7407d8087030d026e1a5809a802709ac00940a5868e0b140ad40a190b220ec3f1409b836a23841ff817e8123024429b809b08a61f6c04785390a5a0c6421c85348123024405283b90a920d5c1a085230a4e14c407a808f0a7214d41b280af01b20bac1aa82e502020282048c5350fb2023c29c8365014a149c0ec8529021a0242052c08f06b60c4204dc52b0fc614d2047c3b7011e17ac297408f873614dc29a834b04fa113c29982fb036a14a426981750cd6148c027852d045e06ec3ce4019875a0af400c8276801300240474097801206ca041c0090105006e004801a80fb002407440498012012202fc009012d00f6004803c800b0024002405580120312027c00910ad00d6004819a806700240cc403180120612017c009032d00a60048194804f0024064402580122022005c0090015008e0da858480130024018802f004a105401140258012060c018802f0052009407582b50355008e0048027030600c40178029004a00cc01a802305660a3c01b8489093210dc0e64023809e0024014802304b6037c243404f801200c401780eb0012009c0c18029004600940198037051e0acc15a80c304b6140c1d384fe8013060c0278173006e0022027c173013601f402a804f030600dc02f8486813701540c18173006e10da03ec023004a1d8a02fc1cb091d00260c1804f054e00240658055090a017c2768319014a01560c1805502e600da02ac0270046060c0188033005e00d424c804f09f20a9c01282d3006200cc0178035004e126400480cb004600940e886f0804f0ba40c18023004a) (ReplayFast.packedGroup 6 0x11622987f70fae0bfc153845d0802116c20681e504b2013410c813e807701141db803a808b237c009403b826e071402440298176000c014403986960d4c0e3403581aa03e2014c0eb0051004e00980ba805f01d40a0402d855a0172014c01b0155002e00580968027178405780910242118c1dd800f89be16fa001c003076e004c055800f061a170a009c191002203dc1a1400f86960e4c22c841f076e004c057800f06ba209c0e0818b052a0bac2d58277004b017c44b400f8052003c22c841f08b60fcc1a583b70ba60da442685dd036a209c0e0829505d6040408180250b4a042c013402588ba100422c83ed028a015431d87670076013c2d5401386960e4c22987db027600a2007c4530fb60edc09d85d8800700a40088035000600bc1a5800f01220a9c01c84530fb610d4015807704d61c3411480fa801f0c341a5800f0ba6016440d81e3004616bc0be843c801f004c01f801306d20c341a5800f0726116c22c840d083e00941338091054e095c12a80510436075408d83870f460a544028274804b004c1b4830d06960e4c22c841f001e024415382b9052a1f842d581d50b42015c3724013810205b2001c035005e004402280dd003602ac014880708ce103c07b8013004a022410f822900060cb440c825a8007006c0558319071a0b044038463061206f4232841f08ce103c21280e301ca099c136826304ca088c023834d06ca0bac191838507060b2c0018119053204e40a4802c808f0ca417182e701260a941634025803602ac18c839f11760bbc133826d04c6088417182e70682047c167811d004a05541d3404581ba006c0558029014607fc0ed82eb04ce0c9a01ac09b005e00d42e1881b004610ec03d40358052011422987db006901161a5844b0b2e20f42de802906ca02bc0b4880708ca0fa420f804706ba06fc2d381b707b61f841758295112e09dc079818e805f16fc05d80810bc2024426f84530fb6050a00cc3b7003100a601482950192171c1a580cb0b7100a606485c700520edc0c885ca805300642e585c703220322003c3b7103a084c003400b802200a4017818d001500be028802f0022011408987bb054e17ec01d805103ee16c2017c363001700ec0288011005200bc0a985450016012c18c8540805f00ec028801103ee0f64017816906960c341538113109d014601d80290bfa18143f1845d0802195c302404581c22154046403b807616840f885b10b3900ee01b8029807600a201fc023103500ee1db8099009100de00880c7000d00ce00a8030800f001c018c033076e00c405680370022023c22780b1044a00ec43c880d02e900ee0478091055608bc3e7403381ea00c601880370066007c38785eb00a1007e1db801e806700c40fd8036806300fc01b80330b2615fc01881eb00760ea401e8463077620f42c5872b05de0192019c03f008a0edc43c8053102210fc0948033054a064a028c2fb011d01160188051076e05d401b827d089e0112028c037026605d4028803680cb11142c64051826a0c6c0e7404585f605da01fc08b006e007c0dc8065064100de01b85770ad202cc2b583190ae60d94186834b002213bc0474037816615cc1a583b7089e0e8402480850ad60c541b381b50bd6023c112805105d60bb42b7402f8b0a00dc00d86af0d3a173c05e845708c60eec26f81688037006c014c0591036008c105401b876e02640c982a3054a006a012c08304ee09cc1218024804701641db802303a21d6a011c059040e08141db802306f20dec1a28861008a010c412802903a2043c01f832d00fe08b4234825b005e049c053403f80b207441bc83b7040e01140218029104a0dec4308023007e08b40d7802e80530acc014832c80b30edc1d74023876e134c1bd8023040e016406d86290b46021c0b4405986f60edc011820706f2078c031822f00d6016404e809e80b31bec3bc877b00b209842e281b501a61dc4443872e813b05840b48105013a1aa40da813c813f0edc1bc837b06c6000c194816905d6027c0a6814b028e1ae435b80a1020a0272050c30d078e10ac20f883f02221aa204fc6bd0df61de43bd86bb0292054413080d90d360c34219406b917a1fec1944023876e008c1bd809f00d6018c05085e50b3611242ff40a1876e0dec40581bb01521e5204fc3b7042501ae0f781ed0b4501662e7862900b21a72011c37906f602640b483b7042601ac04f81ef02c6028405b8023027a1612050c42d013a0314354409f81b618a4043c0c502e901ae06e85a30b9e021c0354099876e134a00fc0a50b260d2c23d857b00220dac46f81b50b1215dc063809103de028404f803d10aa013c1bf854705ae112c335845908ba04f41f6841f0802059c0b2838702f60a5c00f407b8ad203f432e8651002205a4154880708ca105c1f680fd0cba0dc4328807b074200440b48007044a07fc2d68201013e0a2c144833d03520e0432c4035900e00d203dc0fd0cba194418c8371013201ec177865506a20c1c083888c80f703f432e85690ca2026418c8659002205a400382a9100e16b402584650402027c183830f07da01ec32a85ed0e5618e2083c2a90069040642282e505ce227c04940fd876e196440e816901fa16b40da809f11120aac32840fd8022001c2b440fb84c21f3207cc0d30de503de442884081eb221419d40f1910a)) (q (ReplayFast.packedGroup 4 0x5a200cc0371025001e40d80590756008c015826b00320a94003807c80330af406f8018801f003c2a74015800a0002007c00f006a1c9a009c6c90eaa093c3ab400d818e004c02781bb035e0054001800d003a01cc00d401d8022204a006c003003a00343a680d70ddd007602d80d701aa1bb200dc16f0e99004e00980c7009e039c01f821101da009a00ac04f003a005400181af0376006c03680b9016a1ce40108701003e1e32010c0710129007e06880e70f2500760638011009e00f4001801d003e00a40f88371074a11941f681a7004100a60d680be804306b405b401d809e06ec0d787a48037013c0dd81af0e9d004e0e88071005d002e1f180308003004c039803100162394019801d008601b405a807900d2000c43a80010036034c38980cd0d8d006e37480cd0d8500063db86dd0f5e1c7438180010e75004e0dd801d035e1d2a007c03501ae1baa005c0c100d9000e00d80290016000c2d981910b6d000e01f80030025002e014800b001e079447083ff0041002e007803b001600a401c835f01fe1cac048821b05d6238422381c10b7e011426f4039801e00a433980670052206c1bd80390baa0bec2e640398052003c0be81e5060e10f2007c029007200a41a583510076002c2ea802906960244007835f043603fc014834b0b7e) (q (ReplayFast.packedGroup 2 0x9cc10f802505de0dfa001c2b3002e1042000c011000e00dc00788711032018c001800b002a000407880e10682236407f813e8007003c40c807700c20aec020887100c6000c00c8027001a030c004801300361d62004c0e9011a0564004887d01dd003e00c80370006003c00c86f1019e001c107401b805a) (ReplayFast.packedGroup 1 0x200dc001802b00de239400880050002001c01b8003005601bc0218361056a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12668 : (runProg 6 (evenMask 217) (s12668,get4 s12668 0) p12668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h78 h91 h96 h106 h109 h111 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u109 (R u106 Z2375 106) 109) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u101 := (R (R (R (R u109 (R Z2342 u105 105) 109) u110 110) u111 111) u125 125)
  have u77 := (R (R (R (R u109 (R Z2344 u105 105) 109) u110 110) u111 111) u125 125)
  have u118 := (R u117 (R u101 Z2740 101) 117)
  have u119 := (R u117 (R u101 Z2744 101) 117)
  have u113 := (R u117 (R u101 Z2747 101) 117)
  have u85 := (R u117 (R u101 Z2751 101) 117)
  have u69 := (R u101 (R u77 (R u65 Z219 65) 77) 101)
  have u13 := (R u77 Z599 77)
  have u37 := (R u101 Z1871 101)
  have u102 := (R u117 (R u109 (R u101 Z1905 101) 109) 117)
  have u103 := (R u117 (R u109 (R u101 Z1911 101) 109) 117)
  have u97 := (R u117 (R u109 (R u101 Z1914 101) 109) 117)
  have good : Claims4 f s12668 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R u27 Z1572 27),Z3619,Z5185⟩,⟨(R u68 Z378 68),Z2194,Z4056,(R Z5585 u124 124)⟩,⟨Z913,(R u53 Z2729 53),(R Z4548 u103 103),(R Z6989 u111 111)⟩,⟨(R u121 Z1268 121),Z3072,(R (R Z4857 u78 78) u103 103),(R Z7672 u64 64)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z1765,Z3763,(R (R Z5265 u103 103) u124 124)⟩,⟨Z515,(R u112 Z2275 112),(R Z4142 u102 102),(R Z5724 u103 103)⟩,⟨(R u68 Z1004 68),(R u120 Z2903 120),Z4732,(R (R Z7136 u30 30) u64 64)⟩,⟨(R u27 Z1347 27),(R Z3232 u64 64),Z4920,(R (R Z7727 u110 110) u111 111)⟩⟩,⟨⟨(R u68 Z169 68),(R u68 Z1853 68),Z3837,Z5338⟩,⟨(R u68 Z590 68),(R u57 (R u53 Z2512 53) 57),Z4246,(R Z6716 u16 16)⟩,⟨(R (R Z1126 u85 85) u118 118),(R u121 Z2930 121),(R (R Z4757 u78 78) u103 103),(R (R Z7291 u64 64) u111 111)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z3341,(R Z5000 u102 102),(R (R Z7768 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z329 u69 69) u103 103),Z1995,Z3881,(R Z5536 u103 103)⟩,⟨(R u77 Z742 77),Z2649,Z4414,(R (R Z6847 u30 30) u64 64)⟩,⟨Z1182,(R u121 (R u106 Z2982 106) 121),(R Z4794 u78 78),(R (R Z7460 u16 16) u64 64)⟩,⟨(R (R Z1552 u78 78) u96 96),Z3531,(R Z5055 u124 124),(R (R Z1552 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1599,Z3642,(R Z5224 u103 103)⟩,⟨(R u77 (R u65 Z418 65) 77),Z2214,Z4088,(R (R Z5662 u102 102) u103 103)⟩,⟨Z944,(R u53 Z2759 53),(R Z4682 u124 124),(R Z7021 u64 64)⟩,⟨Z1288,Z3076,(R Z4875 u78 78),(R (R Z7686 u64 64) u111 111)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z1813 u97 97) u103 103),Z3786,(R Z5282 u124 124)⟩,⟨(R Z544 u91 91),Z2418,Z4170,(R Z5808 u124 124)⟩,⟨(R u68 Z1012 68),(R u120 (R (R Z2907 u118 118) u119 119) 120),(R Z4737 u78 78),(R (R Z7198 u16 16) u110 110)⟩,⟨(R u27 Z1364 27),Z3237,(R Z4949 u124 124),(R (R Z7737 u30 30) u110 110)⟩⟩,⟨⟨(R u68 Z174 68),(R u68 Z1863 68),Z3860,(R Z5387 u124 124)⟩,⟨(R u109 (R u77 Z644 77) 109),Z2581,(R Z4270 u103 103),(R (R Z6783 u16 16) u30 30)⟩,⟨Z1132,Z2946,(R Z4768 u78 78),(R (R Z7433 u16 16) u64 64)⟩,⟨(R (R Z1470 u13 13) u30 30),Z3376,(R Z5010 u103 103),(R Z7823 u110 110)⟩⟩,⟨⟨(R u4 Z341 4),(R Z2052 u48 48),Z3885,Z5553⟩,⟨(R u112 Z793 112),(R (R Z2665 u113 113) u119 119),Z4420,(R Z6891 u30 30)⟩,⟨(R Z1205 u56 56),(R u57 Z3002 57),(R (R Z4814 u78 78) u102 102),Z7501⟩,⟨(R u32 Z1556 32),Z3566,Z5071,(R u32 Z1556 32)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z1604 u91 91) u96 96),Z3686,Z5233⟩,⟨Z440,(R (R Z2238 u105 105) u111 111),Z4113,(R Z5678 u102 102)⟩,⟨(R Z967 u91 91),(R u53 Z2763 53),(R Z4698 u124 124),(R Z7038 u16 16)⟩,⟨Z1326,Z3158,(R (R Z4901 u78 78) u124 124),(R Z7701 u110 110)⟩⟩,⟨⟨(R u68 Z161 68),(R u4 Z1827 4),Z3801,(R Z5304 u124 124)⟩,⟨(R u4 Z561 4),(R u112 Z2497 112),Z4186,(R Z5861 u124 124)⟩,⟨(R u53 Z1027 53),(R u57 Z2916 57),(R Z4745 u78 78),(R Z7237 u64 64)⟩,⟨(R u27 Z1396 27),(R (R (R Z3263 u111 111) u119 119) u125 125),Z4974,(R (R Z7751 u30 30) u111 111)⟩⟩,⟨⟨Z250,Z1942,Z3868,(R (R Z5521 u102 102) u103 103)⟩,⟨Z722,(R (R Z2609 u113 113) u118 118),(R Z4302 u124 124),Z6795⟩,⟨Z1139,(R u57 Z2951 57),(R Z4775 u78 78),(R (R Z7443 u16 16) u64 64)⟩,⟨(R u77 Z1476 77),Z3413,Z5027,(R (R Z7841 u64 64) u111 111)⟩⟩,⟨⟨(R u68 Z361 68),(R u106 Z2178 106),(R Z3996 u78 78),Z5558⟩,⟨(R (R Z859 u85 85) u113 113),(R u120 Z2698 120),(R Z4490 u102 102),(R (R Z6936 u16 16) u30 30)⟩,⟨(R u120 Z1221 120),(R u57 (R u27 Z3012 27) 57),(R Z4821 u78 78),(R Z7587 u64 64)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z3579,Z5106,(R u32 (R u27 Z1560 27) 32)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z3725,(R (R Z5255 u102 102) u124 124)⟩,⟨(R u106 Z482 106),Z2252,Z4118,(R (R Z5706 u102 102) u124 124)⟩,⟨(R u4 Z987 4),(R u53 Z2820 53),(R Z4724 u124 124),(R Z7117 u64 64)⟩,⟨Z1337,(R Z3183 u30 30),(R Z4910 u103 103),Z7713⟩⟩,⟨⟨(R u68 Z165 68),(R u4 Z1837 4),Z3809,(R Z5328 u102 102)⟩,⟨(R u68 Z583 68),(R u112 (R (R Z2501 u110 110) u111 111) 112),(R Z4210 u103 103),(R Z6099 u64 64)⟩,⟨Z1077,(R u57 Z2926 57),(R Z4750 u78 78),(R Z7245 u111 111)⟩,⟨(R u32 Z1413 32),(R u120 (R u112 Z3304 112) 120),(R (R Z4991 u102 102) u103 103),(R (R Z7762 u30 30) u64 64)⟩⟩,⟨⟨Z301,(R Z1949 u37 37),Z3876,(R (R Z5529 u102 102) u124 124)⟩,⟨(R (R Z728 u13 13) u16 16),Z2634,(R Z4374 u102 102),(R Z6836 u111 111)⟩,⟨(R (R Z1177 u85 85) u119 119),(R u121 (R u106 Z2978 106) 121),(R Z4785 u78 78),(R (R (R Z7450 u16 16) u30 30) u111 111)⟩,⟨Z1535,Z3465,Z5046,Z1535⟩⟩,⟨⟨(R u68 Z371 68),(R u106 (R Z2186 u105 105) 106),(R Z4042 u78 78),(R Z5578 u124 124)⟩,⟨Z892,(R u53 Z2721 53),(R Z4512 u102 102),(R (R Z6945 u16 16) u64 64)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u121 Z3036 121),(R (R Z4840 u78 78) u102 102),(R Z7617 u64 64)⟩,⟨(R u27 Z1565 27),Z3594,(R Z5129 u102 102),(R u27 Z1565 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1593,Z3620,(R Z5190 u124 124)⟩,⟨(R u68 Z379 68),Z2196,Z4066,Z5586⟩,⟨Z917,(R u53 Z2732 53),(R Z4552 u103 103),(R (R Z6997 u30 30) u110 110)⟩,⟨(R u121 Z1270 121),(R Z3073 u64 64),(R (R Z4858 u78 78) u103 103),(R Z7677 u64 64)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),Z1770,Z3776,(R Z5266 u103 103)⟩,⟨Z526,(R u112 (R u106 Z2279 106) 112),(R Z4146 u103 103),(R (R Z5744 u103 103) u124 124)⟩,⟨(R u68 Z1006 68),(R u120 Z2904 120),(R Z4733 u78 78),(R Z7191 u16 16)⟩,⟨(R u27 Z1349 27),(R Z3233 u64 64),Z4928,(R (R Z7729 u64 64) u110 110)⟩⟩,⟨⟨(R u68 Z170 68),(R u68 Z1857 68),Z3854,(R Z5354 u102 102)⟩,⟨(R u68 Z592 68),(R u57 (R u53 Z2518 53) 57),Z4248,(R Z6721 u30 30)⟩,⟨(R (R Z1127 u85 85) u118 118),(R u121 Z2934 121),(R Z4759 u78 78),(R Z7412 u16 16)⟩,⟨(R (R Z1446 u96 96) u124 124),Z3351,(R Z5001 u102 102),(R (R Z7791 u110 110) u111 111)⟩⟩,⟨⟨(R (R Z333 u69 69) u103 103),(R Z1998 u37 37),Z3882,(R Z5537 u103 103)⟩,⟨(R u77 Z743 77),(R (R Z2660 u113 113) u119 119),Z4416,(R Z6853 u111 111)⟩,⟨(R u32 Z1184 32),Z2999,(R (R Z4796 u78 78) u124 124),(R (R (R Z7483 u16 16) u110 110) u111 111)⟩,⟨Z1553,Z3538,Z5056,Z1553⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z1600 u91 91) u96 96),Z3647,Z5226⟩,⟨(R u77 (R u65 Z424 65) 77),Z2215,Z4104,(R Z5674 u102 102)⟩,⟨Z956,(R u53 Z2760 53),Z4686,(R Z7026 u64 64)⟩,⟨(R Z1310 u30 30),(R u57 (R u53 Z3110 53) 57),(R (R Z4891 u78 78) u124 124),(R Z7688 u30 30)⟩⟩,⟨⟨(R u4 Z154 4),(R (R Z1814 u97 97) u103 103),Z3787,Z5283⟩,⟨(R Z545 u91 91),Z2419,(R Z4178 u124 124),Z5809⟩,⟨(R u68 Z1013 68),(R u120 (R (R Z2908 u118 118) u119 119) 120),(R (R Z4739 u78 78) u102 102),(R (R Z7199 u16 16) u111 111)⟩,⟨(R u27 Z1366 27),Z3244,Z4951,(R (R Z7740 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z176 1),(R u68 Z1864 68),Z3861,(R Z5409 u124 124)⟩,⟨(R (R u77 (R Z646 u69 69) 77) u78 78),Z2582,Z4278,(R Z6784 u16 16)⟩,⟨Z1135,(R u57 Z2947 57),(R Z4770 u78 78),(R (R Z7434 u16 16) u30 30)⟩,⟨(R (R Z1471 u13 13) u30 30),Z3382,(R Z5011 u103 103),(R (R Z7827 u110 110) u111 111)⟩⟩,⟨⟨(R u4 Z346 4),(R u120 (R u112 Z2073 112) 120),Z3886,Z5554⟩,⟨(R (R Z805 u78 78) u96 96),Z2666,(R (R Z4470 u102 102) u103 103),(R Z6902 u16 16)⟩,⟨(R u120 Z1212 120),(R u57 (R u27 Z3003 27) 57),(R (R Z4815 u78 78) u103 103),(R Z7521 u64 64)⟩,⟨(R u32 Z1557 32),Z3574,(R Z5085 u124 124),(R u32 Z1557 32)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u32 Z1611 32),Z3689,Z5234⟩,⟨(R Z462 u42 42),(R (R Z2241 u105 105) u111 111),Z4114,(R Z5679 u102 102)⟩,⟨(R Z968 u91 91),(R u53 Z2817 53),Z4702,(R Z7043 u30 30)⟩,⟨Z1331,(R (R Z3180 u30 30) u64 64),(R (R Z4902 u78 78) u124 124),(R Z7702 u111 111)⟩⟩,⟨⟨(R u68 Z162 68),(R u4 Z1831 4),Z3803,Z5305⟩,⟨(R u68 Z574 68),(R u112 Z2498 112),Z4190,(R Z5866 u124 124)⟩,⟨(R u53 Z1032 53),(R u57 Z2918 57),(R Z4746 u78 78),Z7239⟩,⟨(R u27 Z1398 27),(R u120 Z3292 120),(R Z4976 u124 124),(R (R Z7753 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z275 u69 69) u78 78),Z1944,Z3873,(R Z5523 u102 102)⟩,⟨Z723,(R Z2610 u113 113),(R Z4304 u124 124),(R Z6796 u30 30)⟩,⟨Z1151,(R u57 Z2953 57),(R (R Z4781 u78 78) u124 124),(R (R Z7444 u16 16) u30 30)⟩,⟨(R (R Z1495 u85 85) u125 125),Z3417,Z5028,(R (R Z7847 u64 64) u111 111)⟩⟩,⟨⟨(R u68 Z365 68),(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R Z4008 u78 78) u103 103),Z5572⟩,⟨Z864,(R u120 Z2699 120),(R Z4506 u102 102),(R Z6937 u16 16)⟩,⟨(R u120 Z1224 120),(R u57 Z3013 57),(R (R Z4823 u78 78) u124 124),(R Z7590 u30 30)⟩,⟨(R u32 Z1561 32),Z3589,(R Z5112 u124 124),(R u32 Z1561 32)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z1712,Z3726,(R Z5256 u102 102)⟩,⟨(R Z487 u78 78),(R (R Z2264 u42 42) u48 48),Z4120,(R Z5720 u103 103)⟩,⟨(R u4 Z989 4),(R u53 Z2821 53),(R Z4726 u124 124),(R Z7125 u111 111)⟩,⟨Z1338,(R (R (R Z3205 u110 110) u118 118) u125 125),Z4912,(R Z7715 u111 111)⟩⟩,⟨⟨(R u68 Z166 68),(R u4 Z1838 4),Z3823,(R Z5329 u103 103)⟩,⟨(R u68 Z586 68),(R u112 (R (R Z2502 u110 110) u111 111) 112),Z4230,(R Z6445 u64 64)⟩,⟨(R Z1100 u30 30),(R u57 Z2927 57),(R Z4751 u78 78),(R (R Z7253 u30 30) u110 110)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z3331,(R Z4993 u102 102),(R (R (R Z7763 u30 30) u110 110) u111 111)⟩⟩,⟨⟨Z303,Z1982,Z3877,(R Z5530 u102 102)⟩,⟨(R u77 Z732 77),Z2635,Z4398,(R Z6838 u64 64)⟩,⟨(R (R Z1178 u85 85) u119 119),(R u121 Z2979 121),(R (R Z4787 u78 78) u102 102),(R (R (R Z7452 u16 16) u30 30) u64 64)⟩,⟨Z1544,Z3467,Z5049,Z1544⟩⟩,⟨⟨(R u68 Z372 68),(R (R u106 (R Z2187 u105 105) 106) u110 110),(R Z4045 u78 78),Z5579⟩,⟨Z895,(R u53 Z2722 53),(R Z4520 u103 103),(R Z6970 u64 64)⟩,⟨(R u57 Z1242 57),(R u121 Z3037 121),(R (R Z4848 u78 78) u102 102),(R (R Z7631 u64 64) u111 111)⟩,⟨(R u27 Z1566 27),Z3596,(R (R Z5135 u102 102) u124 124),(R u27 Z1566 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1594,Z3635,(R Z5191 u124 124)⟩,⟨(R u1 Z389 1),Z2198,(R Z4076 u102 102),(R (R Z5658 u102 102) u103 103)⟩,⟨(R u27 Z935 27),(R u53 (R Z2736 u37 37) 53),(R Z4610 u124 124),(R (R Z7000 u30 30) u64 64)⟩,⟨(R u121 Z1271 121),(R Z3074 u64 64),(R (R Z4873 u78 78) u124 124),(R Z7681 u64 64)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),Z1782,Z3780,(R Z5267 u103 103)⟩,⟨(R Z540 u91 91),(R u112 (R u106 Z2281 106) 112),Z4154,(R (R Z5750 u103 103) u124 124)⟩,⟨(R u68 Z1008 68),(R u120 Z2905 120),(R Z4734 u78 78),(R (R Z7192 u16 16) u30 30)⟩,⟨(R u27 Z1358 27),(R Z3234 u64 64),Z4936,(R (R Z7731 u64 64) u111 111)⟩⟩,⟨⟨(R u68 Z171 68),(R u68 Z1859 68),Z3858,(R (R Z5360 u102 102) u124 124)⟩,⟨(R u109 (R u77 Z638 77) 109),Z2560,Z4250,(R Z6749 u16 16)⟩,⟨Z1129,(R u121 Z2938 121),(R (R Z4765 u78 78) u124 124),(R (R Z7413 u16 16) u30 30)⟩,⟨Z1447,Z3355,(R Z5003 u103 103),(R (R Z7795 u64 64) u111 111)⟩⟩,⟨⟨(R u4 Z335 4),(R Z2001 u37 37),Z3883,(R (R Z5539 u103 103) u124 124)⟩,⟨(R u77 Z745 77),(R (R Z2661 u113 113) u119 119),Z4417,(R (R Z6880 u64 64) u110 110)⟩,⟨(R u32 Z1193 32),(R u57 Z3000 57),(R Z4797 u78 78),(R (R (R Z7487 u16 16) u64 64) u111 111)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z3543,Z5064,(R u32 (R u27 Z1554 27) 32)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z1601 u91 91) u96 96),Z3675,Z5229⟩,⟨(R u65 Z427 65),(R (R Z2236 u105 105) u111 111),(R Z4110 u124 124),(R Z5675 u102 102)⟩,⟨(R Z964 u91 91),(R u53 Z2761 53),Z4690,(R (R Z7033 u64 64) u110 110)⟩,⟨(R Z1311 u30 30),(R u57 (R u53 Z3116 53) 57),(R (R Z4895 u78 78) u124 124),(R (R Z7694 u30 30) u111 111)⟩⟩,⟨⟨(R u4 Z158 4),(R Z1816 u103 103),Z3789,Z5284⟩,⟨(R u4 Z548 4),Z2420,Z4182,(R Z5814 u124 124)⟩,⟨(R u68 Z1015 68),(R u120 (R (R Z2909 u118 118) u119 119) 120),(R (R Z4740 u78 78) u103 103),(R (R Z7201 u16 16) u64 64)⟩,⟨Z1394,(R (R (R Z3258 u111 111) u119 119) u125 125),(R Z4967 u102 102),(R (R Z7747 u30 30) u64 64)⟩⟩,⟨⟨Z228,Z1937,Z3862,(R Z5415 u124 124)⟩,⟨Z670,(R (R Z2607 u113 113) u118 118),Z4290,(R (R Z6789 u16 16) u110 110)⟩,⟨Z1136,(R u57 Z2948 57),(R (R Z4772 u78 78) u102 102),(R Z7435 u16 16)⟩,⟨(R (R Z1472 u13 13) u30 30),Z3386,Z5023,(R (R Z7829 u64 64) u110 110)⟩⟩,⟨⟨(R u4 Z347 4),(R u120 (R u112 Z2076 112) 120),(R Z3976 u78 78),(R Z5556 u124 124)⟩,⟨(R u65 Z840 65),Z2668,(R (R Z4472 u102 102) u103 103),Z6906⟩,⟨(R u120 Z1215 120),(R u57 Z3010 57),(R Z4817 u78 78),Z7580⟩,⟨(R u32 (R u27 Z1558 27) 32),Z3575,(R Z5103 u102 102),(R u32 (R u27 Z1558 27) 32)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R u32 (R Z1628 u30 30) 32) u64 64),Z3691,(R (R Z5247 u102 102) u103 103)⟩,⟨(R Z464 u42 42),Z2242,Z4115,(R (R Z5699 u102 102) u124 124)⟩,⟨(R Z969 u91 91),(R u53 Z2818 53),Z4704,(R (R Z7072 u16 16) u30 30)⟩,⟨Z1335,(R (R Z3181 u30 30) u64 64),(R Z4903 u78 78),(R Z7704 u64 64)⟩⟩,⟨⟨(R u68 Z163 68),(R u4 Z1833 4),Z3805,(R Z5310 u124 124)⟩,⟨(R u68 Z577 68),(R u112 Z2499 112),Z4198,(R Z5872 u124 124)⟩,⟨(R u53 Z1038 53),(R u57 Z2920 57),(R (R Z4748 u78 78) u124 124),Z7241⟩,⟨(R u32 (R u27 Z1401 27) 32),(R u112 Z3293 112),Z4977,(R (R Z7758 u30 30) u64 64)⟩⟩,⟨⟨(R (R (R Z276 u69 69) u78 78) u102 102),(R Z1945 u37 37),Z3874,(R Z5526 u102 102)⟩,⟨Z724,(R (R Z2611 u113 113) u118 118),Z4306,(R Z6802 u110 110)⟩,⟨Z1160,(R u57 Z2955 57),(R Z4782 u78 78),(R (R Z7447 u16 16) u30 30)⟩,⟨Z1531,Z3422,(R Z5044 u124 124),(R (R (R Z7850 u64 64) u110 110) u111 111)⟩⟩,⟨⟨(R u68 Z366 68),(R (R u106 (R Z2184 u105 105) 106) u110 110),(R Z4026 u78 78),(R Z5574 u124 124)⟩,⟨Z882,(R u120 Z2705 120),(R Z4508 u102 102),(R (R Z6942 u16 16) u110 110)⟩,⟨(R Z1229 u96 96),(R u57 (R u27 Z3014 27) 57),(R Z4824 u78 78),(R (R Z7596 u30 30) u64 64)⟩,⟨(R u32 Z1562 32),Z3591,Z5113,(R u32 Z1562 32)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z1734 u42 42),Z3729,(R Z5259 u103 103)⟩,⟨Z493,(R u112 (R u106 Z2269 106) 112),Z4122,(R (R Z5722 u103 103) u124 124)⟩,⟨(R u68 Z999 68),(R u53 Z2822 53),(R Z4728 u124 124),(R (R Z7133 u30 30) u110 110)⟩,⟨Z1339,(R (R Z3207 u110 110) u125 125),(R Z4918 u124 124),(R Z7717 u64 64)⟩⟩,⟨⟨(R u68 Z167 68),(R u68 Z1848 68),Z3830,Z5331⟩,⟨(R u68 Z587 68),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R Z4242 u124 124),(R Z6447 u64 64)⟩,⟨(R (R Z1124 u85 85) u118 118),(R u57 Z2928 57),(R Z4754 u78 78),(R (R Z7256 u30 30) u64 64)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z3337,(R Z4996 u102 102),(R (R (R Z7765 u30 30) u64 64) u110 110)⟩⟩,⟨⟨Z306,Z1984,Z3879,(R Z5531 u102 102)⟩,⟨(R u77 Z733 77),Z2639,Z4402,(R (R Z6844 u30 30) u110 110)⟩,⟨(R (R Z1179 u85 85) u119 119),(R u121 (R u106 Z2980 106) 121),(R (R Z4788 u78 78) u103 103),(R (R Z7457 u16 16) u110 110)⟩,⟨(R (R Z1549 u78 78) u96 96),Z3498,Z5050,(R (R Z1549 u78 78) u96 96)⟩⟩,⟨⟨(R u68 Z373 68),Z2189,(R Z4046 u78 78),Z5580⟩,⟨Z899,(R u53 Z2723 53),(R (R Z4542 u103 103) u124 124),(R Z6981 u64 64)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u121 Z3039 121),(R (R Z4850 u78 78) u103 103),(R (R Z7651 u30 30) u64 64)⟩,⟨Z1568,Z3614,(R Z5137 u102 102),Z1568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1595,Z3637,(R Z5223 u102 102)⟩,⟨(R u65 Z415 65),Z2207,(R Z4080 u103 103),(R (R (R Z5660 u102 102) u103 103) u124 124)⟩,⟨Z940,(R u53 Z2758 53),Z4616,(R Z7008 u64 64)⟩,⟨(R u121 Z1279 121),(R Z3075 u64 64),(R Z4874 u78 78),(R (R Z7684 u64 64) u110 110)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z1787,Z3784,Z5280⟩,⟨(R Z543 u91 91),Z2368,Z4166,(R (R Z5751 u103 103) u124 124)⟩,⟨(R u68 Z1010 68),(R u120 (R (R Z2906 u118 118) u119 119) 120),(R Z4735 u78 78),(R Z7193 u16 16)⟩,⟨(R u27 Z1363 27),(R Z3235 u64 64),(R Z4940 u102 102),(R Z7732 u64 64)⟩⟩,⟨⟨(R u68 Z172 68),(R u68 Z1862 68),Z3859,(R (R Z5370 u103 103) u124 124)⟩,⟨(R u109 (R u77 Z641 77) 109),Z2576,(R Z4266 u102 102),(R Z6754 u30 30)⟩,⟨Z1130,(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u125 125),(R Z4767 u78 78),(R (R Z7430 u16 16) u110 110)⟩,⟨(R Z1469 u30 30),Z3357,(R (R Z5009 u103 103) u124 124),(R Z7822 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z2030,Z3884,(R Z5540 u103 103)⟩,⟨(R u112 Z791 112),(R (R Z2662 u113 113) u119 119),Z4419,(R Z6886 u16 16)⟩,⟨(R u32 Z1196 32),(R u57 Z3001 57),(R Z4798 u78 78),Z7490⟩,⟨(R u32 Z1555 32),Z3550,(R Z5070 u124 124),(R u32 Z1555 32)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z1602 u91 91) u96 96),Z3684,(R Z5232 u124 124)⟩,⟨(R u77 (R u65 Z430 65) 77),(R (R Z2237 u105 105) u111 111),(R Z4112 u124 124),(R (R Z5677 u102 102) u124 124)⟩,⟨Z966,(R u53 Z2762 53),Z4692,(R (R Z7035 u64 64) u111 111)⟩,⟨(R Z1314 u30 30),(R u57 (R u53 Z3123 53) 57),(R Z4896 u78 78),(R (R Z7696 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z160 68),(R (R Z1817 u97 97) u103 103),Z3792,Z5301⟩,⟨(R u4 Z555 4),Z2421,Z4184,(R Z5815 u124 124)⟩,⟨(R u68 Z1016 68),(R u57 Z2914 57),(R Z4742 u78 78),(R Z7226 u64 64)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R (R (R Z3261 u111 111) u119 119) u125 125),Z4970,(R (R Z7750 u30 30) u110 110)⟩⟩,⟨⟨Z248,Z1939,Z3866,(R Z5416 u124 124)⟩,⟨Z705,(R (R Z2608 u113 113) u118 118),Z4294,(R (R Z6790 u16 16) u111 111)⟩,⟨Z1137,(R u57 Z2950 57),(R (R Z4773 u78 78) u103 103),(R (R Z7441 u16 16) u111 111)⟩,⟨(R Z1473 u13 13),Z3412,(R Z5026 u124 124),(R (R Z7831 u64 64) u111 111)⟩⟩,⟨⟨(R u4 Z353 4),(R u106 Z2177 106),(R Z3982 u78 78),Z5557⟩,⟨(R u65 Z851 65),(R u120 Z2693 120),(R Z4478 u102 102),(R Z6935 u16 16)⟩,⟨(R u120 Z1218 120),(R u57 Z3011 57),(R Z4820 u78 78),Z7586⟩,⟨(R u32 (R u27 Z1559 27) 32),Z3577,(R Z5104 u103 103),(R u32 (R u27 Z1559 27) 32)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z3719,(R Z5249 u102 102)⟩,⟨(R u106 Z476 106),Z2250,Z4116,(R Z5700 u102 102)⟩,⟨Z970,(R u53 Z2819 53),(R Z4722 u124 124),(R Z7073 u16 16)⟩,⟨Z1336,(R (R Z3182 u30 30) u64 64),(R Z4909 u102 102),(R Z7711 u64 64)⟩⟩,⟨⟨(R u68 Z164 68),(R u4 Z1836 4),Z3806,(R Z5311 u124 124)⟩,⟨(R u68 Z580 68),(R u112 Z2500 112),(R Z4206 u102 102),(R Z6097 u64 64)⟩,⟨Z1076,(R u57 Z2922 57),(R Z4749 u78 78),Z7243⟩,⟨(R u32 Z1407 32),(R u120 (R u112 Z3298 112) 120),Z4978,(R (R Z7759 u30 30) u110 110)⟩⟩,⟨⟨(R (R (R Z279 u69 69) u78 78) u102 102),(R Z1948 u37 37),Z3875,(R Z5527 u102 102)⟩,⟨Z725,Z2613,Z4310,(R Z6828 u64 64)⟩,⟨Z1163,(R u121 Z2977 121),(R Z4783 u78 78),(R (R (R Z7449 u16 16) u30 30) u110 110)⟩,⟨Z1533,Z3427,Z5045,Z1533⟩⟩,⟨⟨(R u68 Z367 68),(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R Z4040 u78 78) u124 124),Z5575⟩,⟨Z891,(R Z2716 u124 124),(R Z4510 u102 102),(R (R Z6943 u16 16) u111 111)⟩,⟨Z1235,(R u57 (R u27 Z3015 27) 57),(R Z4825 u78 78),(R Z7615 u111 111)⟩,⟨(R u32 Z1563 32),Z3593,Z5114,(R u32 Z1563 32)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z1761 u97 97) u102 102),Z3756,(R Z5263 u103 103)⟩,⟨(R u27 Z512 27),(R u112 Z2273 112),Z4126,(R Z5723 u103 103)⟩,⟨(R u68 Z1002 68),(R u120 Z2902 120),Z4730,(R (R Z7134 u30 30) u111 111)⟩,⟨Z1340,(R (R (R Z3209 u110 110) u118 118) u125 125),Z4919,(R Z7724 u111 111)⟩⟩,⟨⟨(R u68 Z168 68),(R u68 Z1851 68),Z3833,(R Z5337 u124 124)⟩,⟨(R u68 Z589 68),(R u112 (R (R Z2504 u110 110) u111 111) 112),(R Z4244 u124 124),(R Z6589 u111 111)⟩,⟨(R (R Z1125 u85 85) u118 118),(R u57 Z2929 57),(R (R Z4756 u78 78) u102 102),(R Z7274 u110 110)⟩,⟨(R (R Z1444 u91 91) u124 124),Z3339,(R (R Z4999 u102 102) u124 124),(R (R (R Z7767 u30 30) u64 64) u111 111)⟩⟩,⟨⟨(R Z328 u69 69),Z1986,Z3880,(R Z5533 u103 103)⟩,⟨(R u77 Z734 77),Z2648,Z4404,(R (R Z6845 u30 30) u111 111)⟩,⟨(R (R Z1181 u85 85) u119 119),(R u121 Z2981 121),(R Z4790 u78 78),(R (R Z7458 u16 16) u111 111)⟩,⟨(R (R Z1550 u78 78) u96 96),Z3528,(R Z5054 u124 124),(R (R Z1550 u78 78) u96 96)⟩⟩,⟨⟨(R u68 Z377 68),Z2193,(R Z4048 u78 78),(R Z5584 u124 124)⟩,⟨Z908,(R u53 Z2725 53),(R (R Z4544 u103 103) u124 124),Z6983⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z3050 u91 91) u124 124),(R (R (R Z4856 u78 78) u103 103) u124 124),(R Z7666 u64 64)⟩,⟨(R u27 Z1571 27),Z3615,(R Z5139 u103 103),(R u27 Z1571 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12668 ok12668)
