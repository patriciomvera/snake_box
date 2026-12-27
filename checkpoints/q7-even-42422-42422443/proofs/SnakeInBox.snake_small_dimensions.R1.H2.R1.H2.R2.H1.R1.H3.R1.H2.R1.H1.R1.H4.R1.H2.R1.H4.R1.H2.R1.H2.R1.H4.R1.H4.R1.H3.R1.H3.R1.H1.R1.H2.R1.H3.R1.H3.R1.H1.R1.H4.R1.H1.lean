import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s31651 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 33538393350157) (lf 14630551642) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323589) (lf 1130506869958737932) (lf 130306155323589) (lf 130306155323589)) (node (lf 811083) (lf 6936768483318561112078) (lf 811083) (lf 811083))) (node (node (lf 11476885643) (lf 15033171973) (lf 11476885643) (lf 11476885643)) (node (lf 16174686381) (lf 954858784151748654) (lf 16174686381) (lf 16174686381)) (node (lf 14295916739) (lf 972865487086747680) (lf 14295916739) (lf 14295916739)) (node (lf 2056439) (lf 8191201127926667378710) (lf 2056439) (lf 2056439))) (node (node (lf 14228324498) (lf 1116991671687872540) (lf 14228324498) (lf 14228324498)) (node (lf 103916399648939) (lf 1080987063388209206) (lf 103916399648939) (lf 103916399648939)) (node (lf 119311441764505) (lf 1022431477776384068) (lf 119311441764505) (lf 119311441764505)) (node (lf 14093884496544902529118) (lf 7010555469509138186272) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351717) (lf 11677384750) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1135033564162474068) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457315920) (lf 7305649320498383061004) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309863) (lf 990910676418101286) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3539313) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 136354877866086) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027415695) (lf 1022420479036063758) (lf 14027415695) (lf 14027415695)) (node (lf 2056363) (lf 990896381156114446) (lf 2056363) (lf 2056363))) (node (node (lf 112159850864778) (lf 94564711235591) (lf 112159850864778) (lf 112159850864778)) (node (lf 1482805) (lf 9371954891426951331886) (lf 1482805) (lf 1482805)) (node (lf 14832836821) (lf 124809335046180) (lf 14832836821) (lf 14832836821)) (node (lf 7852564533) (lf 990879889286758426) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797335) (lf 1080976068271767580) (lf 2214797335) (lf 2214797335)) (node (lf 11658617006051033448476) (lf 8043744288718243676218) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 12765696389844703002650) (lf 124809335472216) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2089201) (lf 7674692299359418548256) (lf 2089201) (lf 2089201))) (node (node (lf 56628540203047) (lf 136351522422836) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 8855473100950141190230) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709890961569) (lf 7969786150348663422988) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227961) (lf 990906279042613296) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 91277957943850287122169894) (lf 954857684640120876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978771065159822) (lf 1022431474689376278) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584210991) (lf 7231844335302459260950) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957263) (lf 123154362826848) (lf 5435957263) (lf 5435957263)) (node (lf 34638441930803) (lf 8043744285419708792884) (lf 34638441930803) (lf 34638441930803)) (node (lf 122610110882003) (lf 1022425978875985968) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114800375) (lf 7969822186842263846938) (lf 17114800375) (lf 17114800375))) (node (node (lf 10404224881745549475850) (lf 1144031961552699420) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 69823216672815) (lf 9150539935839179931724) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709890978005) (lf 5903633720499123699724) (lf 123709890978005) (lf 123709890978005)) (node (lf 3260681) (lf 6936768495413189017636) (lf 3260681) (lf 3260681))) (node (node (lf 3288670245) (lf 116560715481146) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 9372026973210245202010) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076771388835266596) (lf 7969849200743446724620) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342661) (lf 990910677626060856) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646737) (lf 131950455947292) (lf 1646737) (lf 1646737)) (node (lf 8781505959783715618958) (lf 9371909854331165917228) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16175079633) (lf 1022435873004388378) (lf 16175079633) (lf 16175079633)) (node (lf 16175194289) (lf 8191102048734865047574) (lf 16175194289) (lf 16175194289))) (node (node (lf 14027202705) (lf 2064412) (lf 14027202705) (lf 14027202705)) (node (lf 11511308765289750265880) (lf 9372026952319524274228) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9076798001593970114710) (lf 1022431477239513148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641107641) (lf 6493992592248802672672) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 53328528777241) (lf 138553900974108) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685025441) (lf 1144052857508446284) (lf 12685025441) (lf 12685025441)) (node (lf 69825364451415) (lf 6051252709085342334988) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326231) (lf 999920074561929252) (lf 3326231) (lf 3326231))) (node (node (lf 3959808043) (lf 117661971955796) (lf 3959808043) (lf 3959808043)) (node (lf 1794251) (lf 1135039062928654438) (lf 1794251) (lf 1794251)) (node (lf 7584145481) (lf 7969669057857863204878) (lf 7584145481) (lf 7584145481)) (node (lf 3490133) (lf 990910677894496316) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 90673421238057828838834188) (lf 139652607492186) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 972854491970469900) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958125) (lf 990888684574605326) (lf 1958125) (lf 1958125))) (node (node (lf 24740957921293) (lf 15435874309) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 1116988373153005614) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 138003474546720) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 8191237156723686408214) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 131948911968284) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 1117019159478976566) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762026697) (lf 1022431477910601798) (lf 136903762026697) (lf 136903762026697)) (node (lf 115457101795695841518534718) (lf 7969786161343779700768) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88255274378863047984037892) (lf 123156980039726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289283) (lf 1135043459767271508) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025212121) (lf 8191093036038052151308) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522861) (lf 990893084902883376) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3506547) (lf 1597587) (lf 1597587)) (node (lf 130304812884109) (lf 16913399920) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966988943) (lf 1022435872199081998) (lf 14966988943) (lf 14966988943)) (node (lf 7584194637) (lf 999920073085534222) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 136347495350279) (lf 1171471) (lf 1171471)) (node (lf 11363716799950764785700) (lf 1135033561612337198) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14832804037) (lf 1022418281623388198) (lf 14832804037) (lf 14832804037)) (node (lf 16712114357) (lf 7010510430214329516058) (lf 16712114357) (lf 16712114357))) (node (node (lf 5972959257) (lf 963886874261880860) (lf 5972959257) (lf 5972959257)) (node (lf 103916399665325) (lf 981886980059775034) (lf 103916399665325) (lf 103916399665325)) (node (lf 122610379350227) (lf 124809469722718) (lf 122610379350227) (lf 122610379350227)) (node (lf 2072801) (lf 7231979448788838760480) (lf 2072801) (lf 2072801))) (node (node (lf 88859811120685952419553286) (lf 13690830902) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466154191170060422) (lf 9372026971011221946454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101272273) (lf 7010591487311040937996) (lf 15101272273) (lf 15101272273)) (node (lf 3391803) (lf 999920075367235632) (lf 3391803) (lf 3391803)))) (node (node (node (lf 335879) (lf 3506559) (lf 335879) (lf 335879)) (node (lf 97318524477583) (lf 8855274919476792344620) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 1022439171270885398) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974511) (lf 990879889018322966) (lf 1974511) (lf 1974511))) (node (node (lf 3288604689) (lf 131948912345095) (lf 3288604689) (lf 3288604689)) (node (lf 34638307680279) (lf 9371909858729212428340) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610110881943) (lf 138003474677808) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783959) (lf 990895282449776666) (lf 17114783959) (lf 17114783959))) (node (node (lf 102264984453258) (lf 123152013983772) (lf 102264984453258) (lf 102264984453258)) (node (lf 140200551866543) (lf 981896875664425036) (lf 140200551866543) (lf 140200551866543)) (node (lf 139103053766861) (lf 6789077436038792790028) (lf 139103053766861) (lf 139103053766861)) (node (lf 3244301) (lf 6936804524210208047140) (lf 3244301) (lf 3244301))) (node (node (lf 401449) (lf 126456320278586) (lf 401449) (lf 401449)) (node (lf 14564270277) (lf 1144037459110953056) (lf 14564270277) (lf 14564270277)) (node (lf 135805726941383) (lf 7969876222341210996748) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260743) (lf 7674701321951836094524) (lf 3260743) (lf 3260743)))) (node (node (node (lf 900812294652559494) (lf 11677319173) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 11215841098488869093392) (lf 8486511174787770613804) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178579089) (lf 1022407286104293408) (lf 132505178579089) (lf 132505178579089)) (node (lf 16174948529) (lf 7969786155846221561878) (lf 16174948529) (lf 16174948529))) (node (node (lf 1237139) (lf 837764092583575580) (lf 1237139) (lf 1237139)) (node (lf 16711622837) (lf 1080966172666970166) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348809) (lf 1130522266342981692) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007707) (lf 7231862355198526914592) (lf 1007707) (lf 1007707))) (node (node (lf 1297089471455625232) (lf 138555109081116) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1515697) (lf 1135024768069320788) (lf 1515697) (lf 1515697)) (node (lf 15101321431) (lf 6936696424625011425292) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 6936804525309719674918) (lf 3490077) (lf 3490077))) (node (node (lf 11611234467) (lf 131955623329876) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 1144052859924365424) (lf 1679437) (lf 1679437)) (node (lf 7584129065) (lf 6125039686479826386958) (lf 7584129065) (lf 7584129065)) (node (lf 3178841) (lf 7969876249829001691198) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286731) (lf 3178857) (lf 286731) (lf 286731)) (node (lf 103915460059301) (lf 16913268832) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132676) (lf 1022439170599796748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941675) (lf 990893082621181966) (lf 1941675) (lf 1941675))) (node (node (lf 81000833945388945089052676) (lf 16107233392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187603) (lf 8264979110216524578862) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486623812) (lf 1022413883442593828) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1859763) (lf 990906277297782806) (lf 1859763) (lf 1859763))) (node (node (lf 10256777044238889312262) (lf 102261292744732) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9224227824150619963546) (lf 138555109081142) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9150593986187843240136) (lf 972891875365814352) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 140204310257855) (lf 7010591498306157215776) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 99517413499043) (lf 136351119769646) (lf 99517413499043) (lf 99517413499043)) (node (lf 116561655931074) (lf 1135026967226826838) (lf 116561655931074) (lf 116561655931074)) (node (lf 123710025179345) (lf 7969741114352389636108) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244337) (lf 7305757426680649449520) (lf 3244337) (lf 3244337)))) (node (node (node (lf 303109) (lf 3408249) (lf 303109) (lf 303109)) (node (lf 8707709976289488486540) (lf 17047715966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966939791) (lf 1022401787874983958) (lf 14966939791) (lf 14966939791)) (node (lf 16980517101) (lf 7969687076654419230742) (lf 16980517101) (lf 16980517101))) (node (node (lf 96216999387275) (lf 1117009263874179079) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685058227) (lf 837768490630168628) (lf 12685058227) (lf 12685058227)) (node (lf 1761367) (lf 1022431475763118118) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 6936768489915630878746) (lf 2023543) (lf 2023543))) (node (node (lf 14563877015) (lf 1117009263874179100) (lf 14563877015) (lf 14563877015)) (node (lf 16980091061) (lf 1135030263882711098) (lf 16980091061) (lf 16980091061)) (node (lf 121510733373595) (lf 6124958620587021942796) (lf 121510733373595) (lf 121510733373595)) (node (lf 1144052860462170336) (lf 7305793446681575456800) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 1035920284480454790) (lf 15033172022) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286983) (lf 8855446081551400173658) (lf 5973286983) (lf 5973286983)) (node (lf 8302034753247350751392) (lf 990893082486964236) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522875) (lf 990895284463042616) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598041) (lf 112155286536199) (lf 598041) (lf 598041)) (node (lf 96218744414351) (lf 954857685714108460) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473473078722576) (lf 1022408385213284378) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16040911023) (lf 8191093041535610290198) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715087) (lf 442396) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730988573316399126) (lf 9371927873127721943092) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068487) (lf 1022431476971077688) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440164409) (lf 990896381961420826) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 981886983751221386) (lf 1144037459110920220) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819308705) (lf 1135030265090670668) (lf 12819308705) (lf 12819308705)) (node (lf 1135030266232520916) (lf 7969669056758351577100) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3244303) (lf 8191201135623248773156) (lf 3244303) (lf 3244303))) (node (node (lf 12416524455) (lf 139650460008506) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 1144052858850623584) (lf 6107537483) (lf 6107537483)) (node (lf 1108016365720846502) (lf 990910674673270796) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457357) (lf 7674728343549600366652) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1812062219) (lf 442373) (lf 1812062219) (lf 1812062219)) (node (lf 11879702701) (lf 8855473077860397006892) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1022418281220735008) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 7969822184643240591382) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 1080958476085461020) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 138552692867126) (lf 1531963) (lf 1531963)) (node (lf 66526963769369) (lf 1022424880303865918) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056411) (lf 6789149504627947126816) (lf 2056411) (lf 2056411))) (node (node (lf 2617548835) (lf 11543167020) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 8486511196778003169364) (lf 4765294659) (lf 4765294659)) (node (lf 17114587355) (lf 7969714092754625363980) (lf 17114587355) (lf 17114587355)) (node (lf 3277089) (lf 7010609516003201613862) (lf 3277089) (lf 3277089))) (node (node (lf 12550791339) (lf 119861129461846) (lf 12550791339) (lf 12550791339)) (node (lf 12249124497688531386380) (lf 1022399588180606988) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8121098281) (lf 7674566188674247294990) (lf 8121098281) (lf 8121098281)) (node (lf 3342681) (lf 7969930296323065118788) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 16643981412) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 1022407284896333838) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958059) (lf 7969840194643703595022) (lf 1958059) (lf 1958059))) (node (node (lf 112709673787531) (lf 2064389) (lf 112709673787531) (lf 112709673787531)) (node (lf 12148170899) (lf 1135024765519183918) (lf 12148170899) (lf 12148170899)) (node (lf 14564368595) (lf 1022424878559035428) (lf 14564368595) (lf 14564368595)) (node (lf 8121131109) (lf 6493974574551758274586) (lf 8121131109) (lf 8121131109))) (node (node (lf 963853893275631750) (lf 1144016568389681180) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33539064504365) (lf 918836585276473402) (lf 33539064504365) (lf 33539064504365)) (node (lf 9150593986187843141784) (lf 138003474939984) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114833121) (lf 990893083829141536) (lf 17114833121) (lf 17114833121))) (node (node (lf 98967322140834) (lf 102266661453876) (lf 98967322140834) (lf 98967322140834)) (node (lf 12027736542807803314182) (lf 1080981565830103126) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123710025113761) (lf 6936768482219049484300) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424565) (lf 8191201142220318539824) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 34637904994343) (lf 7896017206044386557996) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040845455) (lf 1022418280549646358) (lf 16040845455) (lf 16040845455)) (node (lf 16980484269) (lf 6493974572352735019030) (lf 16980484269) (lf 16980484269))) (node (node (lf 1187857) (lf 1117010363385823237) (lf 1187857) (lf 1187857)) (node (lf 12416622757) (lf 9371783757939645825076) (lf 12416622757) (lf 12416622757)) (node (lf 52232641372183) (lf 1022418282294476848) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 990888685379911706) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563942553) (lf 1008923970718318620) (lf 14563942553) (lf 14563942553)) (node (lf 1564735) (lf 1144052856300486714) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675162) (lf 7674485122781442850828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 8191291205416773091360) (lf 3514795) (lf 3514795))) (node (node (lf 2751782949) (lf 16643981366) (lf 2751782949) (lf 2751782949)) (node (lf 598085) (lf 138553095651418) (lf 598085) (lf 598085)) (node (lf 1892579) (lf 7969840193544191967244) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 990899682509619256) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 6711115781) (lf 1384583) (lf 1384583)) (node (lf 7010555477762724118670) (lf 8043744281021662281772) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948557) (lf 1130506870898262042) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 7305658333195195957270) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 15033171996) (lf 11879456909) (lf 11879456909)) (node (lf 66524279119913) (lf 1116991671688265780) (lf 66524279119913) (lf 66524279119913)) (node (lf 8191327264458147414166) (lf 1022439173552586808) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130745) (lf 990906277566218266) (lf 16712130745) (lf 16712130745))) (node (node (lf 33537051025421) (lf 16912252956) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564833) (lf 1144026463994675276) (lf 1564833) (lf 1564833)) (node (lf 1826911) (lf 6789095450437302304780) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 8191210142822503530532) (lf 3211543) (lf 3211543))) (node (node (lf 828759099802173604) (lf 131955086458956) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13758980291) (lf 138554572144740) (lf 13758980291) (lf 13758980291)) (node (lf 7584145509) (lf 6124994650483552600078) (lf 7584145509) (lf 7584145509)) (node (lf 3342673) (lf 8191246184813662093372) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13624254603) (lf 13691314252) (lf 13624254603) (lf 13624254603)) (node (lf 16174686383) (lf 810743594062610478) (lf 16174686383) (lf 16174686383)) (node (lf 5704933395) (lf 1022424878290599968) (lf 5704933395) (lf 5704933395)) (node (lf 2023669) (lf 7305757412386998288406) (lf 2023669) (lf 2023669))) (node (node (lf 14295441555) (lf 138550142418972) (lf 14295441555) (lf 14295441555)) (node (lf 94905178124558541550600218) (lf 119853479051318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103972048137830297449857048) (lf 124809335259198) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16980484285) (lf 990883188224344096) (lf 16980484285) (lf 16980484285))) (node (node (lf 11476983971) (lf 136350985551916) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1080980466318475348) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 6789140486433576091660) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326245) (lf 990896382766727206) (lf 3326245) (lf 3326245))) (node (node (lf 6862972516324592599178) (lf 136353804124246) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 1022408384273760268) (lf 114912724082829) (lf 114912724082829)) (node (lf 909411) (lf 6936714440123032567822) (lf 909411) (lf 909411)) (node (lf 3473755) (lf 990910678565584966) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 155653) (lf 155653)) (node (lf 33538124849165) (lf 131956025983066) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724033677) (lf 1022424876948422668) (lf 114912724033677) (lf 114912724033677)) (node (lf 811051) (lf 7010555459613533536270) (lf 811051) (lf 811051))) (node (node (lf 13624369291) (lf 15033171975) (lf 13624369291) (lf 13624369291)) (node (lf 16174686377) (lf 981880382318624814) (lf 16174686377) (lf 16174686377)) (node (lf 14295916691) (lf 1022435873407041568) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 990896381692985366) (lf 2023651) (lf 2023651))) (node (node (lf 116560313385106) (lf 1144013269854748700) (lf 116560313385106) (lf 116560313385106)) (node (lf 103916399648923) (lf 138553498271798) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904298930391) (lf 1022435875822960708) (lf 136904298930391) (lf 136904298930391)) (node (lf 14093884496544902529086) (lf 7231916398394055458848) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 55528357437477) (lf 102266258800686) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681079912863791333380) (lf 9150666041026793046100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315872) (lf 7674584201973245181964) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326247) (lf 999920074696146982) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3359091) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 16913317990) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966988999) (lf 1022424877082640398) (lf 14966988999) (lf 14966988999)) (node (lf 1663147) (lf 7305793436785970806798) (lf 1663147) (lf 1663147))) (node (node (lf 918828891648401546) (lf 1080958476085460999) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 33538930286629) (lf 1080959575597547566) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564368581) (lf 138003474579492) (lf 14564368581) (lf 14564368581)) (node (lf 7852433461) (lf 990882088310046746) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410071) (lf 1117004865827602460) (lf 3825410071) (lf 3825410071)) (node (lf 12685107381) (lf 8265105217603160948794) (lf 12685107381) (lf 12685107381)) (node (lf 12765696389844702937114) (lf 138003475005528) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2089185) (lf 7969840204539308245024) (lf 2089185) (lf 2089185))) (node (node (lf 88858040197222780681601030) (lf 16912908340) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430036163) (lf 9150621006130030886998) (lf 14430036163) (lf 14430036163)) (node (lf 15101305041) (lf 990888684440387596) (lf 15101305041) (lf 15101305041)) (node (lf 3277113) (lf 8191291214212866113584) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (node (lf 91277957943850287122169870) (lf 1116987273641377836) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978771065127054) (lf 1022435872735952918) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8523735143) (lf 7305631311597431685142) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731789) (lf 1035951068658057312) (lf 2214731789) (lf 2214731789)) (node (lf 34638441930791) (lf 8265105214304626065460) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441748167) (lf 1022431476434206768) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 990893083426488346) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404369013426299748362) (lf 1008926169741606940) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1432213954964701230) (lf 8265105227498765598796) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 123709890977997) (lf 6051207673089068548108) (lf 123709890977997) (lf 123709890977997)) (node (lf 3293449) (lf 7010555471708161441828) (lf 3293449) (lf 3293449))) (node (node (lf 3825541157) (lf 117660227125306) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 1144052858447970394) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 990896381021896716) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 8191327247407931654200) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384601) (lf 136347495137287) (lf 1384601) (lf 1384601)) (node (lf 8781505959233624260750) (lf 8265123224305089069100) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206673) (lf 124809334964250) (lf 15101206673) (lf 15101206673)) (node (lf 16175177937) (lf 6936768487716607623190) (lf 16175177937) (lf 16175177937))) (node (node (lf 1204243) (lf 17046683676) (lf 1204243) (lf 1204243)) (node (lf 11511308765289616048152) (lf 954865381221548086) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1777753) (lf 1130517868296405052) (lf 1777753) (lf 1777753)) (node (lf 16711884985) (lf 6789140497428692369440) (lf 16711884985) (lf 16711884985))) (node (node (lf 53328528777233) (lf 1117024657037197340) (lf 53328528777233) (lf 53328528777233)) (node (lf 1548465) (lf 963886875201421396) (lf 1548465) (lf 1548465)) (node (lf 1576312652513886294) (lf 6125039685380314759180) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3162395) (lf 6789194543922755797030) (lf 3162395) (lf 3162395))) (node (node (lf 3959775267) (lf 119860995244116) (lf 3959775267) (lf 3959775267)) (node (lf 1663115) (lf 9372026979807314968678) (lf 1663115) (lf 1663115)) (node (lf 7584145449) (lf 990874390923231246) (lf 7584145449) (lf 7584145449)) (node (lf 3359063) (lf 8191327249606954909756) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286727) (lf 3424613) (lf 286727) (lf 286727)) (node (lf 97318390292645) (lf 15033204832) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 1022435872064864268) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941731) (lf 6936804512115580141582) (lf 1941731) (lf 1941731))) (node (node (lf 42333143965709) (lf 15436144742) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691421747) (lf 138550142484526) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 1022439171941974048) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 7969885235038023893014) (lf 2056403) (lf 2056403))) (node (node (lf 10256632912558071889926) (lf 16911876124) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015911211163) (lf 138553900974134) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762026649) (lf 1022435875957178438) (lf 136903762026649) (lf 136903762026649)) (node (lf 17114783967) (lf 990888685782564896) (lf 17114783967) (lf 17114783967))) (node (node (lf 88255274414891845003001860) (lf 11677761582) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747322053) (lf 1144052858045317204) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025212113) (lf 6789149493632830849036) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457327) (lf 8191183127821809025072) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597603) (lf 3539315) (lf 1597603) (lf 1597603)) (node (lf 6936768500368374268044) (lf 139654083887216) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730767) (lf 124809334865934) (lf 16040730767) (lf 16040730767)) (node (lf 7584194605) (lf 5903651740395191353366) (lf 7584194605) (lf 7584194605))) (node (node (lf 1215980696489771014) (lf 16911876101) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 101716973740197) (lf 1135039059170557998) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443482325) (lf 1022420480646676518) (lf 16443482325) (lf 16443482325)) (node (lf 16980549845) (lf 7969741122048971030554) (lf 16980549845) (lf 16980549845))) (node (node (lf 5973155865) (lf 116554944118812) (lf 5973155865) (lf 5973155865)) (node (lf 139100906021045) (lf 8855419042361449857082) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610379350219) (lf 138003609256030) (lf 122610379350219) (lf 122610379350219)) (node (lf 2040049) (lf 7969849211738563002400) (lf 2040049) (lf 2040049))) (node (node (lf 127005338427555) (lf 14227767350) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646665) (lf 1135043459901489238) (lf 1646665) (lf 1646665)) (node (lf 123709622460577) (lf 7231952416195958210572) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440955) (lf 7010609525898806263864) (lf 3440955) (lf 3440955)))) (node (node (node (lf 204817) (lf 3539327) (lf 204817) (lf 204817)) (node (lf 105015240155279) (lf 1135009372221947948) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192777) (lf 1130525562327777302) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194287) (lf 8191075027137100775446) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436088337) (lf 136347495727111) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 8265123228703135580212) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 1022420481854636088) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 8191201130125690634266) (lf 16577781975) (lf 16577781975))) (node (node (lf 119857170497674) (lf 1035951066443415580) (lf 119857170497674) (lf 119857170497674)) (node (lf 139650796044462) (lf 1008918473428697164) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709890928845) (lf 7010438364923710062604) (lf 123709890928845) (lf 123709890928845)) (node (lf 3326221) (lf 990893084097576996) (lf 3326221) (lf 3326221))) (node (node (lf 466985) (lf 131953878499386) (lf 466985) (lf 466985)) (node (lf 14564335817) (lf 8855473106447699329120) (lf 14564335817) (lf 14564335817)) (node (lf 131407143297191) (lf 990900779068473356) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 7969849227131725791292) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1138699) (lf 11678048302) (lf 1138699) (lf 1138699)) (node (lf 11216124826914795094032) (lf 1135030262943186988) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353737) (lf 1022408385615937568) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919390896) (lf 990888685111476246) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1269907) (lf 963864884028997660) (lf 1269907) (lf 1269907)) (node (lf 16711622825) (lf 1116994970222805046) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769431) (lf 124809335242812) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007675) (lf 990882088712699936) (lf 1007675) (lf 1007675))) (node (node (lf 10625756950164750401552) (lf 1144050653250650140) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1515681) (lf 981901273710936148) (lf 1515681) (lf 1515681)) (node (lf 17114603743) (lf 7010483400919983849484) (lf 17114603743) (lf 17114603743)) (node (lf 3178785) (lf 7010591501604692099110) (lf 3178785) (lf 3178785))) (node (node (lf 12550774955) (lf 136353669906516) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 1144052860461236344) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121000009) (lf 6493974567954688507918) (lf 8121000009) (lf 8121000009)) (node (lf 3227993) (lf 990906279982137406) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548875) (lf 3309929) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 139653010145376) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 1022399588314824718) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958115) (lf 8191183109130111352846) (lf 1958115) (lf 1958115))) (node (node (lf 81000834017446539126980612) (lf 16643981317) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 9150422825756193669166) (lf 3959873587) (lf 3959873587)) (node (lf 1531287650886656082) (lf 1022418281489170468) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 1728691) (lf 8191291199919214952470) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044238822162438) (lf 1080966172666970140) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224218816401005428890) (lf 1144050653250650166) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8265118743802991411352) (lf 1022435876628267088) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 9408965512754617893054) (lf 7231952427191074488352) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99517413531813) (lf 16912859182) (lf 99517413531813) (lf 99517413531813)) (node (lf 116561924366530) (lf 1008923970986836054) (lf 116561924366530) (lf 116561924366530)) (node (lf 15101321433) (lf 990883186882166796) (lf 15101321433) (lf 15101321433)) (node (lf 3260721) (lf 7674692308155511570480) (lf 3260721) (lf 3260721)))) (node (node (node (lf 565253) (lf 3424633) (lf 565253) (lf 565253)) (node (lf 8707709974640019669132) (lf 783720896786710572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845511) (lf 1022405086409916438) (lf 16040845511) (lf 16040845511)) (node (lf 16175177933) (lf 990876590483390486) (lf 16175177933) (lf 16175177933))) (node (node (lf 11745239183) (lf 1008923970718318597) (lf 11745239183) (lf 11745239183)) (node (lf 12148170917) (lf 1144013269854765108) (lf 12148170917) (lf 12148170917)) (node (lf 52232775721031) (lf 1022435873809694758) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523817079) (lf 7231916395095520575514) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319065) (lf 138552692867100) (lf 1319065) (lf 1319065)) (node (lf 16980091053) (lf 9371954898024021098554) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066907) (lf 6493893502061884063756) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 990899680899006496) (lf 3293443) (lf 3293443))) (node (node (lf 1035923583082487942) (lf 819254) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 598087) (lf 1035947767908565082) (lf 598087) (lf 598087)) (node (lf 1859683) (lf 8191183108030599725068) (lf 1859683) (lf 1859683)) (node (lf 3244349) (lf 8191201146618365050936) (lf 3244349) (lf 3244349)))) (node (node (node (lf 79791760605869320014184452) (lf 117656804573212) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015105904783) (lf 8855392013067104190508) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553901350691461164236816) (lf 1022413882771505178) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2089199) (lf 6494001593950499291158) (lf 2089199) (lf 2089199))) (node (node (lf 11879456911) (lf 12482723868) (lf 11879456911) (lf 11879456911)) (node (lf 1515577) (lf 8855446060660679245876) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 1022435875017654328) (lf 122609976533143) (lf 122609976533143)) (node (lf 8120901689) (lf 8191210137324945391642) (lf 8120901689) (lf 8120901689))) (node (node (lf 981886983751221386) (lf 126450683117596) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564857) (lf 1035940071327170636) (lf 1564857) (lf 1564857)) (node (lf 1135030266232520908) (lf 990874390789013516) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3260687) (lf 7674701308757696561188) (lf 3260687) (lf 3260687))) (node (node (lf 11879653541) (lf 116561923440716) (lf 11879653541) (lf 11879653541)) (node (lf 6107521091) (lf 1117019159478976612) (lf 6107521091) (lf 6107521091)) (node (lf 1071983720075411622) (lf 999920072951316492) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3211601) (lf 7969876248729490063420) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9597722763) (lf 442375) (lf 9597722763) (lf 9597722763)) (node (lf 132503030849709) (lf 9150620983040286703660) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 1022420480244023328) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 990893083158052886) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 1116987273641295900) (lf 12013756563) (lf 12013756563)) (node (lf 34638710399003) (lf 1035945568885194806) (lf 34638710399003) (lf 34638710399003)) (node (lf 103971162662587912732344344) (lf 1022431477373730878) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056379) (lf 6936723457217891975200) (lf 2056379) (lf 2056379))) (node (node (lf 11208532131) (lf 102266124582956) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 8855446078252865290324) (lf 13356277955) (lf 13356277955)) (node (lf 17114587351) (lf 990879888347234316) (lf 17114587351) (lf 17114587351)) (node (lf 3195173) (lf 7674692302657953431590) (lf 3195173) (lf 3195173))) (node (node (lf 11745452171) (lf 123159664394326) (lf 11745452171) (lf 11745452171)) (node (lf 12249124496039062568972) (lf 1022401787203895308) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13282196226605658472488) (lf 7969714093854136991758) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 3359067) (lf 990906280384790596) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 2064484) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 1022408384407977998) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859787) (lf 990895281644470286) (lf 1859787) (lf 1859787))) (node (node (lf 112711552835723) (lf 2064391) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550824099) (lf 8855419035764380090414) (lf 12550824099) (lf 12550824099)) (node (lf 14832804051) (lf 1022425978070679588) (lf 14832804051) (lf 14832804051)) (node (lf 8121131093) (lf 6789122479731647971354) (lf 8121131093) (lf 8121131093))) (node (node (lf 117657945956486) (lf 1008918473160097820) (lf 117657945956486) (lf 117657945956486)) (node (lf 33539064504349) (lf 8855355991966666555450) (lf 33539064504349) (lf 33539064504349)) (node (lf 9150593986187708924056) (lf 1022439175163199568) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2089213) (lf 8191183119025716002848) (lf 2089213) (lf 2089213))) (node (node (lf 98967590576290) (lf 112162266251316) (lf 98967590576290) (lf 98967590576290)) (node (lf 98531217821732469624815622) (lf 1117010363385938006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321377) (lf 7010555458514021908492) (lf 15101321377) (lf 15101321377)) (node (lf 3424567) (lf 990896383437815856) (lf 3424567) (lf 3424567)))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 26941189316623) (lf 8043591158634331406380) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978771065159878) (lf 1022420479572934678) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 15906480301) (lf 6789122477532624715798) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140973581) (lf 1117010364392734806) (lf 1140973581) (lf 1140973581)) (node (lf 16443187381) (lf 8855392017465150701620) (lf 16443187381) (lf 16443187381)) (node (lf 103367511432038939215151174) (lf 1022420481317765168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800663) (lf 6936804518712649908250) (lf 8523800663) (lf 8523800663))) (node (node (lf 14564139161) (lf 117654455762972) (lf 14564139161) (lf 14564139161)) (node (lf 34638576148527) (lf 7896161338824648720460) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029609626) (lf 7969633027961332547596) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 990910676015448096) (lf 3178761) (lf 3178761))) (node (node (lf 3288670247) (lf 2064438) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 1144034160576069722) (lf 5973352521) (lf 5973352521)) (node (lf 1859779) (lf 990895281510252556) (lf 1859779) (lf 1859779)) (node (lf 3178821) (lf 7969930289725995352120) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646727) (lf 6711115783) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715651750) (lf 8265105209906579554348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432081) (lf 1022424877887946778) (lf 14027432081) (lf 14027432081)) (node (lf 7583965233) (lf 7674593214670058078230) (lf 7583965233) (lf 7583965233))) (node (node (lf 14026940557) (lf 819228) (lf 14026940557) (lf 14026940557)) (node (lf 66524279119897) (lf 138550545514548) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798002144061571222) (lf 1022421581634715708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775325369) (lf 990910675612794906) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 33537319477261) (lf 139646433263644) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685090993) (lf 8855473095452583051340) (lf 12685090993) (lf 12685090993)) (node (lf 53332690034775) (lf 7674539165976971395084) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 7674728330355460833316) (lf 3227927) (lf 3227927))) (node (node (lf 1400875) (lf 136353133035596) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 1144046255204073572) (lf 14698520779) (lf 14698520779)) (node (lf 8121016421) (lf 6493929531958414721038) (lf 8121016421) (lf 8121016421)) (node (lf 3375445) (lf 7969930291925018607676) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10403045515) (lf 14228185172) (lf 10403045515) (lf 10403045515)) (node (lf 11879686313) (lf 6862999539014284247086) (lf 11879686313) (lf 11879686313)) (node (lf 6107619411) (lf 1022425977802244128) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 7674692293861860409366) (lf 2007267) (lf 2007267))) (node (node (lf 14295670931) (lf 98959670804508) (lf 14295670931) (lf 14295670931)) (node (lf 94905178115550791936065562) (lf 1080983764853276726) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622509781) (lf 138003474792510) (lf 123709622509781) (lf 123709622509781)) (node (lf 16980353213) (lf 8191102054232423186464) (lf 16980353213) (lf 16980353213))) (node (node (lf 12013854883) (lf 16912842796) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 1117009263874310228) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 6936714439023520940044) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162407) (lf 8191210143922015158310) (lf 3162407) (lf 3162407))) (node (node (lf 1417261) (lf 16913186902) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1022413881831981068) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007727) (lf 6936723447322287325198) (lf 1007727) (lf 1007727)) (node (lf 3490139) (lf 990910679236673616) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 286725) (lf 286725)) (node (lf 90673421184014633310388236) (lf 136354072559706) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960662733) (lf 1022425976460066828) (lf 130306960662733) (lf 130306960662733)) (node (lf 614443) (lf 7674638246268285353998) (lf 614443) (lf 614443))) (node (node (lf 7453250302387237781643) (lf 819205) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686353) (lf 1008901980485500974) (lf 16174686353) (lf 16174686353)) (node (lf 14698602707) (lf 1130522264463933472) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 8191210135125922136086) (lf 2023635) (lf 2023635))) (node (node (lf 14228553874) (lf 102258474139676) (lf 14228553874) (lf 14228553874)) (node (lf 103916399583387) (lf 1144037459110920246) (lf 103916399583387) (lf 103916399583387)) (node (lf 136903762043081) (lf 124809335308356) (lf 136903762043081) (lf 136903762043081)) (node (lf 14093884496544902398014) (lf 7305703374689027883040) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 55528894341157) (lf 116559910174766) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 1135039061720694868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457250336) (lf 7969732107153134878732) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440941) (lf 6936804530807277813808) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3391859) (lf 1597579) (lf 1597579)) (node (lf 130304812884133) (lf 139653412798566) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027382927) (lf 1022425976594284558) (lf 14027382927) (lf 14027382927)) (node (lf 9224444023323630321834) (lf 990906276760911886) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 112161729912970) (lf 138550142418949) (lf 112161729912970) (lf 112161729912970)) (node (lf 93091568025198314593337380) (lf 1144009971320258606) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449557) (lf 1022439172210409508) (lf 16443449557) (lf 16443449557)) (node (lf 16980582645) (lf 6789149501329412243482) (lf 16980582645) (lf 16980582645))) (node (node (lf 5972893719) (lf 138552155930652) (lf 5972893719) (lf 5972893719)) (node (lf 12685107373) (lf 963872581550260282) (lf 12685107373) (lf 12685107373)) (node (lf 12765696388194831515674) (lf 1022439175700070488) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072825) (lf 990895282852429856) (lf 2072825) (lf 2072825))) (node (node (lf 88859811084653856798556166) (lf 139650057355316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503777987) (lf 9150666042126304673878) (lf 15503777987) (lf 15503777987)) (node (lf 123709890896033) (lf 8191147079233580695564) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309881) (lf 990910677089189936) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (node (lf 97318524510375) (lf 1144008871808253996) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071978770662473870) (lf 124809334931478) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8523735087) (lf 7674566193072293806102) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473613) (lf 1080987063388209159) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930775) (lf 8855401024664405458996) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881991) (lf 1022435874480783408) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130775) (lf 7674692296060883664922) (lf 16712130775) (lf 16712130775))) (node (node (lf 120409073868947) (lf 1080983764853276700) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325103) (lf 8486466156383682871372) (lf 12819325103) (lf 12819325103)) (node (lf 121510733455565) (lf 6124994649384040972300) (lf 121510733455565) (lf 121510733455565)) (node (lf 3326217) (lf 990888686051000356) (lf 3326217) (lf 3326217))) (node (node (lf 335909) (lf 119859250413626) (lf 335909) (lf 335909)) (node (lf 14564270279) (lf 1035951066443448416) (lf 14564270279) (lf 14564270279)) (node (lf 6912794663) (lf 8191210129628363997196) (lf 6912794663) (lf 6912794663)) (node (lf 3211591) (lf 999920075904106552) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646745) (lf 136348502523932) (lf 1646745) (lf 1646745)) (node (lf 1450033) (lf 1135026964408254508) (lf 1450033) (lf 1450033)) (node (lf 16174948497) (lf 138003474497562) (lf 16174948497) (lf 16174948497)) (node (lf 16175177905) (lf 7231916392896497319958) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812127763) (lf 810742494416699420) (lf 1812127763) (lf 1812127763)) (node (lf 12416622761) (lf 981886979388424246) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348821) (lf 972880880249536572) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531563521802424) (lf 6936714450018637217824) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1297054836503805968) (lf 138554572144668) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1548449) (lf 8486466160781729382484) (lf 1548449) (lf 1548449)) (node (lf 123710025195735) (lf 6493974566855176880140) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195163) (lf 6936768496512700645414) (lf 3195163) (lf 3195163))) (node (node (lf 3959775243) (lf 123159530176596) (lf 3959775243) (lf 3959775243)) (node (lf 14698504387) (lf 9372063008604333998182) (lf 14698504387) (lf 14698504387)) (node (lf 8121098341) (lf 8191029986742780477454) (lf 8121098341) (lf 8121098341)) (node (lf 3408215) (lf 999920076172542012) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548871) (lf 3457381) (lf 548871) (lf 548871)) (node (lf 103915728511147) (lf 131956428636256) (lf 103915728511147) (lf 103915728511147)) (node (lf 130305886822541) (lf 124809334849548) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056429) (lf 7010591488410552565774) (lf 2056429) (lf 2056429))) (node (node (lf 42334217805837) (lf 16107044869) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959857203) (lf 7822257252446690033710) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 1130525562998865952) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 990900779739562006) (lf 2056371) (lf 2056371))) (node (node (lf 10256777027746147745798) (lf 139646432886812) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224227824150620029098) (lf 1117024657037197366) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136904298930377) (lf 124809335324742) (lf 136904298930377) (lf 136904298930377)) (node (lf 17114718431) (lf 8191147090228696973344) (lf 17114718431) (lf 17114718431))) (node (node (lf 88255274414894044227608580) (lf 126455514972206) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 954875284611965122) (lf 981902373222563926) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 15101321437) (lf 6936723446222775697420) (lf 15101321437) (lf 15101321437)) (node (lf 3178801) (lf 7010609521500759752752) (lf 3178801) (lf 3178801)))) (node (node (node (lf 873787397950750854) (lf 3252619) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 8707709976289488486564) (lf 16913465464) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966939847) (lf 138003474399246) (lf 14966939847) (lf 14966939847)) (node (lf 7315693645) (lf 6125012669280108625942) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961448974183116652550) (lf 112156897542151) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12416622771) (lf 9372062977818008420398) (lf 12416622771) (lf 12416622771)) (node (lf 16443416773) (lf 1022424878693253158) (lf 16443416773) (lf 16443416773)) (node (lf 16980549813) (lf 990883187821690906) (lf 16980549813) (lf 16980549813))) (node (node (lf 1253527) (lf 1035944469373550620) (lf 1253527) (lf 1253527)) (node (lf 139100906021037) (lf 1008908577824047162) (lf 139100906021037) (lf 139100906021037)) (node (lf 122610379350171) (lf 5903597691702104670220) (lf 122610379350171) (lf 122610379350171)) (node (lf 2040033) (lf 990896382364074016) (lf 2040033) (lf 2040033))) (node (node (lf 783718705347707014) (lf 14362001462) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4899528773) (lf 1144052858179534934) (lf 4899528773) (lf 4899528773)) (node (lf 15101272225) (lf 7674674273965792755724) (lf 15101272225) (lf 15101272225)) (node (lf 3473723) (lf 7674692312553558081592) (lf 3473723) (lf 3473723)))) (node (node (node (lf 335889) (lf 229381) (lf 335889) (lf 335889)) (node (lf 131403519221903) (lf 8265060173910305767468) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396644407632368042000) (lf 1022405086678351898) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718439) (lf 6125057705276382412822) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436219409) (lf 138555109081093) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407855654) (lf 8855419039062914973748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 1022424879901212728) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050661371723990) (lf 7674701303260138422298) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 119859250946194) (lf 1117015860944044060) (lf 119859250946194) (lf 119859250946194)) (node (lf 1564861) (lf 8486511192379956658252) (lf 1564861) (lf 1564861)) (node (lf 139103053717709) (lf 7231799293808627335180) (lf 139103053717709) (lf 139103053717709)) (node (lf 3162383) (lf 7010609514903689986084) (lf 3162383) (lf 3162383))) (node (node (lf 11342766245) (lf 136351925076026) (lf 11342766245) (lf 11342766245)) (node (lf 972891882211819716) (lf 1135033564967780448) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 135805189808295) (lf 990906276626694156) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342663) (lf 990896384243122236) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1006739467) (lf 12080021511) (lf 1006739467) (lf 1006739467)) (node (lf 11216124826914660876304) (lf 9371954890327439704108) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353681) (lf 1022413883174158368) (lf 132506252353681) (lf 132506252353681)) (node (lf 974947) (lf 8191147084731138834454) (lf 974947) (lf 974947))) (node (node (lf 1466515) (lf 1008900880973791260) (lf 1466515) (lf 1466515)) (node (lf 16711622809) (lf 138550947823670) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769429) (lf 138003474776124) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072827) (lf 8191093047033168429088) (lf 2072827) (lf 2072827))) (node (node (lf 123156108083344) (lf 139654889193500) (lf 123156108083344) (lf 123156108083344)) (node (lf 1450145) (lf 8855419056655101018196) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 7305631306099873546252) (lf 14967070935) (lf 14967070935)) (node (lf 3211553) (lf 990893084231794726) (lf 3211553) (lf 3211553))) (node (node (lf 11611234443) (lf 16913170516) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386436) (lf 138003205611608) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8120999977) (lf 6789122473134578204686) (lf 8120999977) (lf 8120999977)) (node (lf 3277145) (lf 990910678028714046) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286739) (lf 3391851) (lf 286739) (lf 286739)) (node (lf 103915460059277) (lf 15435874404) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 1022401787338113038) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056431) (lf 7010609502809062080526) (lf 2056431) (lf 2056431))) (node (node (lf 81000834017453136398098436) (lf 16643981319) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12550840499) (lf 1135009372356165678) (lf 12550840499) (lf 12550840499)) (node (lf 1531287650685304900) (lf 1022420480512458788) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 9224480056518695862450) (lf 990910675344359446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118207768879251) (lf 1116994970222805020) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227823600260169882) (lf 139654889193526) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9150593986187843240088) (lf 1130522267685158992) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 17114833145) (lf 7674674284960909033504) (lf 17114833145) (lf 17114833145))) (node (node (lf 810742502202319010) (lf 139649654702126) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1630279) (lf 1135030265761759318) (lf 1630279) (lf 1630279)) (node (lf 123710025179297) (lf 8191102043237306908684) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309873) (lf 7969840213335401267248) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 9371729710346070769708) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966907023) (lf 1022408384944848918) (lf 14966907023) (lf 14966907023)) (node (lf 16175177901) (lf 6051252714582900473878) (lf 16175177901) (lf 16175177901))) (node (node (lf 11745222795) (lf 117656804687958) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447589) (lf 8855274923874838855732) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775720983) (lf 124809335062566) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 7674638252865355120666) (lf 8121147479) (lf 8121147479))) (node (node (lf 1515673) (lf 1144030862041055260) (lf 1515673) (lf 1515673)) (node (lf 139100905971885) (lf 1135039059975864378) (lf 139100905971885) (lf 139100905971885)) (node (lf 122610245001371) (lf 6936615359831718608908) (lf 122610245001371) (lf 122610245001371)) (node (lf 3416479) (lf 990900780410650656) (lf 3416479) (lf 3416479))) (node (node (lf 1035923583015338118) (lf 15435874358) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416069) (lf 1080983764853358682) (lf 5436416069) (lf 5436416069)) (node (lf 827491) (lf 7010609501709550452748) (lf 827491) (lf 827491)) (node (lf 3309887) (lf 990896383974686776) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1187975) (lf 123151744991239) (lf 1187975) (lf 1187975)) (node (lf 105015105872015) (lf 9150539918246993887276) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 1022418280818081818) (lf 14027432137) (lf 14027432137)) (node (lf 17114718383) (lf 6936723451720333836310) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940559) (lf 14227767324) (lf 14026940559) (lf 14026940559)) (node (lf 31339772813353) (lf 1135030263480057908) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804653068439) (lf 124809335210040) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543863466033208) (lf 990899680496353306) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 18143888236557) (lf 131948912345116) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819243169) (lf 1080976068271964236) (lf 12819243169) (lf 12819243169)) (node (lf 1135028616763703500) (lf 8191029985643268849676) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3293455) (lf 7969849213937586257956) (lf 3293455) (lf 3293455))) (node (node (lf 12416524453) (lf 117661435084876) (lf 12416524453) (lf 12416524453)) (node (lf 6107521035) (lf 138553900974180) (lf 6107521035) (lf 6107521035)) (node (lf 1108012517094375590) (lf 5682272792713718054926) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244369) (lf 7969885255928744820796) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10403029131) (lf 1105974) (lf 10403029131) (lf 10403029131)) (node (lf 11879702697) (lf 1135039059036340268) (lf 11879702697) (lf 11879702697)) (node (lf 6107603027) (lf 1130506871300915232) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 8191183113528157863958) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 138550008184860) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 1117010363385823286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048106303450790821912) (lf 972881979761164350) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980549869) (lf 7010510433512864399392) (lf 16980549869) (lf 16980549869))) (node (node (lf 11476967587) (lf 11543543852) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1135030265627541588) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621479638) (lf 8191075021639542636556) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227941) (lf 7969840207837843128358) (lf 3227941) (lf 3227941))) (node (node (lf 12550758563) (lf 14362116182) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531337228) (lf 1022405085738827788) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13282196226605524254760) (lf 990879888481452046) (lf 13282196226605524254760) (lf 13282196226605524254760)) (node (lf 3391835) (lf 8191327254005001420868) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 103915728511117) (lf 17046683748) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027415751) (lf 1022413881966198798) (lf 14027415751) (lf 14027415751)) (node (lf 1859755) (lf 8191201123528620867598) (lf 1859755) (lf 1859755))) (node (node (lf 112711552868493) (lf 2064519) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550824083) (lf 9150566940944269787182) (lf 12550824083) (lf 12550824083)) (node (lf 14295916741) (lf 1022431475628900388) (lf 14295916741) (lf 14295916741)) (node (lf 8121131061) (lf 7674566195271317061658) (lf 8121131061) (lf 8121131061))) (node (node (lf 117657878806662) (lf 112156897542172) (lf 117657878806662) (lf 117657878806662)) (node (lf 33539064438813) (lf 954865382295502906) (lf 33539064438813) (lf 33539064438813)) (node (lf 1794139) (lf 1130525566220091472) (lf 1794139) (lf 1794139)) (node (lf 17114800369) (lf 7010609512704666730528) (lf 17114800369) (lf 17114800369))) (node (node (lf 98967590600869) (lf 12080414772) (lf 98967590600869) (lf 98967590600869)) (node (lf 12027736550504451858438) (lf 138552827215958) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 123709890961617) (lf 7231916387398939181068) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178809) (lf 7305793455477668479024) (lf 3178809) (lf 3178809)))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 34637904994319) (lf 8855247897879028072492) (lf 34637904994319) (lf 34637904994319)) (node (lf 999913480043151502) (lf 1022424877619511318) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1135039063399170220) (lf 6936696430122569564182) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 2214731791) (lf 1080983764853276677) (lf 2214731791) (lf 2214731791)) (node (lf 12685058213) (lf 9150539922645040398388) (lf 12685058213) (lf 12685058213)) (node (lf 103367511432038939215151126) (lf 1130506872374657072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800631) (lf 7010591495007622332442) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 1117010363385823260) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 954875277900152908) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224362949183415074970) (lf 8190993956846249820172) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211529) (lf 999920074293493792) (lf 3211529) (lf 3211529))) (node (node (lf 3825541159) (lf 17046683702) (lf 3825541159) (lf 3825541159)) (node (lf 663625) (lf 1135033564565127258) (lf 663625) (lf 663625)) (node (lf 1859747) (lf 8191201122429109239820) (lf 1859747) (lf 1859747)) (node (lf 3195205) (lf 990906279579484216) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253521) (lf 9060515868) (lf 1253521) (lf 1253521)) (node (lf 8781442908838841073806) (lf 9150548925446248644652) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206729) (lf 1022425977399590938) (lf 15101206729) (lf 15101206729)) (node (lf 13577312605488510795824) (lf 7969741119849947774998) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879587985) (lf 16107044892) (lf 11879587985) (lf 11879587985)) (node (lf 11511025036863824265240) (lf 1144013269855141940) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076770979996205891734) (lf 1022424880169648188) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114393) (lf 999920073890840602) (lf 16712114393) (lf 16712114393))) (node (node (lf 1279055281669775386) (lf 1080990361923141660) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 12685090977) (lf 9150621000632472748108) (lf 12685090977) (lf 12685090977)) (node (lf 69825498701915) (lf 7969687071156861091852) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 7969876235535350530084) (lf 3277079) (lf 3277079))) (node (node (lf 3154485291) (lf 16913104972) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1144050653250650212) (lf 13758980235) (lf 13758980235)) (node (lf 6913040425) (lf 6936651389728249266190) (lf 6913040425) (lf 6913040425)) (node (lf 3391829) (lf 990906279847919676) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11476787339) (lf 14362402902) (lf 11476787339) (lf 11476787339)) (node (lf 132503030833321) (lf 1135006073821233198) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430150867) (lf 1022431475360464928) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 7969840199041750106134) (lf 2007251) (lf 2007251))) (node (node (lf 14295670937) (lf 98962757812252) (lf 14295670937) (lf 14295670937)) (node (lf 94905178124557991190806554) (lf 1117012562409111606) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441764553) (lf 1022439173955239998) (lf 119311441764553) (lf 119311441764553)) (node (lf 9335178535360133824700) (lf 6789194540624220913696) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12013887651) (lf 139649520484396) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 8855473099850629562452) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 7010501415318493364236) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 990906278371524646) (lf 3227943) (lf 3227943))) (node (node (lf 33538393350181) (lf 139652339056726) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793849485) (lf 1022418279878557708) (lf 121509793849485) (lf 121509793849485)) (node (lf 909387) (lf 990883187016384526) (lf 909387) (lf 909387)) (node (lf 3539291) (lf 999920077514719312) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 548869) (lf 548869)) (node (lf 90673421238059478307651596) (lf 16913219674) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 1022431474018287628) (lf 121510062301325) (lf 121510062301325)) (node (lf 109412288176133264657432618) (lf 7969786151448175050766) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1155085) (lf 1106020) (lf 1155085) (lf 1155085)) (node (lf 8855234388183685070992) (lf 1080959575597170734) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134467) (lf 124809335013408) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 990899680227917846) (lf 2023603) (lf 2023603))) (node (node (lf 14228553880) (lf 112155286749212) (lf 14228553880) (lf 14228553880)) (node (lf 105015911276715) (lf 136347495727158) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762043033) (lf 1022439174357893188) (lf 136903762043033) (lf 136903762043033)) (node (lf 14093884496544365527102) (lf 7674638256163890004000) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88253503491431971867082756) (lf 119858445107246) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943860034904068) (lf 9372026969911710318676) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1585320401054597152) (lf 990882087370522636) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457325) (lf 7010591507102250238000) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 136355548954736) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845521) (lf 1022431474152505358) (lf 16040845521) (lf 16040845521)) (node (lf 7584194661) (lf 990910674807488526) (lf 7584194661) (lf 7584194661))) (node (node (lf 112161729937549) (lf 138550143148078) (lf 112161729937549) (lf 112161729937549)) (node (lf 11363716799950966136882) (lf 8855473078959908634670) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134705007206597) (lf 1022413883576811558) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114389) (lf 6936723453919357091866) (lf 16712114389) (lf 16712114389))) (node (node (lf 3825475609) (lf 1144026463994478620) (lf 3825475609) (lf 3825475609)) (node (lf 16980091067) (lf 8265123232001670463546) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825607806998102042) (lf 1130525566756962392) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072817) (lf 8191201133424225517600) (lf 2072817) (lf 2072817))) (node (node (lf 88859811120682653817520134) (lf 12482723894) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503909063) (lf 1135039061854912598) (lf 15503909063) (lf 15503909063)) (node (lf 15101304993) (lf 6936804511016068513804) (lf 15101304993) (lf 15101304993)) (node (lf 3326265) (lf 8191327243009885143088) (lf 3326265) (lf 3326265)))) (node (node (node (lf 139271) (lf 3473791) (lf 139271) (lf 139271)) (node (lf 97318524510351) (lf 7822257251347178405932) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 138003474464790) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 7969714098252183502870) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957261) (lf 126452897726564) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 1135024765921837108) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653084887) (lf 124809335144496) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783975) (lf 7969840201240773361690) (lf 17114783975) (lf 17114783975))) (node (node (lf 120409073868939) (lf 1144034160575987740) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325179) (lf 9150548943038434689100) (lf 17114325179) (lf 17114325179)) (node (lf 139103053766869) (lf 6493929530858903093260) (lf 139103053766869) (lf 139103053766869)) (node (lf 3195149) (lf 8191147092427720228900) (lf 3195149) (lf 3195149))) (node (node (lf 3825606697) (lf 123157785346106) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 1080987063388242016) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563297027211302) (lf 7674728317161321299980) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227975) (lf 7231979464182001549372) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646761) (lf 11543830572) (lf 1646761) (lf 1646761)) (node (lf 62125695688749) (lf 9371927868729675431980) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579145) (lf 1022439171539320858) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057660081) (lf 7674638250666331865110) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5570224147) (lf 94561624227868) (lf 5570224147) (lf 5570224147)) (node (lf 12416622745) (lf 1008908577555300406) (lf 12416622745) (lf 12416622745)) (node (lf 66526426882133) (lf 1022435875286089788) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040507) (lf 7010501426313609642016) (lf 1040507) (lf 1040507))) (node (node (lf 10625756950164750401552) (lf 1144046255204073500) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12416589985) (lf 9150548947436481200212) (lf 12416589985) (lf 12416589985)) (node (lf 15101321435) (lf 6789122472035066576908) (lf 15101321435) (lf 15101321435)) (node (lf 3391773) (lf 990888686185218086) (lf 3391773) (lf 3391773))) (node (node (lf 11745468587) (lf 14227898452) (lf 11745468587) (lf 11745468587)) (node (lf 14698504331) (lf 1144052859253276774) (lf 14698504331) (lf 14698504331)) (node (lf 7584129097) (lf 6051252710184853962766) (lf 7584129097) (lf 7584129097)) (node (lf 3424599) (lf 7674728344649111994430) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3457383) (lf 155659) (lf 155659)) (node (lf 97318390292621) (lf 136354475212896) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 138003474382860) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941707) (lf 7969822180245194080270) (lf 1941707) (lf 1941707))) (node (node (lf 80999653353768227677749252) (lf 16107044871) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557187619) (lf 8043618181331607306286) (lf 3557187619) (lf 3557187619)) (node (lf 1744981) (lf 1022408385884373028) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 8191246163922941165590) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546404981246148614) (lf 918836583665713180) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224227824150620029082) (lf 1144046255204073526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904298930329) (lf 1022439174492110918) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114587327) (lf 6936804522011184791584) (lf 17114587327) (lf 17114587327))) (node (node (lf 99517145063587) (lf 131953073193006) (lf 99517145063587) (lf 99517145063587)) (node (lf 112163609419970) (lf 8855419057754612645974) (lf 112163609419970) (lf 112163609419970)) (node (lf 123710025212065) (lf 7010510422517748121612) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211569) (lf 7231970450385677025328) (lf 3211569) (lf 3211569)))) (node (node (node (lf 106501) (lf 3375481) (lf 106501) (lf 106501)) (node (lf 8707655931444491223180) (lf 139654620758136) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13624729743) (lf 1022439170734014478) (lf 13624729743) (lf 13624729743)) (node (lf 7315497005) (lf 7010456384819777716246) (lf 7315497005) (lf 7315497005))) (node (node (lf 1215997189231337478) (lf 1080976068271767559) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 103915996995749) (lf 1144052855495180334) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406084) (lf 1022425978204897318) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443416757) (lf 6789194537325686030362) (lf 16443416757) (lf 16443416757))) (node (node (lf 10805780631) (lf 1080980466318344220) (lf 10805780631) (lf 10805780631)) (node (lf 12685058221) (lf 8855446063959214129210) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439131) (lf 6051171644292049518604) (lf 121510733439131) (lf 121510733439131)) (node (lf 1974497) (lf 8191210140623480274976) (lf 1974497) (lf 1974497))) (node (node (lf 8486285992611741450374) (lf 14630469686) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 1008926170010091610) (lf 5436416071) (lf 5436416071)) (node (lf 15101206689) (lf 7969822179145682452492) (lf 15101206689) (lf 15101206689)) (node (lf 3506491) (lf 7969840217733447778360) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598033) (lf 1105948) (lf 598033) (lf 598033)) (node (lf 105015105904807) (lf 7896161321232462676012) (lf 105015105904807) (lf 105015105904807)) (node (lf 12396716465226405969936) (lf 1022407285701640218) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1958119) (lf 990882088041611286) (lf 1958119) (lf 1958119))) (node (node (lf 9731956877) (lf 11677319196) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 1135026964945125428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631495) (lf 1022425979412856888) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 7969849208440028119066) (lf 2039929) (lf 2039929))) (node (node (lf 119859250946186) (lf 138553498271772) (lf 119859250946186) (lf 119859250946186)) (node (lf 12819308721) (lf 8855446073854818779212) (lf 12819308721) (lf 12819308721)) (node (lf 1008927827197329612) (lf 7674521151578461880332) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3211535) (lf 7674692301558441803812) (lf 3211535) (lf 3211535))) (node (node (lf 11879653543) (lf 16912957498) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 9372026976508780085344) (lf 1663051) (lf 1663051)) (node (lf 1108016365720846534) (lf 8191291194421656813580) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3440973) (lf 8191210156016643063868) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1812045835) (lf 12080701492) (lf 1812045835) (lf 1812045835)) (node (lf 97318524526761) (lf 1144008871808630828) (lf 97318524526761) (lf 97318524526761)) (node (lf 8855446076609772716176) (lf 1130500274231050272) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974931) (lf 6936804516513626652694) (lf 974931) (lf 974931))) (node (node (lf 1728659) (lf 1035922479140667420) (lf 1728659) (lf 1728659)) (node (lf 1116994424494424216) (lf 1080980466318344246) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526963769417) (lf 1022439173821022268) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089211) (lf 6494001599448057430048) (lf 2089211) (lf 2089211))) (node (node (lf 1335331) (lf 98967589650476) (lf 1335331) (lf 1335331)) (node (lf 855787295642878112) (lf 1008922871475208276) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 140202699612375) (lf 7674566187574735667212) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244321) (lf 8191183122324250886182) (lf 3244321) (lf 3244321))) (node (node (lf 11745452195) (lf 139652204838996) (lf 11745452195) (lf 11745452195)) (node (lf 12248998395249496195084) (lf 1022395190134030348) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8121098313) (lf 7231844330904412749838) (lf 8121098313) (lf 8121098313)) (node (lf 3293529) (lf 999920076306759742) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 548883) (lf 3457387) (lf 548883) (lf 548883)) (node (lf 103915728511141) (lf 16107044964) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 1022405085873045518) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958091) (lf 7674692289463813898254) (lf 1958091) (lf 1958091))) (node (node (lf 95117487743115) (lf 16644104312) (lf 95117487743115) (lf 95117487743115)) (node (lf 12148170915) (lf 8855401021365870575662) (lf 12148170915) (lf 12148170915)) (node (lf 1531287650886656068) (lf 1022421580024102948) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 2007157) (lf 999920073622405142) (lf 2007157) (lf 2007157))) (node (node (lf 83573018345606) (lf 138550947823644) (lf 83573018345606) (lf 83573018345606)) (node (lf 1548349) (lf 8265060181606887161914) (lf 1548349) (lf 1548349)) (node (lf 9150562459341049888920) (lf 124809335406672) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 17114833137) (lf 7969822190140798730272) (lf 17114833137) (lf 17114833137))) (node (node (lf 94569275629730) (lf 12080037940) (lf 94569275629730) (lf 94569275629730)) (node (lf 12027664485213765386246) (lf 1035945568885309526) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15101321425) (lf 6789194529629104635916) (lf 15101321425) (lf 15101321425)) (node (lf 3326257) (lf 990895283926171696) (lf 3326257) (lf 3326257)))) (node (node (node (lf 122887) (lf 3506553) (lf 122887) (lf 122887)) (node (lf 1433647) (lf 7822230229749414133804) (lf 1433647) (lf 1433647)) (node (lf 16040648847) (lf 1022413882503069718) (lf 16040648847) (lf 16040648847)) (node (lf 16980484301) (lf 6125039690877872898070) (lf 16980484301) (lf 16980484301))) (node (node (lf 783705509597364358) (lf 1035945571099918422) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12685090997) (lf 1135009372758818868) (lf 12685090997) (lf 12685090997)) (node (lf 48934106488855) (lf 1022439172344627238) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 7969786158045244817434) (lf 8121147447) (lf 8121147447))) (node (node (lf 1777817) (lf 981902372551442460) (lf 1777817) (lf 1777817)) (node (lf 1135011022429913260) (lf 9372062984415078187066) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9224371956933029675210) (lf 7010402336126691033100) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3449251) (lf 990906277968871456) (lf 3449251) (lf 3449251))) (node (node (lf 1384489) (lf 16107044918) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 1117012562409193562) (lf 5973286981) (lf 5973286981)) (node (lf 843875) (lf 7674692288364302270476) (lf 843875) (lf 843875)) (node (lf 3350935) (lf 8191210153817619808312) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253511) (lf 123154362794012) (lf 1253511) (lf 1253511)) (node (lf 131403384938639) (lf 1135023665873322028) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206733) (lf 1022420479841370138) (lf 15101206733) (lf 15101206733)) (node (lf 1958063) (lf 7231871356900223533078) (lf 1958063) (lf 1958063))) (node (node (lf 10805715085) (lf 14362001436) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136309) (lf 9371954894725486215220) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061571270) (lf 138003474743352) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130777) (lf 990900780007997466) (lf 16712130777) (lf 16712130777))) (node (node (lf 33537319477275) (lf 136347495727132) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564849) (lf 1117004865827799116) (lf 1564849) (lf 1564849)) (node (lf 1135030266232471756) (lf 6493947545257412608012) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3162391) (lf 990896382632509476) (lf 3162391) (lf 3162391))) (node (node (lf 12416589993) (lf 13691027532) (lf 12416589993) (lf 12416589993)) (node (lf 1679563) (lf 1144040757645852772) (lf 1679563) (lf 1679563)) (node (lf 9076870067985174806694) (lf 5903633721598635327502) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260753) (lf 990900782289698876) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11476770955) (lf 12483354682) (lf 11476770955) (lf 11476770955)) (node (lf 11879702673) (lf 9372026947921477763116) (lf 11879702673) (lf 11879702673)) (node (lf 5704933443) (lf 1022421579755667488) (lf 5704933443) (lf 5704933443)) (node (lf 111830139851395718072385586) (lf 7010609507207108591638) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12147957907) (lf 1035923578652311580) (lf 12147957907) (lf 12147957907)) (node (lf 94905178124558541550665754) (lf 138552827101238) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103972048137830297584074776) (lf 1022435875420307518) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980484317) (lf 7969741125347505913888) (lf 16980484317) (lf 16980484317))) (node (node (lf 12013838499) (lf 131952938975276) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1035944469373681748) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 6493992581253686394892) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 990895283255083046) (lf 3309861) (lf 3309861))) (node (node (lf 12550758539) (lf 131955757547606) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301387) (lf 1022407284762116108) (lf 121510062301387) (lf 121510062301387)) (node (lf 893003) (lf 8191075022739054264334) (lf 893003) (lf 893003)) (node (lf 3440987) (lf 990906280519008326) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 130304812916909) (lf 131956831289446) (lf 130304812916909) (lf 130304812916909)) (node (lf 14966989003) (lf 1022418280012775438) (lf 14966989003) (lf 14966989003)) (node (lf 2056395) (lf 7969849201842958352398) (lf 2056395) (lf 2056395))) (node (node (lf 94567664820362) (lf 17046757502) (lf 94567664820362) (lf 94567664820362)) (node (lf 837768498751226002) (lf 1135030263077404718) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 121510599237829) (lf 1022435873675477028) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852564565) (lf 7969714100451206758426) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253401) (lf 1035940071326973980) (lf 1253401) (lf 1253401)) (node (lf 33538661785629) (lf 8855392020763685584954) (lf 33538661785629) (lf 33538661785629)) (node (lf 12765696389844703002698) (lf 120960775381080) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2089209) (lf 7231970441589584003104) (lf 2089209) (lf 2089209))) (node (node (lf 1368103) (lf 131953475846196) (lf 1368103) (lf 1368103)) (node (lf 14430052551) (lf 1144031961552814166) (lf 14430052551) (lf 14430052551)) (node (lf 15101305049) (lf 7674638245168773726220) (lf 15101305049) (lf 15101305049)) (node (lf 3211577) (lf 7969930285327948841008) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1171591) (lf 3359103) (lf 1171591) (lf 1171591)) (node (lf 34637770711055) (lf 1135006073687015468) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071971074081079438) (lf 1022425977131155478) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8523751535) (lf 7010483406417541988374) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473615) (lf 1080983764853276679) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759972) (lf 1135023666410192948) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511405016791359471638) (lf 1022424879364341808) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986667575) (lf 7674674281662374150170) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738724379) (lf 138552827101212) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705583) (lf 8486457149184428113996) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956382669815962) (lf 5682272791614206427148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227913) (lf 6789194542823244169252) (lf 3227913) (lf 3227913))) (node (node (lf 335911) (lf 112162668904506) (lf 335911) (lf 335911)) (node (lf 729161) (lf 1135039062123348058) (lf 729161) (lf 729161)) (node (lf 6778560549) (lf 7674701295563557027852) (lf 6778560549) (lf 6778560549)) (node (lf 3227973) (lf 8191291218610912624696) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384593) (lf 126452897726492) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651726) (lf 1135024765384966188) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948553) (lf 1022431474957811738) (lf 16174948553) (lf 16174948553)) (node (lf 16175194321) (lf 990883187553255446) (lf 16175194321) (lf 16175194321))) (node (node (lf 14027071633) (lf 16643981340) (lf 14027071633) (lf 14027071633)) (node (lf 94300641405253634983526424) (lf 1135039059573211188) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9076798002144061472918) (lf 1022425979681292348) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114361) (lf 6125057710773940551712) (lf 16712114361) (lf 16712114361))) (node (node (lf 1279055281468424204) (lf 1117019159478976540) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1548473) (lf 9150666036628746534988) (lf 1548473) (lf 1548473)) (node (lf 69825498701911) (lf 990876589812301836) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 990899681167441956) (lf 3293463) (lf 3293463))) (node (node (lf 3959791659) (lf 139651667968076) (lf 3959791659) (lf 3959791659)) (node (lf 1663171) (lf 139654889193572) (lf 1663171) (lf 1663171)) (node (lf 8121098343) (lf 7305586271203111387150) (lf 8121098343) (lf 8121098343)) (node (lf 3424597) (lf 8191291220809935880252) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13624270987) (lf 14630838362) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 9371756733043346669614) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 1130517866417356832) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 990895282181341206) (lf 2007219) (lf 2007219))) (node (node (lf 12080840850) (lf 1080962874132037660) (lf 12080840850) (lf 12080840850)) (node (lf 105016045559963) (lf 123152013983798) (lf 105016045559963) (lf 105016045559963)) (node (lf 136903762043093) (lf 1022425980218163268) (lf 136903762043093) (lf 136903762043093)) (node (lf 2089087) (lf 6936768493214165762080) (lf 2089087) (lf 2089087))) (node (node (lf 8338730055520019054755) (lf 98967723868206) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 9150621005030519259220) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332287299617) (lf 7231862344203410636812) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260711) (lf 8191291208715307974694) (lf 3260711) (lf 3260711))) (node (node (lf 26941055082509) (lf 123159932829786) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 1022420478901846028) (lf 121510062301381) (lf 121510062301381)) (node (lf 909355) (lf 6789194530728616263694) (lf 909355) (lf 909355)) (node (lf 3277151) (lf 999920078051590232) (lf 3277151) (lf 3277151)))))))
set_option maxRecDepth 524288 in
private def p31651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40762a4901c82ff16f40bf437b8b760dea2ebc5b90bad04660208118823b010408e411b8082046a05bc03f016d045e02081168bab16e42ea45d38b72174a2e8c5b90ba1173e2dc85ce861b1bcc186430f8de60c3a188c6f306210c4e37983128dfb1bb437e50d18de24342870c6f121c1429602190a4a29f0ebc893514d816e01f48a5c07f0c494526296814ca28f0ea42dd83790d29122630e81f703ea1a54243c487091200b28a2c61d0c36021484a51439eca3e141638e629faf3f5c2e28f76a28300fc021825ca27f28442ae8a06a27b1b1432490e98b7243a289dc04509b144e62de861d033208ba89bc6450c862aa2287cf330b7e3baa286c50d0a1d44d632483d7088144ce353847f0d2944c600d801d029544863d887b9224144be14082348f0f207c3c3500d83c240327e3c5bf1f8d44b62b087008987130c34a5121909642aa80ad0150ced025602991210129203632385d08e9b207c40640ab806e20e43a680aaa25700dc055512988a205a43eb88190ee11cfe416873f00a5449e2289105a20a014a892c7e90eaf20e43ab450f8a1e01a2412c83d104a19da891c167222f445c3ad5121a2221cf288fc76f02d541e63ca88010ea91d1e83c874688db11b40344a8b95da2a2c58a479b906a1e6a88ec6a1104f20d441386768fd720b43f5511b8ed6446641c874ca22f20b43b7511586762c52889c7d3222320ec3a3510f867a2a2e19f8a8aa21b037c034510b8fb6124a884c4f90e83014c3a087eca20b441439f4453877604a42bf84f908a6441e3f59105905a1f52881c7510eeb20b43ba510181aa01a209dc13b00d1053e27f8550829b053c010814ca1ff0a141418068a1fb09cc87dc64b04bd43e60e08186a1ef438429e8625091a122c87ac1ed03d200b2879c37906e612ba878c29d05364272877c6eb067a201a3f3c8350fcd400623f9000a1db038403450eb8f721ec2407c81f101d421e375833d210d43a61d385cea1cf11ec2ad851ea1cb425431250e38d72190c38050e18c361a3c29e50df87c2189286ec67f0536436e25790d9871200b286bc6570c49435622c843ea1a70f5c20850d187b611fc2a2853ca00f1bcc8028313200e0a6c14e90a28ec720e43b150cf8ee243363a08052a00b1bcc31181f503ee4012865c76f0f4320b43d050c98fde1e9640087a4a18f11ec25e50b989f642e240bc63f0e01181e40b8606a18b18d4861c3e12159427e379869305360a7484f853ea183122c01650bf8de614e43498314a17b1bcc0f88345062142ee0f88624a17311f426d47f390821fca816c6f3028e0f9c81690b88e0f1b9c38350b98de607dc0a38312a16f0184032816ca0471bcc81150b58c924172403c6bd0e091ce639c8806a0ff014c83f82e2a16703c408e50b18c7e1af4380451582b23712288c51100ca1452857c481090600b226fc6f3068e1c4a26cc4df0d0a1362381c6450dce1af41a08702a15b192431243df87c60f7c01650ab8dce1ae432187028b8f16dc2e350a98b72193c1d386cb0bad429e1eb9092a14b16e42de81ae8ff71ce43fd47f5907a1fd2851c3e7213d42860418145213f0f94016509d87ba0f64016509b8e021cd639a87f4a13300a40a55097865a18e411650958b7616f401647d1903e1f4240dc83f1035424e31d905ca12318fc847c6e70e0542360f8825ea11702a421f424183ba099c12050898c321854193830ca10f0a4c17a50858262045a380c6e70e0120463e188108f17207c3c55083835a19440d85081808606b4328903aa0ff1e8c3a0c8190e8141f60e68173033141ee10e809ea0f320ec3b65077890a14e283ac0c302c941ce07780ed0d2941c614a830ca0df192c053809f0c6601e40f98624a0db1a9c3548106a0d71a1c34984d6898313042638694a0d307240e58efca0cf04d4034506582e6065a831d05d0c4a1bc40a95061839e07341164f3187660ee4798505f82f207e282ec6f303d6189282dc64f07ae189276fc1bb03823b7a82cc04303a201a282bc0eb01fd3bb6776852d1dd541560e382dca0a705240a5830b20a314d4312504f81d6413609a80fea097079c31d904987b61892267c4d1099e1a52823c0f50202411623f814aa08703ac15c80fea083027c050903f8c7608b23b9c83b0ee540ee0e6903aa07b0d441b3835d1f1940ee0218173036140e602181cf03651f0e41c87c28e6f061418f873685d70bac1768068a02b209c41a87aa901703a408247cf88fe15043c2c6f10ace405239bc37f0d3e02342da85c110161cdc3c287cf041218141f9503780ba144a81ac47309ca12ea819c657088940c637382930d7a0bf48088702a05f406c2c047358e6a210a816c6930a7d400e801853ea0570e8c01650298de607ac19283108f531b9c3d487af0e6a1ce442187fb0e0217f429142098c5e0822813c639066608c217cc6e7067e19140f0870720220be2812c087030208ca811c30f062219fc30886fca0431d6c4168750a03f1bc41ed853ca03b1bb431b83db0dfa19f429e501b907e200a80cc19300d1405e37884850ada40561f08536a0271bc4242856d07c214fa808c843201f20f43d44209811a0822806c28d05e92056373864503ba1c0c3038843107a2052805c6e908ea147a41fc841107d402635586fca00f14f43498312a00b14f4801c48b091a00b2800c5470a6d) (ReplayFast.packedGroup 6 0xf401c8e8ea4c71934389526180c6146292fc0e108dd497602e8518a4b7101c237525987f211ba92bc10b002a068a87cc3db21f129763048617082d293e52e84ed09d6293a52eca5509ca297292ac63b23a1494e2ec8ba2a4a303c4842524f87661cfa926c60f0c4608b2925c2e506dd492631c84098d5a1bf21fcc3f908121892923c1c3006200e409190cca48b146428986a70d861a52921c5a908dd49062d48518a47f0dcc1c7523d81e61a5291dc177033148e60e681aca46f128c08052358b52146a919c4b10a2548c607581008fff1d4c3ff522f80ea0282916c081029548ae1638171034d48a6036912b012244443a7522786e60e42912c06d015919ce25081008cdb19b43399223a11e404417a522180ee036c050521f83a606628fac3df23e94876090921501ca1d443ad810c802f4334029875d0f9a043c00b8396a4370eec2bf80cb224d2af634f86a10d322af27edcfe31fb615f4791521981ca042a90bc0bf017a3c1a90ac0712255484e06580c11bd548463ad810aa41f342c2e28cb2900346bc05745f58e7a20042fa520d8bb6139c5b7520b9e1648267d2857f1f41121e24384da907b0f0441e520782e2061a902c219032d480e383901b0b09480609b8106a3ff07ac18851fd8cfe0c4a8fdc29d062547e62728473092547de06b80a6a3eb193c31251f380ea052a8f8c07b029547be06780a6a3db191438451eb8f320a9a8f4c1c52199170631685c0a3cf07c418a51e3a19a478a8f2c6b30e09478e3f684f4a227444c04951e181e204628efc66f0bfa147a8eec6af0d29476e35e89b6a3b3017408050e98c9e1b2c87451d7864a464a8eac1e70461474e0f3825ea3a3079c31251cf88ea14822e0c37f0b814736267843ea3970a542449070a3930c0c34a51c787be18928e2c7910f420b8a3eec7dd1085470e2448312a3831b2c34a517f88ae0f5c327917ea37f180428f51bd8ca61c4a8ddc07300592a9e3228aa6a3670d148d951b9825a045a8dbc295061d46d60fb8310a36707c48be51b183ce09c411850cfa19e05928d7c73f0ea146b603380630a3546ae3118230a3530a4c17b51a781ae10528d2cadf06362cd28d1c1d10365468602f806302d943960a38145061643928cfc357061946761c484aea33311fc8cc519b80ba11ba8ccc3e10a6d465e1ab8712844b0894312516388e6458a8cac05d0a3520e623f90d10a8a051c41c519383d60c328c8c2950d29463e3e08492a31b0ef40e59105a20a113a8c5c7fb10921c128c4c1eb22f9461e0fa918583ee42ba8c1c077013d46060c8822ca2ff0e9c21d517d864641c28bdc34522ad45e63dc87d4a2ef20fc28f85fd0e0145d61ca85cea2e71fec290517188fe12ba8b7c64d0d8e0f142e7516d8c9a1b1c2e7516b88fa12ba058c1f30162097a8b4c38f095d459e3fa851ea2cb0e043db8052a2c7139c25d5161905a10fa8afc47f07161514257515d80f602da8adc25f04c207bc0d851598f2a1cf28abc1f10619455614682f6a2a741cc07f51518e7a1e54135500da01a20ea8a7c8430fea20ea8a6c37f09ca11cc34f8490a2671d5c399512f88ae0f5c21d50f98a8a43de23f8536a1cf037c0b650dd898a1462823c54d072140c613f827b00d1403624887c10fed402e0788116a0071cf43ca826c9083078417e443d8c2e10f241ec373075120ee1e8900a90730a7486e4835807a453a04ac02f012920ce37890f6905b00fc8a6482b8de2400a229c0cb08a520a619e903090471bc4899481f8dd6403240ec635225d206637490e6901300c487c42418c820902403c6e7100d1f8e03a9046831300c40c4418b8062062a0c3c031030d0e0e0198382870300cc1c0438580660e12049c02f0125023e017808e812300bc048410f8072043a086c0390219044e01c8112822300e4088410b8072042a056c037015902be01b80ae834b00ec0d241a78076069a0d1c03b03450e1e0198386831b00c40c641a9807606a21ccc03d07310e6e01e839a872f00f41cb439d807a0e72382c6e70e091d9e41e87668fbb20f43ee474390821d0a3ebc8410fc51dfe40c877e8f2720643c9475390321d4a3e4c8190fad1f1e40c87c88f7f20b43df477d905a1df23adc82d0eb51ee641687c68f131ee43c447e190121f823b4c8090ed1181e40f86069027207c40e47df906a20ca3ccc8350f311f0641a87de8f6f1edc3e047f18f6e1fc23ecc7b70fb11f363db87cc9003200440947b590021ed23cac8010f291e0640087808eef20043bb47bd90761ef23b2c83b0ec91dee41c877a8cef20ac33b4745905219da3a1c8230ced014e3a280528e7b1d0c029473b8e7a014a399c73b00a5006639980188f631ec43dc884b0e110bd637582f485fb1bac17e42f78dd60bda17dc6eb05f51c2637387088a471ba429145278dd2149a28fc6e90a3d148637485208a4b1ba429245c18b6a170239bc62f0e6d42160209084901b16e4406513588b244d287ec1e721f942060e69080a107010c841507b81b241ea804c6ed2011425e0f59096a167010485950778de241da838c6f320e141960e69064a08704d482141ad808606b20d7c043035d06c602181b0836b010c0da43a9808a0ea2389c6ef0e2506ce02181b28a771bc429d45398de214e218ac6f3062914fe378853e8a6f1bc429b453d8de214f2800c6f12001)) (q (ReplayFast.packedGroup 6 0xdc6739359a19a1b4c3d182e2a6af0ccc3d3934d00ca018499586390cf61bf4348935318ae05545ff8219057e03fc083935580424a4c0505353a6a21a442dd867b02b6055c5f98219266a0afc6278c5b258e0a8c2df8c610da62b629a8cccb02ae31529a7c0c300de023a9a6c72712b9487e90f81c71976055c6294cdf99be055c62e521f824e4d340ab8cbb243e33729a6c12718a6316c90fc03325f92c362de921e8f4f18e433d83330dfa1e9c2cf8b0d24a704dc250851a961b16ec31c867b06661bf43d38b0d26561874030806524a64d3411880a1004219ca9a6c3cb078a0eac03380650b7a07ec1b68c7118e631e463e8c7b039600f49a6920517ea128406383eb0fe2040461980eb024631340ac8094a69b1a4433d82bf258d494e2dd86390cf60ccc37e87a7161a186c1e584150b3e15341e283ab00ce0194030932b0d2216f40fd92c70fe20afc902925302da31c2929d2ff24a605b41b7534b819a02fc613525386b231e4636906918fa30cc01980cd0cb6494a586c3c9208d1e9e2dd86390cf60ccc37e87a7208e019c99593490b7216f40d88b0d06da31c2823d047071d2c3631c83330cf61bf499587a7269212a43f8872706da2c343698c82a69318742dd933504611e9e39487a706da18e430e833304624d1e06b930f826605b2929c12320052e962dc8ba524a62e6a3d3c5b906661c9c99585bd18e2320c63c86d3261e1e9c9a287f103622c323f8c12d01d204023d3c333265616e431c872718f231c464186d3261e072c1db8033025616f4247929326920a840c980fd01f60b8c3d387f109ea12c49a38c6d04e206bc08c8b0ca68f18741328231265e4d1a9a4d2c120fa2c329a3c2a101f60b8c84a87a300e6305c01b80bf21992c3663585b918e230cc1638b0716121764586530f98e631c4348867b18d20afc151930ea68b018c0c98106a687168c92d534199c215fc673533f880e028299ec1c5037e323a99dc0330062326299cc3bd077234025e5c0c30196301a4a6cbcb1299247e48f85db12394cde1b4822ca66b12a4205839296cf2e845cd85df17312d8e5b18b66a66702f439f93318ea244aa997c01b00aa0282996c6130c3610ea995c639066618741b4822d26530ae49835327807600dc60d5061a0c206c2992c1c9037e329a974c3c525d14c8e9918c83191615e463e5323a646344c2bd8d1aa64715fc2be8d24a6431d74086531f9a2e2e8e32d8cc6974316e45cb8ba30bca2e824aec5b912b94c7609092c118854c6e0998106a63316e45c18b3f96f617645bf4b3d96822cfc2ed8b3ca62f0434892d12509e54b7e075810492bb4b7c4ae93158bbe17944a953138fda13e2988d05700ae4b32987c5bf15b14b0609692c0a61b4464056530b8ed64c263ab810aa60f16f49684bcb8b72252c2ed8948978f33543698d20978b2f1c5e285e517952f1e2ed85df178d4c1601080a0a60716fc63c53018242043297fc03d007230fa97ec0c920052d96050892d804203fa495c92d0bb624aa5b1c5b916ca176c5b152fb8d061a3c26e842309b525762dc895d0bb6255297cc069012e425297bc5b90b7a06c297acc8725e7345c2bf8d20a5e31814292444380ea110a977c13f25db156c23d8520a5d716ec24f8390a5d316e42dd84c507514b9e888808ea5cb0ffc971c3c7071d4b861638c32a5bf16e44b1c95712c617644af52dd826a041a96dc0530f6e0e1a96cc3c701b6100c23751219086403c17b481f867e448440f52d7990e30340aa92af18c5496e06d925aa57f1cfc95f5159a2b209a296ad07d04b54b4e1e18444a5a307540cc52cf9a1e349425b8c48a59b03ac965c07521294b2602f80dd01ae44e2963c4a124014b1631f86b3211d2c8e2b0855d16452c86590855f164d1d063a084f2a2f345e422652c38c12184412f52c181d203fa465c6d30b7e232a95fc76f02d14af60e881b0823b03a408e52bb82e6065295cc0d9013d4ade11f8f64a56b0a6c0fa830ca56704cc07f483990724342958c147236920e614a8839255f04dc82b52ad8d86173a7a8cdbd1ea207fc7cc51a781be469a955c66906dd406e27686b32036160a860c62303ea430429b509f8d26427a954c62303ea07dc41552a78d7a423a952c3db0a6d4a8e0ea819ca3bb16e4365847d23b920be41786d4a5431a4c2948533200a0c5294fc02703594a76189834d0629137e32984dea13f14fc1f3909ea53706444105299874e1b2c26b512d8d7644b294bc533200d4a5639f911ea5271534804529180ea0c42947c5472011416e2dc905aa51b43ac425908ea5170314134808f22221e3a944d08f0bfe0bd2943c1df05e94a16116823304fe02828c2c69324da461418950d388ae434a941c687057d208614a82bf026a04023c4c78910414a0611a8231032207b4016527f895e49f634286e4a037406c380481b90361c02546ca8d15030cf454051cb8de6472a93dc46f24f303542224487804e008408a8486a4ef02f40b2527580e6033c04f80a1016e49ce1eb865724a906ae0d5865104b549c60a491b3016d1dee250926a88371dec39944138836183c209526f881e0ff4312526d853607d4189526b82660402934c7d508991e0e2e281a5073a1f343c1477b8ef6068c11b80b6a4cf00bc0638732a4cb10041c747618f9a1d82221c05d014110f621e84429d1f) (ReplayFast.packedGroup 6 0xef4090803901961ccc9e88f910eae043425a93caa7a303a473180e30dc23bfc09080eb1d621d5c88c87c327660ef49e48d99019600740139373275e3e5409b92151c02033c03483c91f1e0dc41cc53c982aa00bc065937782424e32370c01d02664f847c993c9272a4ddc6cc83bd01d63ac40748e6301a23804037802f017200e407780ed276632ec65e912b0ea23e5c39f8123024a3e147ca82bb0942168492986950d8a40da36dc6db0dc241ca9e4d3c91f2a018409985ad02d94f261d5806127c23e4c09980e91cc64f247c883c11f1e4f4425a8f9902da163c7cb53d1806603a4731812500724ecc071810d0eba4e8c86653c981d2398c1d593e11f26009c25b93c90f864ebc1ce53c9a7923e3c0748e63024a0eac03080392766008493393d8a79303a473184b707560dc49e4803301d2398c0928039276632ec65e93d0a7c304cc06f8f970b4a05b29efc3e923794f7601e9294a7b716640b653af8b8617149d74403880602829eccd9927af4edc7cb53a3997632f406393a2a7ab108c21a8f93018238029e9d1af24294cfe06d933ea7a31ccc93393a381824e8a9e7c403071d4f369d08516846b10947c8422b8456184411a53a3a74636629e5c4351f314f263e18396a78f101c7cb53c58eba1f1c1cb53b3a766072c7c25021a042042a9d9d3b3038a0ae47a053c39b32102c7cb53c18042027a9d9c1b7004e4eca9dfccbb197a41ca9dec57f0af63e4c2118f98a77714b42a85117a22e05a29dcc371072d4ede20580a0a6174c2c0b253b581ae02829d9c199038a3d029d8c3e907d602846cc53af83623d929d6c0c707d602428dec06f01211b2636485732379448e090912302194eae23f853ca7531e943af53a780da4e9605d912aa197059486582e0a74749d470053a189423e5a9cfc073019e02829cec4251f220dc425c8396a73711fc29c5399913e01a29cbc0eb0ce5493e01e924ea72b0074034539382ee0a7a9c8c01b00d14e3e8398100a71b00e4867437586ea0e3a9c5c0ff20da41ca9c4c40b093e0e328b2c6c50d860ea2286c03d06e24592155c2ab0331118e231850ca70f193c2e85385856e41329c1c2b7209d4e0603b80790c494dfe1e581310992144a864c4f921920b8a95dc1cd25754df61b885c5073148de0759236a6f701b41f58092a6f3033c04f537781ae01a2889c3b501820fac0369113089d4dd6210842b0c49490e1e59242a4930eb41b8839707021ef43e250478cae411a19ac3352491093621784370c49091e123824d0c494dce25b810ca6e307fc049536f8b1e05b29b6c73d26d71e9416e51e98062049401c83bf23d14da60e182c505b919ce09b8672a06f018481b418b837205c40c553678f8e43340038396a57f032495f536580660edc866536380e202b215dc2bb09564b729b0c6ad03311e9e39287a698af315c0ad815717e54d7e30e85bd24d2028402f80d9033208b29aacc070afe302a67bccf70afe33ca9a9d34902ae4d0290ec0bd24394d26630857f18bd4d0e99792caa4d318749344cfd99fa15ec67b532b8afe334a98cc0bd184d49a61198b0d046132ae32d8c7c987712843f84b778bbe2dda5afc5b918764c641bf8b5f16bb17645ae4c3b8bca176c5ad837f16f9005600a81868f4f4cac3d39349195649a49a98c3b2699487e067904780e602da61dc6390c3a0ccc11685bb0cf61bf482381fb26a24d540c9935f0fe24d8c0ab8cdd18764d841dc80392686196490f536398b630c462983b90072487c32c865b2686317a9b0ccbb1876338499c865b0072487a9afc63906664a4c07e80fb25f34cbc97c5355866616f431c819900be018c9a2935501fd4d4e9348691066632ac2dd86390cf61bf49a490470f4e4cac10c82bf269a4d449a992c7192a337467385bf0da62862934ccab0f4e4cac31c867b06661bf430e8231269a4d4c62bcc5702aa2ffa655c3330c3a18e465592690466074c118526999560164966519f8e7e49a2655c6390cf60ccc37e8cab00aa467c91785492261467e02b801d003618e433d83330dfa187434882310202151c8cf8150995716ec31c867b06661bf49a490470f4e4cac30e85bd26ae32ac02e80d301b208cc0cc82a101d60404250934d1996049c9ad8ce7077e4d82655d34900d24b3408f863906664cac2dd867b0dfa4d2482387a70c3a16e42de823303320a84075812d026e4254035807b269a332c9ad8cdd17fe339c6108c3b077e072c01980c30da600dc39990cd22321e8c05682df046e0b1c0d78caaa6b7056c6018c0b17de0efc0e5935a9997332c0ad8bfca6931e9c99586390cf60ccc37e805b00ca019c1d59349269a4d7c66592cd26c3049c0e5861d0b7a08cc5ff819901d600bc06182a102024254250807b19ce3084369803720fd4d7e30e85bd02b64b341198bfd033203ac0e581270542040484a84a9094201ec6018c0b17de4d6e01986d3006e02f483f53578c3a4b3411853498756019c03280610f4e4cac31c867b06661bf430e85bd03f64d349a8812726ae08c4116934903320a849ad815718a6316c0e580c900664d7c050802100e6040460a84a1006e4d64630535f8a9a101c3f88c5f26be30c29adc1270756018402d8cbb19ba072c064803326b6028484a840701d2338461d935f8cb64d7601c9002a6b7072c1d58065004201cc0808c210942))) (q (q (ReplayFast.packedGroup 6 0x8b29f5d29124d94f860f386350c4942d631a83e121694a460118027029535ee046831f1af511b60528077252111ae235846ca50f0a3418c928696ef17945bb50c98256432292cc0db24b147d62dc91f4802f00e400b51c38de6470a872c6f321c94f7e1d893dea6d7070c9b5450d875a143216fc12305bd43060fb90c0a6af182c9ab5367807a4d9a3c1c3b30f054836275920ca43704a490d44898de612228a3c045228d4a3635e928ca7970174918537f82564f829b4c3bf27952c8e090936896432c8c590535f8c164d7a93bc12724ed46e607491b8a52f14a494b466d8bf219b2806c475201944e63059138a6fb0a4c9f552a78c7e4a9a087c125021d1efe1df87bea21b01048865371818a4dc29bdc0c122554c761dc937ca61303049bd4f6587ca3d92932c129263948a605d9228a46f0f1c932475986564c221eec3dd0eb10aae0ea82aa8b2316449bf5207826e48da0dcc1b9240d4b2630592c8a4d3182c934534f82aa4d3a9f7c0bb244948160e99204a42f030490b5213819a484a986c0bf04d64c343c65047819e411a9bcc07326f14fb60999230a44f0f0491352eb87924baa931c6c724c54a4e31b9292a10305cc840528d867a4a3484353eb83be0cf417a539d85324e729f4c13f0a454f9e29187350e112dce3938b728277075c09d53e58ca2174a9f1c1d3032912b606d80a6893b12742568694821f12dc072810ea7c31b4c17045d58d9617529efc03d096e005e00b936700061d7408753d78072049439f53d5837e16fc0b88188a7a71924335860f08814f3632b843ea797072c095873ea78f18d433553c38202041c01093950326027a3dfc12b0da613e2006c0330f7e1cfc0068380a77f03643dc53bd81a645729d9c0db080e48ba9d8c13727a204029d7c6090c3208b23c9c7930ee14e8e36284e0a743020c04086248807036c201539d852e00b291cc17324714e2632483d70c6618929b9c82b26430514016510d825e44328c8c6f32321091e123925d81a620b2810d21501ca4082007d1190eae44ac007810a84c3018492e425984c2186412c42438c82090a984d0710d5a491630886fca47b210c80791a88db71b6c20851438d9e1cc281ec29b00593e662dd83909f2309e487d4f65804a00a424581490a7932f61b6866a8f8f035c3dcc075013d1d6604d81ed01091d4e0f088288db718ec04f841288c70dac37242358202477407f4051a19a1fb427b4007800e03a47314007800e018c0338cbb197a01442588235024604947c28f950db64f3211ac051000e019c2588063046a3e549e686d708c50b7e16f86e1a6121e72231c00700a212c40338063046a3e549e6906d277d10be9c383a881eb03d491e4235846a118a089c06d022508d602884b51f3212dc7c8800708463e4c1dd84351c024f5401c81092766038c90a87510eb61cfc08580311e8207540e6914280a3014411a8eff0b5e4684003411381760242028c2351dfe001c0718f93085e014409181251f0a3e540e88f650dc240f416581128dc3001c0ea8f4103a23d9402f8067004200a43af87590eee1ef43708f8f0b7e4ec41c3818b091e0a8498d46e189460e42217d3a3077a03ac7588039000e017c9d980e3004232ec65e86e11f1e04343ae87570ea643349b39267242a00c47c88d99013e02847008f41086e10bc20682130c491b869d180392766038c3709320846b08d4231c0eb1d6108d607193010eba1f1c90e8e0108c63e4c11a804f0f724ebc7c7512387f202823dcc429273a3e6211ac4631f2600e409080e326021d7490e8e0127664ebc7c78033219a0eb411a44638072048407193010eba118c3ac9111000e019c9d980290196448c2bf8f951f2e1b847c79389093e36649ef838c8dc300cc1da90cc88c7001c02f93b3004205546cc8f9727ae02847c7840700663e4c06583bd2199001e9d980e3005203a473180390dc23bfc09080071f264ef470080bd27863e549e880db1b3200bc2318f91248a4c043ae90cd075a1ee47c75245896212e47cc8591274240da231c6e11dfe03ac75880071f264f0c7ca813726e64ef470080e91cc603bc076801d005232ec65e921d09624f341d4846324894f0e3708eff277a380405e80071f2603a4731812101d63ac401c93b300523e5c9728f8f00660edc9e953738dc23bfc9de8e01017a001c7c980e91cc6048401c93b301c60f0c1e583c71f223e547c7937326ca1d729dec0071f2603549de8d99278e4e7a9dec0071f264f447ca93c31f1e03a473186e11dfe04840758eb100724ecc07180c302aa4f2c0b393650eba4dcc9de8f90a7a3007409b83cb00d14f2e9e18f8f006603a473186e11dfe048401c93b30ede1dc439f936507563e5409b9394a787001c7c993af80521ee69728f96800f1b8477f80e91cc603ac75893b300420ef49e48d99279600cc7c78007019e4f5a003d3cb000e0ef43708eff019603ac75880271c024f0c7c892150ea21ee49d78398a7874f2c0198f8f00520f049e1838d09523e5a9e1d3cb00663e3c9d980eb1d6203a473186e11dfe0ef49e493c2a7970ef43708eff019603a4731812101d63ac401c93b30e6644649e592151c014f2e0748e630dc23bfc0908039077a032c9d9873327a23e440758eb12792366400e80cf27963e5409b93d9878a01a29e5c0e3276603a473186e11dfe) (ReplayFast.packedGroup 6 0xcf414986b725121e642b282d7054a1c9c19e8a7d14a217945294a7d990206145bc4a65862e1adc19e829325121e6451cc2d7054d159636786ff147215943988a390aca1adc34d8317067a0a4c33b847308ea11c42478a7d065e2b3c2ab8adb14ca2e440ef90e9251a190c5de4adb87c2405c56d9498959f1924319845906c619aa53eca390aca1adc34d8317067a0a4c33b847308ea47ac2478a7d159e2b1c325827915be4f1c22c948694731adc34d8317067a0a4c33b847308ea47ac19983310e4e2b14421900f23524df409e8a39202628ea562d2c521562b14a28d0e9143d159618b869b067a1adc14985650e521cbca28832f28f6520e5328bbf03be5362a28c7290aca0c5c34d833d0d6e0a4ca3d91eb159d2b7e178833694fb1adc149922323d629f22b2c69b062e0cf435b82930e5e1ca433b91eb08e615945d38ac70c7e0cbc9468adb83be297a2b2c3170e521cbc2b28adb065e2b7c53a81df251a190ca288be095bf0cf49628843201e520c8d44adb862e47ac56f85e515b5536e6d38f0f02aa3aeaa6cc63f2519535e9cf825ca9ab017c02e82eea9a7055c17e43a18d960e8426b54d18416086c31254cf8c8e174aa1fc5b506fe50faa66d4330e5e28a256fcadf23d60c6c4b247538c8a1d4a8bfc56922fd532e2ef8a22a993179450e54958fe2136aa19c5e51435501e1eb9494a5e350cca0392f0a98f14d487251d18cae47428e0c5b92381531609f89fea9871bfc8a150498b72191c82454c185261adca4854358d3650d2a5fc1d720cd2ebe2f28baea97b017414354bb81d62082a5cd1a106dd52de3799388a96b0a740a2830ea967146c26e54b1868251ca640cc812589470624291c0a95f0f6c2a494790cfa14da8f5c2d7067a0a4c35991eb251152b618e937ca94f529c50694ab8bca282a85fc271217d526619e82930a6e14f42ac813d29321c12a54c0270291529e3938a10a94312142b69251202512f635b84e728220b1425e5077890a14fca509076a94b1ec417e54a3a07608b2a50c3db0aad33d634d8cf4a93f48e42e952f1827e4bc417e549da1de46fc42285f9104d526e96f8105053a0c3a67ac47309ce33d44135499a0220bf2928c6cb074e4a6492884e0a25b1acc40b47358e6a44b28e5c6ad0656472aa4bd3a102a146fe3748701108a46fc421513588b244d29dac07527695256324845928b6489c20854798c6e51e2911c33f0c8a07849115493a7420522a48c69b08e6139c3a1910aa7ef209c3fb851ea02b188c12f4c819086403c94346d186b23202292c4750d360a3409f831b0da214943028601202a0bea8bac619046127ce9fa93f70a6d1ff631a82308b8f190c2e347458ac227ca368c28d0d361fdc3fe87fb0f821e648758493054e0bec36886030e8912ee35a84e708e61f9c8ba84baa91f073c143548d8cf6419415f548b9b625226052940100f214f2157c2af0d29521e2ab9016a90b1fc426e5483827a404aa40c37f0d361f043698496a8ff1a1c389509b8d96470a41dd09b107551f63fd883aa8f711d433b54798a921bf28dfc8270fea46faa3bc64928eb116433546778dce19daa39c645211d510e87094430a79516e22c945b28d951c6378864b20954a263d592888cef19b433b882721d64a2642292888cdb180c336546fa27e2f4285dc64b21754f8632593e0a887122c24694430c4951b63198459285d51ae22c946987ae1052a33d133021951961969192a3a318e43d391d0a8c71304288543588e650d2a30cd691e420fac78f545f87b6105aa2ec7d107d9516e9bc843ea8b34e0405254578c361a52a2ac3bf00a10a6614b82988a770f8429d43838b7e0e0a93ec67d24f9514e33f86870dc9514624290170b3e4a62a27c623045d51361e883f0a89728840d0824082e705cc0d75449806600bc1fa51eb851647aa24ac0330929511e02e9304a88b41cc082544383e607bc016544187ce0f949ce802d03220afaa1fc4910fc21d12a08c69b2821437e32b90dea87b0084080543b9ff60fac6e847898f121972a03c7ab0a4a180441350bf83ce501c85f9081045950e608484e0a86f1ddc00c464d8c9a1b1c2e8543589ce124aa19c6eb0fee1ff441390eb0c060bf28f5c69b23d5509e1eb9426a86300940148148a85f0f5c20b50498c664122406c6cb1019081e046862f040d50b60e98196a85704d4918542983d60a541948312a84f115c22052a983e20c4284fd2a9213e0c4aa12cbd90bb62f82206ca23137606844c943fb87f6103431243498692479aa10c47528413afe75f8dad02aa3c52a11cec31e3205546d8542187a21492a0fd3810141507694280750465506e06c80a6a833182430b8410a48b491418954178d861742a0acd991dfd42660129098a8273a640ac8d649b3336640aa8eb0a8231ad427386d4a81f036c3dc540d8bb22f9a8b0c6190c3a188c8b0540b8bbe2f5aa04c08300ea105aa03c231273e096285fc231273e474a842d0bf0c4614ea181c693060614f2835d06b210a1382a02c29b25220c52a01d2a9213e0c5289ac6330c920f5c89a843b26f2489c20a5167a25a11ec2b091671085500603a80a4a7ff03ac410819727fb018c08052838cf24a0a8c0c1e923014fee0f89070a7f30f6c29d42998d260a64851853ea7ef0f9c01653f589160f9429b53f387b6424a9f8c63503d6)) (q (ReplayFast.packedGroup 6 0x488c0ab85852036111c1f9866a81cf2294554864701cd119e378833d05261d4c17e8aa903b6412217bc2cf0bca176c15286eb0526211434c86b70b6a209c42487390fbe1da42f7857703be24cc47c896512c213b423987530502191c36a893f027a41dc2ac88fe854b1bac1498845059e1a6435b85b5104e11c40f083db0c76210c807876903be0a9419e90d10a8a04f4a4c875305ee076c47c88a7063617944d18aab050208c4116809d0326119c2ed86471551078642286b705261bac16785b50d32209c23881e0859f077c50d41e183be27740f086b703be17bc50d85eb0bda1bac14988450b6a1a64413891d0c6a0a04421900f108e1f44152833d0c5a0f8432493c7088e1194a2480e70ab214fc09e922f05fa076c11840e7a78e111c35b88450f361eb4424873911fe16142c082cf02c2058c27580e728cd07860ef85ef0ed2212439c8a1b0bb62474140884711f22584492875303c2191c09e83cf278e14fc22385590ada1604275893e94a343a44fa47698bde15dc0ef876912de0a4c35b833d03be17bc3b48abf04e22b1431d85e514a2192ca3a4ac585261adc19e88450f36212439c81df0bde1da455f827103ce15dc15285e514a218d43258231273e44fc12e819f059a23fe36988ff278d2afe5dc85ff12b129465df85ff12c91da615281df14a209c40f3863b0462299453e864b0ed2101c9e34abba58a28a253ed4cb2849299637885b90ca2412a528ca510c6a2472528c6f104e2079c0ef82a5046208b453e81e70de229942f285df14a22f5253ed39f0c9619ac12e80db207602842dc938094cb1bc45ec85db143e29462dc90de93af1bc486f496fa27e43ba3b4c28107b618ec378864b03ce45043b49442923b17bc2bb81df29851da6140864b22824d5ca384467a78e119c3b448ff888e160247ec46700d1235632491c690b3049498b47ad807600e416847a98d5e12bc1c587688bdf17bc0ef94328c0f08b41188191005a428c03a853c8bdf17bc30341e18b6a18b40f0460783be28a22f7c1df0e5e2842278c13d21a10fce32385db17010786375864503c2181a0efc2a5067a0fcc94987a90c7e4b1442388490fa2204c39c81df0f5a23542ae85e5123a216c42c862907a2112432e83f10b0216142f885ef018a13c486748d58e5223643d6c1df067a1ea435b82930bfe17943948a0a83bf1ea42f287ad067a1ea496288490e720a941f9929303be2d2422485df176623f42c084eb11a923f62af88d5a1d22e323d6c7a90e52077c5d747a98e4e23743d487290e4e0cf435b82930bfe28323d4c1df0e4e280a104c62d04110fce39487ad0f520fcc46a833d0d6e0a4c2ff85e516dd0fce3d487ad03be0fca3d4c7ad0e521adc47e87a90e4e24ba3d4c33d05262dcc2ffc13f0aba1ea42ff48fd8f5a077c3938b6c8f5b1ca40ef88fd294e1a6c35b833d258a21142ef85e50f5a1f045d990e9286a2e3247ec6b70d361ca4a5387ad03be1c9c5da94a703be16d435b869b0f5a1baca608b8f0bb651423d6c2930dd61eb2425c13f11fd1eb62ae847529390fce2f28b6a83bf0a9435b872707e611fc2a390090c1e18e4a4c81df12de25da33bcf2d02b6370a1f9c7270cee27a42f289e68413077ca56831d011a4a343d685fd0fa21e1c1f985bf041119de3938729294e212c15284ed067a0a4c2f292c510921ce434d86b7108a1f7c36a82d7133a1ab4a3c8843201e211c3e8867711b60a4c4eb8629089223f42c3860529a519de33b82f708e604f480989f49097529c276869b054a1adc4258a510d5a51e44bb83e114a629f4532884494fb52c44c74a5194a247ac4cf484ba94e0a9442586ad28f229f418e88dc94fb13b434d833d0d6e0a4c9448a658fbe1b544ec8a57a902285a47ec4490b0e056c1f8484b8d360cf435b829311fa4df48f5867721d611cc4258ac494a71bb48e84a51933e0c6c46e48fd83f6159418e831911f928f69f0834a91fb179447e4a3b863a23f24b7c5e512e923fe375869b08ea4bc20c4d437031123c68a787088bff0bf42ff860527cd1da607e80688acb159451e831b11e1159618c831d11fd0a962b2896f054a29422b2c3170ed215dc152937d21d6212c877913f0aca0a943b4831703be4a34321937d21d6212c877855f0ab20f844f6847f146f14fc4fd925114451da61528a3712de28ec3b48ad48f5f0efc39f4769862e1bfc1978a6b129e4df4875884b21de51bc9be90eb109643bc2ac87af0ed211fc1f090f90a7e2d4409e808d02bd28ee4b782a5147629464bd832f134528ee18b937d21d6212c877855903be4a34321863f146e1f3c1528a3b0ac2294423e84fb25321cbc5f04a518e5e2e9a51dc31703f60a9439794829473079c325827304b528de1528565062e28dc5ba872f170a18fc94681df065e295a51bc2a50aca2afc4b7c69d14c923962a3939a854b0c5c2b2833306620a9434e8a3711ca11fc4b742a586620ccc18b833d05261adc9448799054a28e4472c33d05261ca439388e503be4df494690eb0c7e212c5698acd0aba43ba472ca3b11ca28f409f9121258928de51b81df251a18fc3938aba854b0c5c35b833d052619dc23892890f320a9451c896f8a8e0cc419986b714a2077c4b74a5187c25262152c3170d6e0cf4149867708e20cc41998565054a28dc1f081df0df65262152c333062e) (q (ReplayFast.packedGroup 6 0x287a815d013028a051c4489095090a1bc48158a2721d24122815c6a520561a52835c041008a1382815d06b008a40aa855d08f142d40ae14d902b20d527de4fb855f1419423e2ed8a26a0d71a1c835480f84e208ba2e3c63b21a50b4635c81a10e060d044238845101e1e6c16885c694ff272c1a38a7ea097425437884910d2a122c23f929b005929fe2ac865314fe289c9319049943e176c50b503f8a5a15d27e3c0a1014e18d49c04f11855a47726d4c04527b1347ea6a836e9a2326e41a0899099eb28142ae8a2e96df0a545b74ce58c721bf2640c1c725f9302634f943e97db18e419681eb23fa1bf2555c0b722ba46d23c4c6530889190631c8aaa840f18a432082670f12081a5f0c3c3075117de37894570a7d0fd635c870887df0fd42fb83ee97b70cf49534bd9892248e40d681d1057d2f5e14d81f506292f569c0907a978736a40aa8f10977f065c15f4bbd8d460aa25ddc10525be47ea5b5d18b0a451ab64e182f513591aa683285d089231aa42488b6b0d5a17943908a2897730d343644bb583d60ca481f4a8f85ea2a3a5d7c9c505ea26ba5d5c05f016d2ea60ba81f8974f0c8c1a546b58d6a458a248c4910d5a28c2248c49121d22e9a248c6ad13f6124435486ad0abe5334a534ba78d5a288c35485db16d52e7e07389ae973b039c4d54b918c9210ea3f9c7f322ed2e3e27694a6970b0f448b344bb8252032c894449189761aa45b586ad0921242e1a088d08d5f0e8c21d44bd81d6052225dc6a9097612f234bc0e7121517b607389b68b03039c4dd44bb8d521acc25d8581170a1aa435986ad0e0219142f544bb970a1ab425d87030bd7273c8d9899289771aa45b586ad0d5e19e442289ed0bca176c5148a230c8e12ec2e783a713f5160642288490e721f7c3548b6b0d5a1abc150869713da226444d84ed0daa17ac2f68580970b1aa407386ad13752e0e7cb8e1b04763dda5c0c14d245e07ac1184a9395120cf45494b7d9f8e3d32168c2d1072a50e2510c5d914412de62728baa96ef46cc4c84b758c7e1c1a354c6ad0d5228b25b9c3a50b9d160e1ed853e8b03160c2c0812701964db25b7c323061d2db632582790cd52dae3568a1a96d3264c133897a96c32de45c185db16f92cfe5bb8b3e96b344b45a8c449205d2d2621d8ae1878a0ea256fc0eb15bb01ec0a44adb8d8a1b92569c2810ff92b360e4915082a701ec0a94ac58ea2489255fc55f0d76205a55dc18505512aae199928e904b0a2c35188249077157441d4aa9825207248674aa588fa13fc26d4a998046009c0a84245839e05e412281ac94ff1b043894a778eb61df492b4a6f842e4aea51bc32d0bfd25be099905692c30f5c22c8410927f0fa4046948a92670294a0081f706252496010805d01fd2476330938091ff0e9436648f983e2435a453c79504d1229632581e704e6535c118484b8d22523241cc6f321750e0e1dc8382906307d4a02481983964dfa402c01f1071121e02b84868fcb055c93b47698de247022e0c69f0b81171e35c85c68e8718cca3542ab82ee0aaa20dc03b08351b46093935a8c5b00dc99946038d3a463a2ffc639201117be2ed8bda8b6f009c0fc45178792145a2d9c17903690bd617a872105ea1c6c3b444918bca28a217ac5ff01ce229c17a85b70fca039c34d86b70dd6139c149849116c250fc5ef44918fca180c2d982f501ce1adc1498805294e18b44b686330d361bac41387430fee1f6c248837d0da22f0c37883db08b210542f785b90c8e19ac9c082812571201639782f48fcb1c9c17a46d18ab604fc8e7460385ea16de2ff80e70e4e2eb22d9c2f509da12f639794a685eb0bd423988a488cf15241f9c63708110bd625e8805091e529c27686cf0bfe144468f83f30a9e1cc437d8ce50dee2fb42d985b70c0616d447c80e70d6e0a4c3758b5912b62f6c5eb8449063a344423383e10c9e294c3128aa524420cec60482f519ea056c36843f38d9e2014a5384ed0bfe123c28887311a3e152430085b511f2039c1f98bbb0fea206225ec6b70dd60a4ca4888f887e713b434d86b710621b5416b87e501ce0a4c1f986ad066251e442585e512b612f45dd484b90621f9407386b705262f044b384bd8ab612f442548f98bfe039c5d485e5173d229e23989fc914b17fc07389fc900b039c3948be90bca2f7a3d5c33b131d1da6a198a288ea701848ca44098662102217ac7ab100a0bf417a81570b0d17fe2ff87210bfe1c6c3a98a288bff1da439385fe8f5b0cec53f476981ce532451547538bbe43a4511462d8b6a2f7a2ffc0e721d217be5f384718bb62f7a233ca770bca29ba1f9cae10bca2b7217bd001059f183c80441e183d206b20efc4eb16d1039e0ef85ef0aee039c0f0896e854b192421f4209889218a432e40e781ce077c19e81e121de156455d82a511c225ec10482cf13b90a9619e81df03c243bc55d855901ce0a94167d0f922690a960ef833d03c242ac2f790ef0abe15dc2ac82a50aae405c5ce42a588fe0f8451b41e183be210c80780e712f652b447040e78bde077c19e86b70526039c47085ff140d039e3b485ef03be0cf435b80e7211e43bca5891370abe43a454c40e7854a1bac1498845059e1a6435b85b5104e11c40f083db0c76212439c8843201e1da42f781df067a176c2f685eb05ee24741408467027a14fc2ac80e70c8a) (ReplayFast.packedGroup 6 0x340c63c86d306d63332a46c0e921294bc69788d04923f16e448f52f1a21a1b3c30d860b25e2494c9c884a10ce601841e587a70a9e008404f8414a5e34434309860b1a061b4c66692f108b20da4335548ba87a027a978c7270aa54436886872b25e1520e9cf843ea5e344343938a0f0c36182c68293910aa6340c22c8d010afe469c63c510da5e2289c4ae87311a0a1dec63c910d06da037c65f865b1a014bc6978872528d632b6341861d0d2219ec37282e923fa0d7c1a9904f258232b466e831319e2316c61e890585e60b2c48252f1a5e21a0c33d86e50e4a51aa5f0c4a1272e1bec2a78c5b19ba2f840ab8c78a8d734149c8c4a10aa14bc609a92f126ff0ba482b533182b6300a978cc5b27b21dfe0ab92f08347048c16381a305c21dfc3d1531785424b028d3c133234e05b2886c13326de02225f0c7a7221a300c2a693ed2636316c198815919b91dee3d3877b18062f7c5f08c5aa443101c256477b82b61dea886d1f701ae153404f802124d52f860ab877b8df6337227bc67b06ca1bf2044cd051a0e1dec04484f7272e340c2bd8b9598f2158e09990e689ef1dec341868f0d2219ec2fb84f71806036c20380a70f4e154a27bc6910cf61a0c34785f70ef613dc09b84a10796522c28d44f7810e316c044877b1a0e1a0c347861d0c16340c2bd856318f2520c26d836506da337465f823102b2080447540899a0e1deca468d030ac61a0c34786910cf6022428e85f72766300c3ff84f718451ffe01f92a68ac712c42598b4319fd13de68393a70ffe158a044d48d1a061dec68386830d1e16f4044848f09ee12c426d906b09ae04b40748425073e42546118037172a1e9c2a684ad180600bc05d8be1221a065c9c88c79193203840948cbf038248843a04be180be1c9c2374b95a91a1a3c3418d070ef6022427b84d7084a308c01b906b09b603a484a806b073e4b040968d030aa6101c22d8c0300d200bc05d933126d20b9466644f79a062d0c67f84b3172a24e43d3854d095a13dc6014b438b7216ec5f044f794b602345a14089a91a340c3bd8d070d061a3c2de87f10aa251ac61e931709b61e9c601803926fe049427b88b312722e4c52d87ed011243340db8183032e3262a46c77b0d061a3c348867b079604dc25093970a3617dca45c7250aa151ae203854e8ef751ac6808d070d061a3c348867b0afa15e463c8d03272e17dc3bd546b8c26186ca358c79026605b40688440a90f03949bf810ca90704cc02080e9228a5206068816ca8f703a402090950c26186c03984408ef7186c30584a10ef615442a780210f4e10548d3809ea8d751aca37c121025230f461d8d02a8d7341c68080cb02d21dac3b787570fd651ac681946f0ce551d610182011932470465f546f81c603a461e937f260151ae68083bb28a213de2798b8f09ed514668384b126fe047461e543f819603ac9cb8d0302520eec0b4876f0f421faca2882a1287e33349f3932919324ceca2bc1c50e7d51469608105187a123c9bf84f2a87f04a42dc85bd287e06dc0de9449836232b2a1fc6d305c550e62d38c78a86f073c12490a4a8674e7c601535787560eec1d793571a0550960318196a81b0d9466e540b86da32faa02c24b22b94f9e01d91fd19594c5e1d586830d221a242dc867b1a060ec497d9316a7b30dac63c537f896216e42dd84b50972340c5708cfea6fb00ec0df873aa6b700bc9b64a77815e29dc3a85221875648841d99357899a33fa9a0c22326f14cce039907aa62f451c67f41a3837a0b1c0d1530384c64a9412f52f186be3372972c0bd01923072970c5db0bb2289a962c03f0086098a67bccf718ed4a962dc85bd039e06c25f5cbeb18e1329e9528ca6a54f16f42dd807b01d600b2952c2c7186d4a6e2ec8a1ca51303a408b5225986a171461f4ccb98a230c41638c5497d74b846354be798e24b346654bdfa59a01543dc45ef8c3a1a441ab8363061902ae03880ab0ed511c623887250e562f7a238c5ef0e4e2f9c2388bea97cf16e45f34bdf97be2fa25f1c569258242e25eed22518f517be5ee85b9144e17bc5f15277877e0ef468952578b764b92928c5c5196148962e28c6aa4430ee41df8d02a3fb16e42de92bca3f716e42dd856d07512f7e2dc8bdea3d70adc96e4ab98b7e327a3d6c7ad1571474659c831d12d9471e06c9391013d47062de942ca36b32745fb83eb193146a663681fd18e546565ff8cdd07d633828c7cbf518da07fc63442b5832e0ad4118518b847631aa8bbcc4f18a607fc5f95167998e32840ff8c0ca2c7070c0e38c90812f03a404b44cd8b7216ec26683a8a033323c2df8cac97cb128c5f24097a12a182c2dd9281012e40628a7c54b071d45069818c68a26f4d046394bdfa81a2f7a89ac32f032d2f762dc8bdc97cb0f247cc4bdd97ba17942ec8be497bb16e4a058bdc842f16f410b942c995732ac63651298462065a890cca10b7e3412880cc9b0b7e33fa2a2c54521a20f6c3198411083211a43dc50ef87964402875ceeb1e1607fc6b950dfa94e283a417c6b30aba1a6c5c787f3105d435e5c786d493e705340a4847f004627ca86ac549090a4a923c4c3e10f1142ee32983d7088942ae3248045007e0f5c86a502b8bb2272253fc64907c21bc4335925d087d27de53f89cb205628ac514872913ed40ae2ac8a2920561b2c3629049a156))))) (q (q (q (ReplayFast.packedGroup 6 0x4af46359317037147ee3ff8c4d0e92321c2dd84a9266a0e4c5fa83e900de4dc220dcc7d0b76106c0638bf5266a321a20dd1e918d250dc635817101a62f946418c7d077a0714018803f0b7a16ec8fd8bf500e600b40748c33024a106c16582c718ee0d4c63851fb98d600ec63e83bd18d2071401885bb25161cf43c0836918e247ec0438c6b038a186c30584170952489c3f88bdd245630ca945cbe5190604ac0928c711866075c833928b07161fc2945c5bb23f70e4c2548c86a3d347a464351bb98e21a0c33d84e30da61b948dd51e9a65231c40e58ccd18fa0ef434185bd0b7619ec9758c830dca04ac36991bb240a085c8e084a90ffe2fd463981fb0726489c62680c707d231ec0ac803d012946ee309860b195619ac513514f864a45ea5e2cbc5141d32f61e0914f244d118e2318cbd12b9118e341867b08c5450e0dd820104764a2a886c06d261916662cc8562a1c7341c0b6508b89524fb2810c72f02d9341669084b71889308e0448c230152184c30d908b190d308e61180a90112184c30d8d052042422e92b843f207f12a49134cbd8c26182c65e4d078d1e16ec032806300ae017409c8f991a0e0e3a810c0a90c26186c2dd903f087e0f1c06f838f211604e4810508b8152186c309903f087e037c9ed8444a07f186c341860b0b7216ec02283c1107a45141c7841708ae116c211816d0272121a682c0a90112184c30d85b90b76035c6818d05078220f4220838f0ad24ba4205816d20431a3c032806300ae3e64683c7a9071604cc9ca80fe9a0b186c0448d030c26422a681c5bb078e4f3a680cd291a1a12e46224cffa59e33c667884b3096a30fa678cd0b0972310a66ec04101e24b2a666d257190d32fe09c816c99331874348835906ca0c3262dc6130c3610fa61ec58d0df6154a611c08901d613d42548c23187a316c64380eb09ea12a430d860b0b7604cc82b8c99071e105ca048bdf029232b61ac91889933166c85b4c79a372137262dc0eb09ea12a46944c3d81d613d42548d290b2e158c6434c23811203ac27a84a90b76321c611813301be0f1c1c7845702d9308e2ac861b0152300e309844089eb3e640328100892f0f1426640899a0a0224a1c8089092e168c6804497892e316c04485770b1a50fc683449781121634a378089092e340c27a87f10a96168c02080e9212a01ac3f8848f011215dc680945126ae032c27987e90fd644643b7937b02ce308c0aa943289eb341ca3780890aee30f4a4387570ed6168c68080cb02d1125e2cf808885bf1a0c3478041008a13720a1c03f237502260448497195a050a044c08909ea341409b84a10ada144c6828c3b187a4b1c150867301c6050c367806705be1b8c66642df8b7216f40e582df058e51225f0c66924bd125e682814309ea0224341867b0a5a316c24b867317c231e40ab8cdd270a1b925f0c6730d0619ec959877f85d21b9224bc08909ea14b462d849700424cfc601815502b2503463c4497892e31e4099877f172b035c0b64ac5865e027a3bfc08909ea34142968c5b092e31e4601815928191c5e25086fb0aad125e6828089028613d42968c5b02ae337424b81551806340406587171a0604a41dd8d030d9e1a0c33d86e523724ca48f58c3d1932123c3bdd1e926251c5e97486e3187619cc9639339199a4bfc01082bd0396049c83d933b257e32fa24bcd0101961b3c2bf81611a064ba43718c3b258e4ce466692ff05420af40e5933b20fd050e27a80890c26186c305871708e22e5463c8143141e125c3bf8d010afe340c68284a10ce614b43bd85570042316c398841502ae19ac83d8cdc8eff050c5078b9518f2022427a871708e2125c3bf8ccd03963414296877b18b61cc40ab81550cb219a466e8c03197e0d34203933f273e33c40358c2312bf08f498644978ab216e44af90e3108a1f0424b8d011a0a25a43d385490df612b44798cdd28ea300a24bc9570afe340c68284a112621a7c24b477f8286341446f808909ea14b462d8b950efe31e23b2c3cb24a514762038556828713d40448143007e4a9c870851d094215b4288451d828602242148d030a3a050c01f86130c162b141e6866b0da6034ca5f8ccc8a3b2e5463c84f50112184c30591fb25d20f0c6818d010afe2f14369866b06d233320a1cb9518f2308c05e871708e213d428e80890ada047461e81210286316c81f8d048e9f04dc1e5851882870394038921520421d3c073876502852b165ca8c790e2e450c562895c972b13d404486130c3604cc0b690b701be03448fd843e958b1dec6824717811215c427acbe1172a341488680890e1e33c45f093310aa64e442038d03180600bc06184f50e4225740aa815b18b633743ff835f06c6308c6668cbf006e08f49b48ac489eb2f849988553080e300c061802f2722340c0948551091e1c5c04486830cf61b9427a9329038a326227acd030d0619ec37283bf27ce04d486687ed09ea12c42118cff096e046c61e4be197c2340c9788d010e2e443438f8a0f144e15fc63c865b28154cc638d910c97c3443438d946a8e2f1b3c88687171a061b4c6668be10e422574682871b06d60d7c2a98c7919ba101c9984be18e2e340c8868d010e421b4c6668bc50afe4f6238bd10d0d9e51ac38b895d17c23412978c72122192f162dc8bc4a21b443436792f1228625746828be10ef6) (ReplayFast.packedGroup 6 0x2ac92b92770b7605ac2548f990726489c03283e91a1648c49278c610e920554628416b812e030c01780890b761b4c507816b02aa32f425492570b763e641c9806507d209cc8cf87f125fd09ce9188c5e82d71b4c04b88632529044e2dd83c1244e0e3c2a5894c8123025c061802f177e022405592570b7612a47cc8393244e01941f49231269201bc0aa80910e92044c9278d0b0afe3422089c27303964caa055c0970156044c606815502b6318c67593830226025c0b58163005e05546908cd518c61ffc615803700da4da43a893a482d7044c044816b078e3e64247809705be00bc061815502b634846318ceb02521ffc9c18c2b19aa00dc1df86d30396442216fc0ab1819044e0b580ab0b7216f416f805f01c206c408942df812e0e2c09485bb011205ac1e3838f07d202ac2dc85bd05be341442981b1036e30346638c4f25f620f466692ff18621ffc41a4c4f90a616e42de81b100c64a22429c2df0156044e6069325012e02ac682838b025216ec044816b078e0e3c1f48f990b7216f40178cd325f620f46668c150e76025488881fb0122044c035806f10a6425407d80eb033645da429c03f18550b7e1c580ab0b724a946278041008a0b7c42f885d10a6489425b85dd1a063012627d2a5011205ac1e38f990b760e3c0558c4f181a340e9528097071604a42dd808902d60f1c1c783e90b7200bc0618cd325f620f46668c150e764444048811300de30ac3ff8c6299a7025c061802f0252114c0358091222232d41df937c989f1a3c2de81b7267a1ea40cc4c31805e025439f81fb03fe1d2483291bd189d20d6017873f012a1d240fd81ff0226419460c438b811205ac1e385bb071e0fa40558c0b012e030c6289111071600bc41a8ccd241e32cc618937c98a30244089806f18521ffc6304c319816187430585b924ca2efc15b93290466339c64f820311dd20d60b580ab18160e2c6668d0b007a025c061802f0b7602241e3838f07d21a3c7cc8043186230a406a87ff286e3184662806f039202446698749258220d43d44c31818600bc2dc85bd02261d240d88835836e07445df924e871716ec04483c7071e0fa42129229185105ae69080971a2e032c04485bb0c1602ac30d8417071e0f041d58393091e4bcc094838b09e61fb43f5876f02d63034686802f02aa056c01e8c6319d643349c181cb19a905ae065816a8717025c68b80890b76182c055861b082e0e3c1e083ab00ce01941c9848f0716072c66a85b90b7a4ca40d8933c88c72fdc9948bfc871712c441a92f30b7a0e2c0178463265206645fe82a10da6432241ac11b25fd0e2e09480cb25e643343f684f90716343441a8c5706be2f1a41ac6cf01964bcc4ae865910690e2e68684b1096e47846224273839607146689329193906e625884b7023a3102055c0970112340c05580cb1a2d02ae0448d030c26186c05587ff259a03e6022843e815703e40448d03012e4bcc0dc93290156499408392c101fe123c1c5827312ba1b3c0448d0324ee025c88f87eb09f2310c64f80390062515a139c09724ca49dc979808918620d7c1394c318b7231846278c310062071401c8741096212dc41e8c5c815706e404b82b701561dee631827382ae33aa055c60b03724ca40448d0324ee025c97986130ef619ac62880ab02523482055c6130c160224681866b01b24ca404b80ab21164cf483d807326f209cc05b507b983241ec60d508b83ae4bda628c1d70b7216f46308c4f0252071483d81b118a141ee018803b25291dee0dc82e912b9114e020948c83730224681809725e61a0c33d86e50ef606e44ae8097177e022468186130d22182c2de867b0cd6481415f907b043a0084039941b09ea0fa4247908a83731dec0448d03012e184c348860b0b7a19ec0dc86590cd6481415f907b043a0084a0d84f507d22f1c2478d1708a634820dcc0970112340c63181571a2e33ac1b181b88ef71a0c33d86e501f2022408392c101fe123c1c5895d0ef6318a1c5c0211a06184c30e860b0b7a19ac871907b240a4ae41c592848ef7025c5df80891a0649dc97985bd0ef6055c0cd822319d5438e010801d0c26182c33592b901b209f403440f98112340c93b809725e61a3c2de85bb00ca018c02b805d023e3e641c787a9091e03e4960904d03321dea845c6830cf61b9404b895d0cb2422c0558c271852307c3698452a117318462f8ba508a51dee5e38d2119421dec6224d078776113488384f28f271e4c1344d058192030c5fd4cd399961cec8888091181933361d983bf1a15332e09481211885308e25b8740982b00f401d8cae97c734146864bbf82522e8e0938cd288c700c40178bf68157025c05581668837032c98c41b98d0619ec3728bc71746289a04bc0890372106c23180d1012e16b4871409786ca341c068803f0d06184c30d868f0d22182c2dc85bb0cf605b42d7859b06da0dac21d83c1107a489c1c784db082e2f8c9bc8097057d2e9663086d318a92e8609f8cca97332e945d085df0bb62e62231c1b901120d941b5836d0cf61874348860b0b7a16ec25493351f324c6c1188067177d106e0dc8c23011230ac5f285bb24ae4cd48458bef182a118c0ac8365184106e66118089182e33348f48c69038a00c401f85b90b7a31f41de8be51906106c63691bb019a47ec3ba93d7186603a484a8073231e)) (q (ReplayFast.packedGroup 6 0xbcc576404d8b7a16ec0a1404b809a012c02780c501d231b405c930e809f03e402792fb168603a4028837d0b72045495283671866320c5ee8c7b096e2e5c9949140822b03e402792fb168603a4952811506da1a0c33d86e518e216e46418bdd0da62c2208ad2a506da2faa07cc0f90099013e026804f01f3031c0748c7d018a0db4661404f81f2013406280bb183a109402781390796012c341868f0852138428984a1198d03e61b6804f809a031405d80e9182e31b4214842501d250dc5ee8c7b007e30cc028837d0d061a3c2dc8c8b09c212e45cb914103a604dc877404b809a03a4025804f0b561674643404f818e03a42d68c7c80971a0c347804b0ad2136a025c04d01d203e408a804f0262012c61985a5188904c664185a51a41013e028837d0c36182c2d18418809715dc06280bb01d2012c02780510b7216bc60b8c6d18f650dc1b884b717ba0e6c5a28b970f860dfc3f484f2822b03e402680c701d2184c30d8c7d1a2e163c21d40f98aee013405d80c7009e01441be861b0c162d0c20a8c41184e344c21a8d1b01f21ffc62f40f9896a0144072885913ea0dfc4ea404d809a30140748bf501f22fbc05f811481f303a45fa8425027501365f880e917ea013c02680b900a20df430d860b026603e425884b9096e3044605859502622fbc06080bf180e2fec1e5874f0a264a9436784a117f2171420c846f0cb24c7440885f2826303a45fa81310277301c066811586da2fea07cc0f9180e03345fd80e906da2fd2089c13326dd03e60748bf5022603e41ca86130c361564222411380a20dc45f887ff17e6039408940f98b323042074c04f00a2030c05e80f901d22f2c5f7943717f2109460283710b8a04545f887ff17e60394098839b0ec24c02098c425180a12e42148c10822b03a406180f9017a2fbca1b8bf91796109460285c5007e0144341868f0b7204b408e842909ae43bc0e98bf70b7e2852074c0e9083600fc03992cd08a6032c0748c4101f2106ca1b8cb12666338405c861d0d22317c189815702122414679410980e6092a074c051017a04240748c2506e203e42de9205183216fc02780b90c26186c2228115008204ec1e585910262123c0348385039e1eec60d87c3263904ee08485bd01f2481405e8c1901d204540208c25009e02e409d816b1836073c096806882d701441b885bf263a1f143b987bd03160e14150848f101504ee08485bd01f2481405e8c1901d2045466e8c2500a216fc30e86910b72117422f813b23fa0d6c60d8c2106264c742e287c513921dcc0c5831927a904ee05e81091852014407c85bd240a30642df86830cf61b9460f8bc50da6058c4ab4115817a309402885bf0d061a3c60981150796117461484dd096e2e4c0b1893a822b02f4609805101f216fc2dc811518524bec25b8b970b8a4a9460d4115817a304c02885bf01f2013405c85b9254a306c98e85c50f96231c3c0813b2456307a089c04b009e044a074c0f9017a0424341868f16860f0c2118c2b01d2136c2ce866924b503a605e80f9021201442de9205183216fc5a183c3084630ac2038c2f0962012c027804d099a30a42bd87f1091e13cc09680e901fe1fbc25682a10eee07ec0c64109822a4ecc01f8cdd00e642540718109188904562de80f9240a01cc0b58429084a085c348867b0d061a3c2fb9437009a02e4028837d0c2618742dc827304961c4c18a8471016e08dc08a90190b7e440498e8c970b8a1f2c4e48781067a06a208ac425085200fc03990950d061a3c50085610aba27d450584d7022a115c877826f23dd092e12580b684e74cfc622421781f250dc02885b9196e329468785bf0b8a28520b5c073007e4254071933f0211044e9e2810c82130424025804f00a210a42128d011a1a04341b893c481f3032406592e51a0a330c039933f198d025e0db81c90396071404b8cb88113186c30980f880a302245f28050815716f499292052679025e30e860b0b7a324415a93068123034ca0240518122014499491fd2679024602880890156495c93b80970b76024468984a9266a04d4605923118c24f243f88c42812302240559257012e05ac04b81130afe014404480ab24ae49dc04881b902520b4c2dd84a9266a04d41c98273042e301c1f482df8e76444416f4113811202ac2dd811307d212a41c9438b8c26186ca4141138156022492b927700a202440dc809702520b4c04492570b76044c2478f99072601942058bcb042e1cec02991110fb21134603827305bf05548de4217806200bc23141b9a3fa3052089c0970252022492b8113042e06e422687d50fd613e416f84a90b7248345b842df8c26186c2c6843a8373022492b81b91a11085e0449257012e05ae05c841b179601cc9db4113825213cc3f487c30226032c064841b1a12330c1ce943724a1044e27987ed1a0e4d9c6844091811240fc0554051811202ac25480890156044c04886830cf61b9404b8bbf24ae49dc2dd8393244e102c6058c0717fa1b4c2bf80cb0fe2301401e8c0b0d061a3c26e8bf1096e22e402841138c3a182c2dc85bd036e07240e581c5037e32e46498ca9032e085c83040918156025c044816b0122055462a84a901d613d2048c0890156495c0b58091012e030c01786830cf61b945df927702264f74667416b8122025c061802f0d0619ec3728bbf0112) (ReplayFast.packedGroup 6 0xfd632183f48b07489c2c149f5907a10fa1ecc3d906f5279607f802703290456163811493c30294053802123b124ee01780331b561b4c6e4492d9b9617146c9490580ea052247cc02f006236046c284b71a85232614e83de85f719d417d449588ea1252463c123058a21d49d490549173032408a48af8de61bc40a648ad824a308a452c2012005228e10081fd1a5d228610081fd1b05227e11881ed03d60522447ca9306820cfc57548878d1a0a7414d81eb11a921e61e590ec90eb048c085482f8aee20ba25dc3bb0975050e09c8142835302fc0d4411581ca04520d1c1bd0345218e31a88a48fdf19243f747e98c421fa22b1c0810ac51176345845c90a71bcc47c412f825e05b21f1c3ad27710e7614a839c810b0f8c04241878492061a3c4c5710f1120d62489190857f124415f459588fa1652005c0390015208624893fe90234e8482947ef87ae516a3f6c633280d1fa630891608f971244a5d45258dd214923e2c12527bd1436019850c8f772d7c0284793892220823c1c1bf0f051de615e8a6e8b4b071c95f421984324efa2ccc6a323f1007e01f8045087a007c2ba83e1007e011421f86491122193c44585d9110d007e44f803f008a199c21e8559202e007c2d285991139169643f887900ae016c367889d0b4a21ec28d8b8f0d364cbca1d900c8b4b40242d2832710ed1dde35286fc8ec30c9c804401f803e11f42ca90ab110e22442f28896803f011401f83d70cce104400f805b07211d263528057008a010402d86790cfa1aaca5946678c12183c21f45f386fe3fca2e5c3eb1e65169607388748b331c9444b4595808a010427f86c509b9164609481270da9163e0228041090a4e8a2c1c457225e10f48238a5c8ac707d49904439887210c431244f989f22e3c50784e513f113e64f289e109d627aa0a1d0b70a31044e09b811302850b7e01782de89ef0dc41d6838489eb0fac9b844f3876a00cc06581270e75133603a852d02951266379829523b9120e36c86df01e9118e1e58be088bb04dc24c814288a74ea4088444d847a08ec7bc44379c1237f411c8e208837120c822440b84e2474c12c9081275d0e762488329057d0e5e09281231f810e0e50989b1067a271a1b0c15506c102d6092810c810b07cc05a808486cf0d4c8eb4361805e030c9bb435d9bd608fc777435b8c461052169ce0d04763daa146c28d24450ad629881508547108c2e7421b8516086a139c72d0aad09be23f85410a79093633788168497157489642458e861cc210fc3d70831086e2da911c841b06146bd409384023d1a047c57123e101262d68eda802703140ff93d50ef21dd43db87490706004c049404786e2014c28687cd091e48cc1cb400b807600dc7308de5008e023c1068d55043e012431990651ca2061c73681ff1146228400585bf1d261004744418781a6523a024ce8f030e0124749803b1cc2087c8328e51041a35541f585bf1159012601d8e61043e011c02490651ca208346aa8e8f0786199c91f8e6d1d1207fc2df88a0809300dc6f28e8f0092087c1068d550076398474790651ca2002c46488af0b7e086c91f8e88843f08346aa80471d1e18ec31a821f0786086c749800b115d087e023863b006e3794747923f1d12012402386350c7608346aa800b07d622ba106c047006e379474784251d26087c31d82270c6a3944005820d1191087e01b93791bc9086e1e183c11d260fac74442178f2605a2047c03b1cc200dc6f282491cda011c3078e8f1896312404793e10c6641948f78e511aaa07fc450820d8b7e061e74480b3878248fa047ce8f0076398401b8de5049239b4447865b009310947494047806e379402380b3006e379402380d51d26033c6aa80d31cda017c01d8e611d1e06b40d9923902f2172c728822f0cd607fc451800b8016196c73640479d1e312c01b8de5008e312421b882c808f00dc6f2803b1cc23a3c6258c4904a20932005c03b1cc200dc6f28c4918963a3c00582450499002e32c803b1cc200dc6f28249039e034c143800b06d239d2005c2211aaa087c74080371bca07ec00480470092002c3ba8749011e056c1b68e4a80173a3c0058c4b189207ec10b824d041a082c0c3421783f6087c10d81879d0239441518186835308ec134418b8cb60ef48a8416b80be018c496809e82874804248938e822b048498541138932129434a40f9841e460a027c5570b061542025c0e9009e30cc0258c41019a0db461b404b81f203a40278c33009602e4341868f0d2219ec08a93b3080e47dc3d38553022617da09dc60b09ed04560278c4481f303a40278c33009601441be861b0c1616bc62080c118264e7c2d38410809f013c07c85af022904c600e80fe822b03e42b1804e8213331c05f8c2a81f3012c02780f9021202e4010860b0c3601441be80a1082204cc2d3816c821304cc34885bd0cf6013407f8109240a0d8415f40f9809e012c07c804d06ce04269a58c1d0182330a07cd329009e012c05c861d00420d741b39040809f03a402780f918fa03043ff8c1681f3012c02780e92766321a027c04b01d201441be860b0b7a19ec02780f9009a305c05f8c6d240a450450d87a7095a101c1b186fc81f3013c074804b00424cfc643404f81d2313402580b90c3a1a4463e80c1019a305c636943726f24ccc63587a718e60c4c0848c770596))) (q (q (ReplayFast.packedGroup 6 0x39866c180cd018a35ba648d141231e25d25fdc05104562fec65d8bfd192139461e290dc944328847284dd78396375a4dac9b50bb226ca72cce870b7e393a728ca190bbe2852510c5e5144138360e381bb1de1376601c8dd882f705ec0164ddf8072377a6bfc0c91afd34be6978d7e9c1352ac5074d2f819a34ba3cec06d20ea1e743b6826725cd371e32d8dc69c0b0ee41d98f9c9bfb05dc0cd8df98b7a1a526f8d07d1a0537ae0fe89749bcb00c42df83b925b5377e01e803b1cb1376601d80371bb1375e0e28f4a97a700e45e94a35946a3b9a6e5c039024a17c26d6ce6507d6399a6d5d3a7242a355a6c4c57d0afe3e9a0f7c1ef03ce065a5e9c0371bad17c60e58c7e8bc717c42f485e317a52b4601f8ad0885b10b48b64d839b06030c0658d9e9b0735940638f069a6734cc6f580bb1ac936066c08d830183031c0608d2c9b0735bc05d8df09b03030c06580bd1a7135fe90b92131c0934ce06180bd1a65087e10f846e9af70b1c9b64d4383e6452c12e4d35a38a09a2697c0bf1be1349e0ff89749a3b00dc6ef4b3383fe2cca68ac0bf018a34b2456c03911593216174873098ff0efc9ac49ff954e045a4b0c0db08dd231e07288c6928f18cc4b04441888227fc63f8c89190a1bc42bb86ed2721156e2af855b128d27fe37886ed0aee27fc68e857f1a4e4e4469549ff8de21bb42bb857b0afa34bc9c88d14920727fc4814d2f8afa346230ac34b06dd1106099861f0c2a110268dc33d067e2a0a220c4410aee5202687c6ef0de215d2685c60b0c361052646c2b1022532166468579190934266b881591d3d341e24882b30d2934166828f8903823d2a682c1c3038e3d12681c1c9039606fc7b14b23837e072c778479f87f2028a3cec165223602b2085c249039e06b200ac1c3058a2c8c3ce879f0eae1dcc00a810a98374ea416e482f88ea20ba4cfcc1b133d2a4e23a8a9299e71b2c26e4ce196ea44b468848c9868a45ec42992b51191282e11d8a0a99a7039c4b349378aba24da661c4750aba17e48df4cbda13a105265bc3c708dd32c61d293cc95bb38cc56e8de2992f0ab48274c5fa13a424a157c491055d315607591f298a300fc8774c4f878e497a625c1750329312633f8693095d30c630a861f087d30be24d8550984f01ec040825e98470efc094857b0e81000601c800f22560004399474b877a113a1ccc3ad06e24c241cc87cd0e9530863e380eb0266415c8c48904983726dc16b8a269827018ca5e4b51804e00840fc47dd957e1f748fc4ac989ca2afc2af902e94cf139455f855f16a1298e0118ac885f70bec4b9490f82f606c2483c907124e0cf448745f5a28e17d41d44a61827e272a4a1c6ff14b2250a52dc06501fd250e52d8a62927324e42b0894294b329842ae855f14b12986533855b14c1301e01380fe95af1af435c86bb15e52b460698068938f1c7c2ba48d991b253144e3474593e21d145094acb87ae193c21f4a81867e2a02564c021053d2b0e14586bd237d169609385a483cb1f443fa873903c928268178b7482ef05dc0cd48a19142282252dc56114b52b0606a915d068a05324ffc9ff0aba157c56049ff95961584561490395ae2b442ad8ac88e8b1d144ff40939ea2024c0fe82031b49024e0498d8891f70c6418e8903067a23ea51dc975063228ea5fec203166716fc4ba4b0580c2019c1434aa58d8a2a92573c9b70682263a504cf4f03fe36da451c8a31bf207fc69a49f193e228242ad89fc93e3157c2ae89f092ff184430492c48657265c1a0897e85f70bec1954aa1806600c40178d7e95232a445998b0506762a82548cbfd15220d045734bfd867e0cf45424bf995d6269a5f9c33d13292bae19f833b13790b3635e82cc948b07048014a358b7e3ca2519c13f152517d6014802b053d148603380630a2511e62df83b90be911de12984210c490cae522833b14690bee19f833d14650b5680787f5027e4fa4290860505f50aa6248829506564912146c31b051907961e8862908922bac29141e382fa18920c4c28b0d7a1b9c42288430f32209c80782a7055211dc23c908705aa078c0f2818897e3008c02f81ac97df1a54257837d00a12f6e91e8bda97d71244031938e97cb03ac0a54be18d36435a5e5c1eb204d2efe6d6815b1e292e5e4a889670892249a36ac2d70d6e1b525c9d0970c7207ac1939293283a0d5c814420783ba081a5b8c71b0e4a28ba5afc345217d2b6638d87250e4e287650e8a2f0bca28aa55ec54706692a9e032919a94f72af456c86a316f51dd6321863f154d040e9d5853d01de040a008c0bf0f221e343ba91191012004405647ad8f5a0cf41a08a7a83c3079c0f041d783ae07541154b45857e0a5c0d6421381b6084c9c09122821f00e408783b122652c46359855d0e012c2e189926d0d220a7446a4aeb8b0a0554a26459181961b542c8918c8bf317f42fc93f695270fd42ae917294ef0fd42ae947c94df15741fa87050e0e1fec8ef418b8392062a505c1bb14ed24561628110904b0cfc8f6480783e20d1412f46018d7a0fd43fd855d0dce11d428f85fd0c021c24412884287eb157442487050aba21245ba91db07ea282c39388490aba1c1440386bb12290fd6393855d10920fd44038b0a94171c9c50542fd852604fc17e4a0b8aba21248f288071621245689e8af6920323cc48092871229) (ReplayFast.packedGroup 6 0x2f3c59780e71601246648c8239047a34c248cd0151a6d243649a891905ea243255dc8450f322aea711c3b91c4535fe33186248f3f036c3cf42af853e0abc6bf41ed9d0e08bc0f68e74a4530f2c33552258192030c6d25223a4463c2c0628d72a44703240618da2a42f375c95d8d02879304dc1e484a30a35484e1dc80509607039c581520f807e011421e520d9396263e19f898ea3f718cca3b510d8e5647ea54fc23d2219207e40f8a9ea3fb008ca5451fb82121c945144f638aba280a352c90f04c5195632a81f11ec6098a19dc6a50d56146a084c3630211053e19d89c8821304249cb814e8c3f2fcc1a08982829f0d3408486fb0cb21b24809814f0e611836306861f08290abe15793929b5b36b46a351ed8f860e6a8efd0770aa1474e5dc8730a37b29f451651a3824205925e6c0e52601289694d8a24903f2f445988ad5103e2f323c1d0130aa105c60b8878283473a447de81a31ef9237e46f88e311a6039c468410d9d3e044a084c10921d22882084c109263e0432443c691110d12ee2bf84ba9d3f19fc74f50878d56477a781d1a323a52fce19d8bf2856b020c15a41a9837606a2556c07d155933e606b8f02927f3e6460148e98c26421a060c0cb0181118e2d4846288bb1a1422e480f83f624fa400c1e7101d0b7e06182de831703340c545e18de2510a283c49128810426282810d0a0e1b8c1a6836500a200cc32c8c87198e335467c81c9024e0ee408480e901aa10945318d0d07d223a2084ccc70392014401985b9021230ac11e80370bc22002086c4ff0dc61b14258810c9dc73b8c0ff8d66a323055460650d9a37a053279cd3811e71323601e90d8821b1b3c09b87f1240204048368e9f0542038c8c88c8d188e335c091810d038e4ea417148e9807a011a473c8f311d2039c47351c9847a02be05f80af20f209a2601c61b180537c66f885e6a37b1bcc8e4514b80064c0282fc2c50586397a80ac23b1b1d388e1d98e229e73452c04f4e9f8d1a1a447f942f99462264c17c89ce966f15d4589c3e1275529b632b90152799250e4a18a5914d92ab6128905e911f223c5568b3706762c4a556c88f155934ae02f819696bb3a7c5ae4a53a43e4e7c9bc83d714a52be60738af8969316ec2dc861b0c262d224a8cd2923da34ac93a45c7a73e171c9bc4941a37a3b6249cc6090c22096a49bcf0d0cb63ce22adc93712a2156c4a049379272156c49b51f99fca3b740ab8f3ca3e7049c0908e728023004413451ed9ba63b740aa8f3ca3d340a48c18314a3bf4a4c67291eea3bb42fc32d9094a3b70b147304d6183fa08046b051d999da055c63251d3a47206d414b82bea38b03ac957829502a146f632d8eb8a3770c241a551ab93062fcc4c050a3a1464eaa2e5c5cb1ae5438e13390e282f701149c383a502f5466e06f924295af18fc56b881b90361972313c6270c5625d217cc2f9063a25ea8c8ccc9198e044a871d0e312e929768149183062127d61eb8a5d13ea104a7a3c0d522b92d765ae8b569e074c1493549f39e8e27ca770cd651dc23c0c5fe8efea31f40c495c518d8aa6155c881c47f0a7d34ce598831b15a911de23b882c831b440c0c64d159a2a34ca8c5c835029945de15c92a2a2eb18ec408517381660dd421f516fa2ba10fa28bc4a30a2d45860bc81aca29718ec10a8624a27b462c60b4e6d9cda34560648d14a25f18ec1184d7f83d208ba697cd7f1a5d07860f09239045d448e7d09123017e3892505c0bf14153d6e01980311eb5448e8298fa0a23f05546e6511d894a3fca28cc05b00ae146288dc0a104524e02883cf0b1c9237d477c8f190476068a7b3c21d2835298e1e5846e889b298c4114437889a10dc7b38f9aa01b1c7c39181372019175e21a82490bad403628c916f201943be07f938b0042027c86450ed906a3a3a46dc8df0bca236a84acf97212a3c2a871c5d911dd43769fa9098a0a73a447de8f7d1c4a3e9e091905286b718441ad4f9d9f3a3e9c6dd81551d913e9e0ab8fa6a1b300e474650d792e2099c4c050cb8c16186c20850c98c16186c20c509da13a436473a50bf9e6e3f740ad8dcca12b056c6d1508b918e3e5a843c61d26053d9e11f8f66a0ff14b42a9507b84763892829c2c71415411e46c8ec898d70d343894af38b72322c6388c7b186631ac5ee84b9058e2bca822c1372461347601c8d1ca07f00f401c8e429e7f340c6ef873e9b3b00cc0178d9c8bcf072c0e481c51e7d17862f085e714292bb618d8aeca04f019c93050198ae2154a806c71f14413fce08982b11d1d3e9e0ad8d5e9f3b3c946b981591d41254e2f385e112a5113622684369f334ba462d4de9847208f46f44f6b80ea106a7b4c12720fd3d8e0e7890e9ea3182c30e82329d3b35bc0ac8e9c991b32349c54f4f8c3a08b2107c20f044218927a5c60b0c3a08c27a3c01b02911b6e36d80a09e8b3bfc32d8f209e67183c8d54f298c1245d274fc5e50bbe2d4a4b1c659262a258a112c21104493a3e09b9152873301445ee8c1718fa31ec1cc8bf4882f18ec20b4e8987be10fa737ce6f1f560b2c7b44e878c1e513a73ac02d215e0dea730c127219537e60cc923b1bf135ae6b58bfd1e51360e6c18e609a3b00f468e4e6d885234ca539c5e514e5399e0db81b31a05371e7898f0f1dc62ff46b34d9d9b8e3672732c03b007238da6c1c0c91b05)) (q (ReplayFast.packedGroup 6 0x68e398836f154e313c862923083430be40d087310d9e34dc29a835703f61bc414d863b082e502493a8d2f01d604748ba93af0866420468183210e96068c1509181213a48c408f920b0cb634d47de41a381d64b7c84e816f2416196c0d1474ba416196c83d8f7c8643340c0758d2f0c7650241f487310d9e07ec19082a123024274918811f241609b43c887970f421f64171874b1f790c86681811d01d634bc07f811f1afe482a14dc1a11a6e0be439886cf0a660d5c0fd86f1023a296c150849105364314918806300ba047c9178d8304560acc0c886950d8606c468183211b3a482c32d8e911f7a372c7fd43219b06482c13687910f2e1e843ec82e31f7a3ee46d883eb0e950a6e17c81a10e620d5c52d82a1023a03ac7fe81fb01660a6c6c18f29113e48ac95682f1068a3c0c51491dd0642254c3d9839715ad0a6e05982f903421cc41ab8d3714b60474075853503f64e7c482922f00ea10fc33393cd0536017c32790831cce381c905865b2245381e69780b324160e5c6bfc26d0f22414c44683bd1e7d296e07592df01fe431452d806300ba0e3c9178d6d8056309e0cc822a910b08c40f3834a83430be4398927d0de2068431d83db0a6e109ca6392730695068617c81a1154e48c23f6c0db245d068661382f907c22a9c223833921ee43142ac8429084e108c8f080eb01fe313c96c92e31a3a0a84736822b1eca0d149569239145228944da8d6d110a262c50a81a10fda28226b6c5d91445309e17c873097d749945574be9936e0cf44e54bad84ca34dc2ac8b5d08921f52592d20d14552bde80486ab22e202cc3334829a41620a41008d7f1ae52b5e5788f3e9053374410092091e111f563138ad68c871f543218af70c7e2eb44148b2509ca2c725d6c63f105240aa59acdaf1aa20b1c6c84643943e2fa4321882916692e2e5c580c9017a381a5c5cf09017e37ca582cdc11fd22ff47aa4ab39fda15ec796432b86561eb45594af7971613945d64af1805e24b44444a458b8a35b23f6c7ed1de217c609585f08fdb340c0948c7f1ed91f5657b84e515e1172e0918e46897b1dd4383434f960a497a17cc2f9216a0d3c3f684bc869f0be485a90070de20d3c25ec2f9200e12f469b8beb216a14d47fe813d2802309c85f811d17a215fc7c8811d1c92049401c90bf1ae6031c01783bb0c92401c0a281470cb24ad40168a4506d24ef478c85cb26d21f52522cd73005e0dbc84a9177040229147754f91a00e500485f8ffd027a19641a983571b0642540e483bd072e2f442bf8d731c9200bc100935c97a32f440ad8f3a984f1c9c4704beb868a09e48d9891da09e0dba25ec2f9200e051437884bd21820f844f744bd897a0be4803929708521924395842311fa4b7c41a87cb293e1b3225ec2f92332108c395846508be192425e48fd83e20d147c844bd8cc6401c23f8145298e23f495542f985f212f45f587ec8d2f247495c45b7850247ea25ec2f90b6e12f434b8add93c23e722dbc5b71a6e0be43788535184e09e49f0940128562b741b746978e4e1cac34b4c2785f250ac0758c269a632ea40fc817d057d309e37886492926199430a4beb8b6e0a04596c649278d20ce17382e508d116de41982f90de20f84324853d091a16dc33185e08b6f1a14232845f020a2fac03482e70b6d245e1e383c306f520ce32492508b6f0d2c95544bd8c920f8431a883285f311fc92d82f90c66407c25e945f28124ae48fd44bd88b20be669889171a6e14d492d86f10c920be413c86650b6d0be692d891705f2192423f948915ba309c25e4add846e360c324813d0e561c9c32c86f106a642cc34b8397217e4254075949302921844915807b04ba41940e483bd1542454401c803715b916de9d086250b6e524a17cc13d0e4e34dc2ac82f911c125a61c780b300c245ba48bc6691a62496c8cc8b2d0c96494234bc9170d2e25a2928c6f101d6198ca494b2da51212448b883c701fa14d4378864908ca2cb492852898a6a1bc4324904f24a30dbc33189ef24a24e842db528584ba0d2a935cfed1fd615fc7965265a21e273a930c3a51ce9084e37885371a6e185c109924ca4b718d4378864919a634c292bc58114591cd69af807524d1149e31f87350a4d49463248810a47f402431892930c1e182484392d312c148f67248f35096e3cea919c0eb245702cc7b2814925c601ec333511587c214f22a2d007028a051c84e9171256a1004a63434f8a8a4e241c4856285370a6c95a904b230206441a79282a18b1a9c8b84397a3e60e5c72450ada8a60afa80ac25903f13c967f08f250af63f927fecfe11e4a15fc7ee4d379ffa34dc2bd857d1ff53ff679d8f3d0af23cda47ed04d20ce20d40e894cf0d9911a623488fc88f3071423c4d7f8afe373269bcffd0afe3ffa698c47f166e14e2109c2131e65334e075949299371bc486245cb9e6e0eec6c0843f074a20f42e5844e97a33744a008eda979f197c1fc4b0396062cc24f7c65f1afd0bd651789d1137a0bd44f7496b8c6a42b2486c90d12d52e1e07382f5170d26164c2898105ea260a2c0c581139d2e860288de50a1a326a59cca07139e2e844dd4aaf955e445459c4aff95fe289a5e4cc8902aa303a24fc5510aa6127c3a14b2d85ca01a257fc91319a624224b6cbc9165a039c57f46978d2e25b2581cb0317a12cbe88e92009603) (q (ReplayFast.packedGroup 6 0x24c2204c40920124b7a3cec96315fd1e5e3da87548c870b143e2400f824a190a000c00f00021ccc3a8800324211d2e0e5924e8e8f13ac49445d781b6175c25646f591e613ac4754643825638ea2f9c03300623ba22b2cb8b1e1237cc78b8e471f4e3bda1f9c127024239c20b8c11d02e106861f98e2682e30684070856508660d5c1b4817113e247e474b8fc5058a234222fc45f1a31175e8c183f88acb068407084331e4a15940b889f123f20e4c76e8f3d1d2e238c17988b911a60d0495488ce8acb10cc0d080e106a60e4c4f891f91e7a3ffc74b8fc511ae213406484e9038e4dda2a2d1d91911117e2bf8d22834342cc07084331e4a34dc62a81a108be05c42a292ab0e620cfc2b2815b13e23cf22b2c6cf0ab63a5c79e8fc50186072c8ed4545a09e20cc642445f88be3c920d0c0e1086634dc62a8f250342117e19f8d3701d60d4c1ab8ac1072e488c1c988af13e2052c9168f3d1c52020c4f7815b0f3a23720d0c45f25560dbc5538731034248c222fd04f190a0b94226c45f08ca419a219c0e10ae9105e32c873087e738942bf8df487273ea47d2857b1e150cfe6e98dd10af635ca19aca451ac50c8634284ae85db0cfc42041a18d4e313c93f40e181c20bb40d0901d059e2b7407081a1200e0c82167c2cf27550be623f90d129110bb607081a119ca19f488a41a185f21bc439881a1190a1b64176938a842741d43a3934e83430be439880e124fa4452070c0e104260e4c20b835307e606841b48725066a11320d0d42b01d6325c80481a10c220d4c012830d0291105e10980e10c8250aa1c9c393042603841a983f38eb2413a1c9c21306431c9446f429b855608aa109c2f901c21cc40edc2e9209d05c65598fee81c304f417c80e10e4a084c69b8ffd0ab214d414d83f306de4efc1c981db15b2051c0a292b50eb24f8c0168321217e4b7c08e90570d562bdc8798c1317a2092411b857f1df248f477681711e690c8669b832122ae195c34388dd175a175c658432184ee49aa0edc0e104260a6c17c83f306de151419081da872718dca2f43219ffa4efc85f80eb1a6e14d409e833515be04740a4843325be4f346c0802328f20a84913942d17a22a842bf841683b70be4070872504260a6c1f9836f04ca49ac69b8ffd066a1564a1881db0aca51e41c9832112b624d45cb85f3124d0c8631f8321108e241c40982088acb124446988fb11ce24322a2cc13066a48c220bcbd30be2371a1f9c72506720d5c1f98345066a105c226c545086651e220bcd370ab23ff457f890d11ce2dd4421900f082e51e4a008828882f124446989010bca28ea1f9cd3706ae482c29985350e4a0d2c184844d082e15141f992de8a8b3ff409e94011052293c5e84417919e105c46e444d8de24a4c80486ab22e22fbc57b860901661b348ae896900ba00ac82b8bd90ba510ce24892de88031594524831f15690cd694990090d5648cc8b8429b81c2190419a92de8427084c070836f05f20f8414d8147028a4ad4016848b122e497c9498274864344b455f893c84270be41f080e10642084c1f08401200209d2200c30907c2109c87286370dea100413a441784ce25d42f288f288032a9c8b881a120ae32dc0158d2b057d084e67286390cfa41741ab842704250c8617c80e1053750c40d08275a4624b7c1f98aa683434a4c35592e322e10386070829b06de34dc29a82f90e62068413a8147028a4ad40168321277a304c836923120ae43cc8388619087d09de13b88ce8643514c8ab42779216238a13ac2f90342038469b8ffd0e620a6c1b7926b0a6614d4378840104ee09d432b832128621bc435380eb0292524c03d863d0cce457c3d491650899100693291d105f50a6e070835724160be414d83450342100420b8a2923ba4f2c3dc441785f20684070873105360d1418483572416100441186c3145247743dc937900be06cc3a589928803233c46e826711e90a6e17c81a101c234dc1ab85350de20d2c32b873105360c8656f93cd244e03ac4829493082618f214dc6570d4e03ac48281492926020403d863d0cce09744fa85cd0dc9076e4848913067a259a070c2f90e620f8420b81db06de0be40d080e104ea108c21385330e620c8420080eb25be0a6c0a44321828e051446492b5064218f2200c6f1218a03ac627840129250386398836f01c20a1c609945303a60afc82b41db86ae076a190c02d08020f620edc2f907c21cc40ed84168537008c0cb90ac83b7068417c829b068a1cc4a188427064210a40ed861104ba419439890ad25bd076e17c813d088e0ce414d83450ab21cc4a188427064228a421189d703b64ab43218a0914490c8637890c501d64b8c200881085370be439883e1082e06848dd8321057e41941a5849105420c2c0a2814705f21cc436790b30672111c37885590852109c40884230f3e18f495685452462208408f816f0866289414d87971fae2e0c4c647979a2a340c68e8af1220e28240ad8c7f1b610a6e14d88ce8867287c53a8965212a3f5c100892c86430be439883e10342105c1a581450e621bc421388110c7a100486292de8537438c3ea41a3962a2bb4190833f14f1068617c81a103461cc41b7827128a6475c5f5926a83470be40d0873103460f6c14d8417a4fa14da14dc2f90342068c1ed86f105350c865768ab0853718ec213909319a5) (ReplayFast.packedGroup 6 0x2efc5ba815b097636ba5bacd671bda3bf4789820122252d065a08b74890f11f42434b039a462c0c6b34d2382ae056c6ac4b0382b23a6a57fcb03141d200e54888030b091eb611c8afe8347223c3d681a29a3f096451c93788f5b0b5c3d6401380263c7a57dcaa11a2a376439f8afb0f223664136826b114608ec6c681551d4d34666cf8eb502aa3c1a637ceb702aa3682576cf051aca3c0477e8f091c723a64777802f058606f4007810e956b3f6c5768ab4955f003c0b08564952b47ec2a948fb869a23ea545c0371a15004e7798ee5002635a2512c6591e62400c6378c6d13dd20a631988290829200e401883f1516289455787031529342e11e915099d3463c1b74ce3883a1362114c21504521892584c3bf235d171e20994190b8e509a000c2c500011ae635986b9161132c67cd8e211f6a3a0c4868f7898eb3b4462ccf2d02aa370a627cedb180337440aa8f3a97a318e431b9400976f0eec1d78ff88987132c2614bad80721dac3b7875722961cfa5cbcdf51df2392478c890d1e152e4e21284d89717392c7868f1b1df624346fb4b898af23c22587c6d328a913d61de83bf07723fc2004c03b007200247268d451cb613d472b4ae98da63c224c7cae9131e2c3a5bed0b9090d003e094800e96533c8c5948ec696f33b340ac8dbe855f0abc34a4b2b96563e525bac3b71fa12d1e01c80371bb92d061dd83b51fa52cee59a81551d9e3aac1658e3091431f6445082fa949348bc52494009663315c6394af79f5a39ec7c98af71c2d2456091891496573ebc73e8e19121a3dd2594c1551b712c566db8ec502aa3c82306c8e70c1a41ca57fc23d1bf52aee55d8e9d02ae056c6ad4abb9b6e3b140aa8aba95f73bfc76f8f1f1bca3b9256ec7a715b92be602c802c94df07945374af7921a3dca53ace1b14ea39fa11fcf771f9a08fc70d4af5a5824b1c26d4487820e0414900848695db15ec2bc8f2095334ad454c49079d76241c7d54add83d618e47948f330c492b5e7f184b71d012b5695b8e0095a712ac56340f981b203e49374ac78266454a560c13327152aee79b86fb1e410b5616a88428dab13ac36a4ab78d422aea246d2df020a123480f4ab59fbe15fc7934ab3863a0b524fac9f5165128fe51f8b2a8b231f7c2c840af847602ba558d3eb033128265258a09156d292e18f831b14950796423884303ca2122372c4e30dc92aae25984b91cf929e663a8c5919d205542bf8c01080e338a53acf97121a3dda293c47b0a4d24960528925014d29ae7858eb902aa368a52fc67f28c9296ea09815702b6355a52ccd571d660fac75a4a3b9b2e3abc0aa8efc8d771aec51d4a4f958e0c7c52f4a4984fe347a522c1ad0ba1031e063919e947f039c57d4a3b8d661af457a4a25a21e2aba504c31b063a28fa4facaf9176d27ce7ec8fd5096a39e24c2d17d230e20d24b6c64f282d1206240919c8bff0ccc2ff48d38d06234a29cc04f0a7125a6053809f0bae49bc1fd863300f210421fbc3f713dd259e8eb8b93231248ea4b1c667104f04dc72846bf8d7e0a4c413495b9e6e447c76c4935926a321a4a9c6f321d9253e96b8b2e926b4644631432d865a47fa498c1c71a6920961968ce485db209480882ec925b42ac99749298a924fe2493d1f91a524472489cfb712263a1248bd0f9245e028403c910292270b1c7bd490d817e3e9a485c61316861112058d08301610bde2a382f690eb21d47c6490987be39d2167c547059d241e7058f851f5a196c03849019202446c0534901881e3ce247dc315066d185e378860f0c2e0f6ca0f48f5896a12cc72148eb80da450a473c05106fa342a471d2a10a79077e0ef84ed16f1235e7a58d070455077e0ef8b8891a719ec348868f17dd07560ea81948f3f1e7c59d84ed168d23469548aaa919f26144c848b980a20df486448a583ce4b52444c67b0d061b9243acb7d1e9a349c6da484d838e2292420c175285901c6038895e885f41642174833807200dc6f048298c1e185c33547358e6a268a3eccf531f9236fc5fe8fe68fab09e49de47b39e524f1a3d4c6110c3219aa19ac02f066a22223cfc4eb09ca2d023bfc2c510e91cd64bd8319139d0bae07082eb0e8a15d469442eb81c20bac87086910cf61a3c344868317de16f496f942b2462509415f42eb80a20df433d860b0dfa1a0c39a90cb2192251c04e84550e620bac3724735a1c219ec341860b0dfa1cd43cf877f0e611e7e30e860b0c262b4c14087ed0cd51d1e85790da8deb07ac569429b868a09c48bd829b06dd1aa607589f2881317944b640e181c2102439290de8867253c535831d166110260708a10878f34cc4a7439398260dba1bac66506dd0d3e1b482be83af0dbc0eb82ee84eb1ea4050417194d6253c18f8ad481c303840b887250e4e10cc7928d3704ea0e4c7ce833f0ab63ffc1a785ff20121aac1ba84af0dea1824342918504063d84354879c872734dc392923f13e20d3e8fc8fff0e8e13b4272893c84eb10cc69b8f2502e21c9c070879f067e0f1c1c980eb04ea102494985ff1892183c308834f14b10e4e69b872704ea3c9479e815b1ffe34dc3938725252617fc8048c490dea183c30880eb069f08041a78392878f34dc39383c706ea42641c8434f86ae497c1a7830d0786054c8194375878e4a4c804846f01660dd430492788f3f038462a47478e8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10bc0508215893e1904199901d020a511c08340a180ee10bc24f8731085a0d3411182150b4a0bd4050886380be018c5b242f5885e127c10a85b91935028617a842f01422c4a2fac4371aae2622050c42f093e1cc431a852b0952028406d81af8c9219aa050c731085e127c9cf90fd0c6a19640fd934725821bc405080250046008403581af01fe3764032811f1be215b4324896b075219ac99d804b24262894801862d1839169621790d105eb495c17a449f924a43446b3442f81d62412216c42d00be018c08380ff21a24c12216c635268e0dbc378842d0b72191c217941f00ba03fc0138199249a28f2217ca65069510b69a3836f23f60d2c1eec63510c6079ca5140f981f2273206ec0dd261d0abe5948d0902b6055c6ae42639e2e05546d742339be61542110cb510209078e6418c6102aa302a0c3c97312fa25c4073897882fb18ec22d8d99285d03e609f8a04819f32d46228c2b121a335203bc0770aea343c38d87210e161c3c067836506da0dac07c90b7026605b487380ff01a200a40be85b90752316a0bec13301fe468498d816b1412001c4f2816d01a2439c0a68ad30bce241c4cf865b1fb905ae0138c2681f34d1c067c0770aea1c8438d82af019e0da41b180770aea1c3c386870b0e421c6c687814d01f23e742a88553095612a496083d702d610a421a94690c1a18ec07f8a09030e304c9f28c07136a32c20b5c14d1f3a126c25484ab02d62824598915320e61a540328057182602140be8423080a078c84e417d887e05ec2fa416ba4d218ec1ee915320e61a54a68823328d2015c0be8423121103e606780f926f209c490f40f9819e03641b180770aea1c3c38687210e36343c107918302d60a1c13180f925ee2bfa107ca7904420364687941f07ae083a157d00d1451033e96080ce84530eec2bf88830b49033e03b85750e361c84385870f019e0d7c11491bd0b72343c0a682af284637bc63a433b8da6289a157c3370aa2154c255849b0c7641cc1574229819e01dc2ba871b0e421c3419b8d0f0aea46f42dc842d0451037e8a9930718ae3d2c64840cf80ee15d4387836f0e161c8438d91bd0aea413409a802905de019c02f842f22d901de2b980cf00ee32fc06880df01ae04e426284c706d60d641b690b706ca316c5928c31093e1cc419d8ac6893f1964393849f14122a7c7e640778ae601da6fbc8a52575233e21b88ce9963469460389b680ef4b0403b4b259e523ccc21f440181a24c3a03bc0770e4e37da0d1cb25080221d203bc0cf06d60d641b683650e6201dc96081a294eb0e9c67941a38c9246840a68a69263604cc0b690e701fe0344013812f0aa634d470583a70362456c65881a314e9382e1528cf314da3ccc0d78a0914e904be3a184a928d901de3988649019e0db406b812f1c16198c97d845900ee1a2ca0f4e0b8c9247ec9e391f6929f131c4a74df794d237dc70549df93be276c4d4c9bf01ce26a2705ccf31be9381e2009151001e2ca26fdcc57192137de1d38df4819f033c38d872721d237d65108a2b944e26dc51580e7139516de5109048894b413401084a4819f053406785510b6e348c7ce8c7506be4b04a118def9a4e245616289ba8b6f033c6b38105020e01746f780210b6e0282067c14d019e24541af8df4922b033c0a6891506c637d67ce855309521d0c6f74915819e12c40a68df528463e7419b92c103f6474c6918659122937d6067824523a637ce2a984a90e8509162a9836f09521c3c12240cf819e37be2b9873095ff053450485d715fd2ee6010904c91ab413415d802701da1a549688f4e819f033c1b4904d004247ec252d4d50141033e2528bb9094a0cdc1b1873111aa131c2628def019e036c49f8c31223937be27e8501125a01a4874822306c60d348fd81d9273e028487e8023036923563988649066e23544a3c0db278d2356398847d258201da252c8d50ae613f428084c50e6224b487f8947019e036c49f8c31094a356a4a3ca95094603fc4a3930491ab15cc46a4aff9ffa411a07cc55301f229e62dc91bc91ab053439888d50cd2199406c8281014e282457f8ffd14f244dc34b48d58e624b0446a8de781b636fe32491fb278e249246ac73108fa01de496864923f6029c0508635278e008c010807725f6108c46a868109b92b563d68ad49b3f02cc34384dc82c7058c0b094669aff07ac8c14c079b3e39bc73b82c71ee12bd625480eb056a1052542d13d18d91df60d981b500c6301a0d2c1bb047606a40d2877d0f2129a633e868b0d0a1a3c23e94449187176c46148ab92ea176c534467781b235fa243c48715e912be26e80b3095d08fe6eb90bf01820ef40d68dd90cee3f347fe823f1b3e2a1233bc6771bba417c6df88ab2199377678c815b1b6136fe3ae87a320be20640888e949b73072c0e28f489b3f39bc16282c31ca9366625494689a7f36640ad81571a7d36666a081591c55365e01980311ebd35fe07c941e9ad33a5c4868f829acf041c082805d2781355e8918d57172d356e2638e8e953f3ec47cb8e1b1b76071c54f4d5997a6379c6f28dee8a1f43ac28789749aaf482c0d0857f1d2a3e044868fc09a6b3ec476181591b6134ce32f85d69a57386c7648fcd1a0a01c248aca6b038e488c63a826d0f221d6c48a8d279c92354c0aa8e329a470d6410bc34d1f390326064821696eb) (ReplayFast.packedGroup 6 0x74600380c125be065482b805d00ae0194957834522ba1c3c39880e1252640243558aa70c1245cc8b541958182415c08f805700c64abc82792c1000e1bd4393872101c212c40e8891d256a4aac13c87d5032a08fa0e8d2af20ae015c39080e10dea03ac3798357068a0c2c07781d1217d075684a81c9077a3454578818b20062e0c18f82011bba17c46e841d181d603bc82b805d22ba34545348659023e018c03292af209e4b049c4856d14ea4264948877d032a485c1de8dd9071e2a846ab912681df197c331881081830d9406040dd894e133a060c007064e030406e92df01de12ac24d90d90e161cc2077d05700c6037407591f12522030400382ff060a0c9c1b187310e1a097c0d68437132503760608007064e0752060c659000e0c1419383250de603ac82b904f255e018c06092910c9247c40a5819500d6020c9d0863320fe28441b189ef1a0a482c06e895f0341030600383050de614b429a836313de037429680c11b06415c08f805d255e413c9608659000e0bfc1938325077a485c077915d086a08dc5b6864b127232342b68df703a2482c8a88031005e361a0e8d12711f222ca077c8fd1422482c0d08037047a21a40c540dda55e413c00382ff24d6283c7f686d31f6903066c19057023e0174957904f2582001c17f83251fd603048ae843516da192c49c8df70bce3a447fd8fbd0c863fda060cfeb1b0619647488ffb1b9a389490b8fa100720efc0178d0a80ef107c4f74013816e15b4130400780ee001c00980dd01de07440eb849f055e0304167842c818301dc003801301de075c06e849f1f3a14ac0ea8369258203740e8849f055e003c7ce86f10cd20a0c13c86610cca1c9c5048b31162a189492e80c118962d1c110848f095228442bf8f1f1b8e3b940e594611bc9075e077800700ee0a040eb82150e6215bc386820e83af001c14080770026037407781d1055e10b416781d483a34b1c90081d11f3a09fc17c40ef802601dc82b92df255e50c48a4853300ca075c94980ee83af001c03b86f101d64b7c957914911a607543308665292507562b8873083a304dc9638f9d21c2185c08140df8a921232009c363000f01dc0038013209e4b7486884a48027001c03b86f106d60d7c82792dd026a3e7415d84a900261c2c06f4013800e413c1b5835f1f3a4b1c15792dd095201dc295904d0042009c2a3813506a61bc439881d705de28240ea81d110ea5054598838303b22c542bf946100250766214901513dd06767e484bb1e39001e03b8571000d05ae387836e80db257c038806d1ab903b6319945e800f001c0758149010201dc37892af25be14b4469905700ae0194299943112de0bd42b680e101da1cc4077c6ab22d103b63938c9b066d028600783f30b963c5a003c077000e02841b282cf26350286003807701421bec58980ed02090286003872705ea0284960807706de0b3c7ce8105020e480437b8029004e0194031811f154e0abc1c68abb077622140ca8aa11be20d2c11b90df0afe3b8407780391a7e38f2077cd831c0e45646b08f44800f0bd403b8007020a155c076c0ef2229001e3988659014203b41b291a106b204cc98780ff01a205ac50489e5000e06742548d2a833b4684099873106ca03fc873930f017203440b589e5033a1ea487d419d9412001c39886591a564b045a380070cb24b1c94f8aa103c221d448384f5111e0cac3d682db22a103b603b87310cb2028496086f101da018c0db80ff004e067419b8a0906de3e74a0a8b31258e14ac25482af001e066c1a584f913de093c0ec419d81da018c07f80e3004206dc02f80770e62196405092c10de207ec31a819d069a078c7438801045e4eac05b861d258e12a42558d1522a62a8414f81d90b9a3474108826d0f221e343ad91190f1e0894801478f9c46472490a83bf1d9d084668e8d151c0a084430ac73f0e661d443ab8dab1c0637fc3bf8dda853f1bc4031829f22a5089600783f30c29084600783f31e11078e18b806301fe00840db805f0e624b043788211039a28e405b878f258e14ac0f185b90c8e08923c7d0e11935078e6ec8d150e6228e40fd8659103e2abc44c878f00a2078c1db936520061e8c65c8ca710311e3e64d8730833b22141b740ed80ee028437880ed066e28241b78f9d0a5612a40ce878e89f308dc5508b4109f20954004478fa82a078455092c11f3a4b1c157800f16621cc432c834b046e0efc27c82550012094c4f740099542360c13591510f1e444400444f99a2a2d1c8a841e7a82a34545508b4722a2400c451823b15f602346c641e1838e07047a440ed80ee1cc405084f90e6218d407681e103ce20040d5819883c31cc4076847f222a1bc42958647227218d431281e109a21ea230acf171e561dfc72345a598de2bb2268c423299d07b607f805724c200b2076c47f0e62169488a81ed01da44e423f86f109561a5414fc56d0d9907b689c863508fe1bc407f829f00ae428c25484ab0d2a066436684d103d9169689c81e9193513e631a834d11090bd605080770de20bd431b854928be22e424690d101d6109ca4942f5814201dc37887310c660bd496f92af0a5a03ac469945f0cbe524a17ac0a100ee434498d920105ea0cdc157807721a210b62b684f885eb1cc456780a100ee434498d810700c644e4a388614844724ec44940a180ee)) (q (ReplayFast.packedGroup 6 0x2e5402b807503a20d1c8c980f321e21c3483141d18e62001c00081b101ae35fca5b93b48363000400381b1064e0744a00929325bd074600081d10a5a31520e8c1b1000e28dc96f41b18002001c379927503621cc41a3870d03a24efc3dc908d00be0174a6a900b06de075c36486f328020c1493787b924ea4efc846940f04c217d20ebc1ad0ae220c20e8c3252326292407980ad212506c600080070362075ca0093bf0f7253540e8836e83af000400386f3050207ac5968bcf0fd906c600380010de60c141929389280100267048a0c800300243488001000e187494e40098002001c37982210012083c1b280098002001c110902900121bcc0d890bd061e19fc343829d22a641341c941b18002001c1108bd700121bcc19387310e160d8c1af870d047e07c41a4908d04b619fc14e9153288a018c0d8843103ae07b4a1141d7847e002400383270e620d8c110870d211a1bcc3858001069219fc8a9843117ae4b040f8825b00c606c408f9445053a08dc59786ff03ae09fc0f6c4a9010a07b214fcf2b1d9e05546e0427f86c60bc453581c7085231d49118d2712b6313c1a182c507761ed4438873c847f00240008007044240a4193873106be28a438586f3165e0d8c5eb823f147600240038327000208848148b69145108fe960823f04c6018c0d6826d1372435c3698c6f15d109b613682c50586351471681551c6d09b60ae82c71b1e3bd40aa8ea884c7041c2559152847f29ac63a8d27058a435a110c359000e00241a380dd068a0ce40008559069a3e7496382af0e620d5c1a98ad91796078c382899f108e189c40982210cb6089652d9414844318fc32e86d31322099c4bc421584c63b02004c721001108464dc84eb1359040e59d8e47058a3caa004c00700020024379810306b2083e187867f0d0e2b1a081c727001200047ce810302e3404c1194103801200047ce92c7055e4b043938007217a1bd493685750a56040ca4d92b1296a12a482681ed0efa05c460389ba82070024000872706a6040c0f1417182e2293c2758a2c83c72c0ca6d41e1824604ac72341d9a18615d20ebc87310da0b5c44a415d9c7e352c0aa8e2e81bb037435b86bd145d03764dc86b313790026960835f06c60d34003832706ca196400086f3001212c4809823314d6253ca1181c718ea0e5c6939223058a04443af879502ba09aa004d2c10002001c1a68bd706be0d8c193832506ca1964379857507c203743088663062a19fc343829d1d3e0c0ca2291530952018c02b811f0012021447e843512110026000800717ae066c55084f50bce06b40eb80090206030411c8d8b1de2055475241d79b0634640eb84351bb2441430a8dad01ca29620ebcddf15da486c2d2415d945a26ec16b8341134903762ba83e10c924b040008007069a2f5c1af8363064e0d9432c86f3107218940fb830101ba4b1c294815d01821ea456784290846155c25584a90d2a37c43668899145a26ec0f680e3042205dc0ca8341132506564fe84eb142505de0368e0e82bb001c1938103945a26ec16b89a281bb401402b810281832f0c75e40ad810614d40a54001800e0004348861d015a0c341b280ad00021a4430e8007061a0c9c37980c120fe239c21486130d0614b49dd836304be19ec34791d71bfa0d7c2f391311a2a10a424783e90846116c22a80dd00c6415a06ec069214a047c9938ba081830d9406040ad8002001c64c8007068a000417f85b900a20df406e83470a5a05dc2ba84710b7a06d409e85590bde0d4c05688430ece4b0495787ff25f605720bbc7430329037600380010de60d64060d2d711a64b7a056c4bd19c22b9a000c96f0001023e0e881948003023c29691310182001c06e81d903c2000437b88c925be415c03189671825000600380c1011e14b40ec81e1015a0da400040ada77a47c414e91568003001c060808f0a5a03740ec81e12776123c83f83e9252244c437982f10e621bfc385870d258203ac82b92af095612a424d81d70296317c08f869502ee01ac609823709ea360455081e302e200045e98dc70396356439f87510159000627a8d8102b600042bf88331b5e37246c281cb1bc900066c087d9177e353c69c81cb007200020f1cb471b721cf439f87b50ea202b41a18e1483c30764060891c83b30d5c0478007068e0c2c06080dd0de61cc40ec86f70871076696f83530ab2001c060808f01ba0d1c3988ad9067214b41a292910aea43a43ba847d06121bcc35586950d621c244218767036a13542609293027a415c2548aa702bb0574510899f16e905760ae8a2115ee12ec59540dd8a5a4a4484c91310de619240ca8633274200b414e81d1061a188c8fd87d50e42037422c8743054a0f041c840dd8aea11643a180dd05490746379830b27110656393907e811f25bc06080072582415c96f92af00ae06540e8891d011e1c6c51b92930d560384609916b14d2367c8ab408f800e03040ca81d1123a075c075873103b2023c95792df20ae304c8ab8c49046e4ad437f805701d60bc46c0865522da0dcc016806b142249ac0d083430f2e44aa0ecc00701824b7c0ca87310e1a074448e81d7256a415c02b8063255e03ac14d91d7277a06b4624864d0d92001c95a883d1d11075e95a905700ae018c96f80eb08522a9c211842725264274853873103ee304c8b686a50619) (ReplayFast.packedGroup 6 0x31946648d0519f601c40aa8c2d23de303a081c363069a03b400082bd05620adc0368323066202f424882290132154c16185570a5612a40814031806600c47ad85f30afe3d72081c00109221a54385873113de46e40819379014e0294030802500d6226427a8a1102ee34bc32c9013054a0ea42e6815d1bb2340c5578f8705a645420bbc4f51132072c0f08a2d2026057416d8f2b0c5a387a081c70b0e6227bc809810282bb43ec5f541039542360c38587310cb213d408180c11d7e28ec0e4815d086a085425d8ee3207e003c801415d82ee003c25d8a8b1bd9040e6c1865900020a840e581e102ba040c21a829f0e7a4db43d282c505c608fc3698e68853f00f401c88950da63a2a11fd36d22a22bac1a089d082070a9451686cd1376173416d810282bb05746e5829e84530d8c1a680ed00020af415b806d017a1244114870d0e163fcc15091b9002a4de405380a5095a097c5f885f4802b29aca118c75002a349a114c363069a03b400082bd05620adc0368331017a124415087310452341411f40158246231c7508d5f1d4607fc00a423f8cb246e42ba8649099e130403b823f26f2199ca2c423f872e3234535942318ea488c4ad82f5176e22048934229817a03b411f822885eb349c4ad8c4f118e15fc750422987c203b400082b728460d8c53583231eca0cc439882bd00da02f424889ef0a7a4eac342845d271e01941c8850f1b2e256c1148c4e847f0be44f041ed850611a2076c00106460ac4248814d115e14cc34a870b01d602b44578001064605348a4842f00da0cc40f6873113de03b20f6c8af000212441588323029a14cc34a91b901d602b48fe914915be0adc036833103da1da4263834d06c61cc44f790fb036a17d20f6c00106621cc41b188af00020c8c075806d09220ac40a685330d2a46e4056943122922b7c15b834d13de43ec15280b3104e45c49188065075217342fa41d99a1e07620d8c1d90d9a182421a90650ba505e60e58e0526d901b630c86210c2200041918331017a12440368bd526f2175c8c1945900ba0ac421781b101321a543858179000106c631186210c2210440d881ed0e1612749c741ed8c46186431091cd0ae906c631186210a7a4eac0d8417986621ea4398406d86c60004191824703da01b431091b9057a0ac415b8331017a124415087210e163fcc34a8099284629ac0e381e102f22ab411f826d05ba1e946938c750072231c4d889b910e21cf42778eda82f318848dc81e1048e00042488695013229ac0e3817904b209b486b89b682f3188400084910d2a026483986230c22010c0bc82f503e600b4857837906ee4e3c20c8aa727990bd60bc86210002124434a809920e645842d981f927fa45b4035849d08462a8428784f5001218b40d042478c3218843088cd2844326dc3d589ca83db1c3c036c6230c3218843088001066201b412381ed0e6101b61a680010922188411082b105860cc48dc82b7064645241b1873100da09644dd826d05de0302036d14902e205e402191490c4600042ac806d03e61ea413184590846155c07d8e7480db01b45f580c085df187c5f989d080db28b432c87a922c226ec22381b705b60a7c0368c6f10050b6e2c0819480db0a7c03682c51bc10b0e25094628577093c1a5427f89421442131c4a907fe155a0f0c12703c108fe2148d8284431884000832309220a8411082b7056246e4a11823f0aea12c42608d27072e0d341b18c7514d60b142299054847f188431186190c2214f49d58685271e018c02b805d0bc220b41a6836322c2233a110c6190c421844000832319a507b621487a8817b0cbc0004011817a08f400841b18d0a4e3a04cc529185d01e604284351ce9001e37890508003001c00080790d22187404c931106250266003832700f218743488001000e02641a393110629026604c80790c261874348860b0002001c2f7873111f6503c3354099864a001a03cc09900f200040d889252526359a0d8c0070362026403c86f317da47fc0f583130d0e0d5c84b826300c648ea04cc079064e001a03cc1ed036200040038079068e40a452e809908d901e60f681b1000e01e400087310de608849108925081e192433b866a84434b1c96086f303d618d418981d90d0e1a4c26e8045110d083e18f89a283db06c400381ed068e2f5c00080790de649d41b1870d0e161c84846901907fa240402f81ad0ba246f20f6c0070de61cc40f6938900f200040f684070e620d8c3d4407980f206c40008007041e08841a38a5d0133018402a805d0132035ca6a8ce88443083c00080070de61cc49c484591afe0a146df420f80f206c4000800704420d1c1ab820e844340a4236420f800e000437987310c92379c7e3407983620004003807906ca0d7c386870b06c607b496086f324ea0d1c84683250bae2f5c107805f035a2cbc2fa420f8de60d1c192918323d20fec6b38e9f189107b60038001064a249203cc007064a06c400086f324ea0d94398835f069a0d8c6998acf003e2f5c47e80a7014a017c02e802100f2238c0d681170aea17d426282a483af1a1c74f41d18de6503c3f681eb07f106c60008075000e1bcc0d891a101ae4ed43e38d7f064a07440f6852d099a49bc948829d03ae42220f6c32519ca0d6452f41d783320d5482041d1800e00040d887c7064a4ed431d80d71afe))) (q (q (ReplayFast.packedGroup 6 0x23c9df80d904fa09d2047c003002603ac26680750002124403c86f3052a13048b58403003e12642678c55045246cc781808f20864fc4a008389213a158c0bf408f8002000c009849100f208a424c91b30e4e03ac26680750de60a54260916b080649d47818d57142101e607580ad099a1bcc93a82290c9224b40e8823f05d5004e2178002801f347c04740038e42000c1b482290e4e004c7ce81710452004c3938f9d001e4aac03c82af0006078c13c8099247209b41088a10813308a400980010e4e3e7400792ab00f20abc00181e316de0a0413c82830cb22d14136821101d901e60008491079209fc33984a1098e18342ab4013801e000c141822900021c9c009807920fe4eec29684a906b603f483880e080f3000c1b482290002000c1408279001e03bc07583750cc201e415f942d10824ad40d04079a7420a5c14a81f90341004e3348002801f0d5c001c2290e4e004c7ce800323f6155a001c22900263e74393817104520004001836f055a004c24887271f3a026468786950452000c390800106de1b34323800f00263e7425082af057212a407d881d16de089439386590aea14ac07687a90cd6065496181ab12fe01e20cac8a102ee15fc6b0897505f628d20bbc19d145a26ec30f819481db0e0c219819c801f08a40098f9d0e4e05c40074081863a273a007c22900263e7439380ed0452000c000836f0e420ab4925801309221c9c7ce80990d2a05dc021844c800708a40098f9d0e4e000c2ab86330aa20f6c007841507920abc393817103be437a007c2290006004c7ce872708b2155a001c2290002004c0408003052a1ea418940038452004c112835303c6071c7ce84a1055e003c39080811b0612a400084910e4e19640f082b30f6620a427a855320ca1bc40d884b10ed2133c1a58ddf046e09ac8a88791006600bc00183350eb64c046a641b184520004248872700263e7404c84a9094202040f082b31052154c37886950f6641943d487210d9a191c1a581b104b90786112835303c6071c157800f0e42196427a834b1542360c1578225046e13e48a880391a7d020611480131f3a12a400080fb09221c9c04c80810de60a54a1491b3068e20d4936831317b2188c0fb835302ee0afc267819700b239d2040c22900263e743938081046505462f886d3119902060008081056608a40098f9d0cc6197c39084a901f6124439380990de214ac34a89ef02a205d437886950d96133c81d837b0696350c57c81ee82a31c8415d8176810308a4009835303c63e7425082af001e1c8425480010e4e0264150881d057e4a0c346808109ba09145508225038e123c7ce86590a5610944f7834b1a2a08dc127826b1bb205443c8915108661e8427782e2810308a40098f9d0e4e08cc000835304520afc14b868d00263e742548aa1250608940f181c709420abc007865f0e4203ec32c852b13de0a8c211808082a30efc0f34081869608dc12981f31212345468e815122a213a427788ba802708a4393801306de50ac040812f20fd054650788c31181038631980eb02a22bd400d846881030004114801301c241c4040836f2856106c41a87a9000208a4925907123664584390842902ee126421b81d5931a26442ed898a82ef134436640ef991233b40ad8c0e81c308a4009836f0e42000409a82ad249603ac45780ad048e05244f7807b02ee43ec0f0808f886e26044c1899501ce2642009c0eb045200042488659011e22bc056872106a603bc85f801f046a0a548d982bf2472004c11f80e1099e20340ea4013845201ec8f880130ada03820eacdd9072e075211fc827054908d604780eb115e03bc390814d0ada05de075814900f6007c11482eb12c605da047c08f229108a61b28008819f1a24060c8d30fe101b60368c71024630ca036c121024e30e2004d1b9001100560a68a0f11b22e92004c363019e03040008323065e0cc4036805106fa186c30582a1069a0d7c39885730ae2053411482bd001223a49bc8415187a0052004c5b9001233dc5108220845316f4150893f204e14449bc819709420052067c42901820004191833100da184c30e85b90b7a0d3412f81b50e6215c41af814d16710306060800106460cbc198806d0d1215b40a680cf0992134c3f888d302e24de49108c5a819f0d8c036834d018215b41af86130c1619ac309861d0b7216f4214845904be30f40da80cf198d030608e836300da0d3439080010aea0c8c19783310c26187430585b90b7a0d7c11490e10cd610a4910825f02ba03040da8102845301b4309860b0cd601b4341834d00020c8c8a486130d1e187434886890b7216f4248842904be06d43a78bef119d08563f8851b25f501b61b2806c83c306cc0d6802704690766248801f0c9207649c084cf07464e720ecc6490fde51620d0c007292d05de12381d8820709b44dd40bd87a22daa038c2590b9a29b2036c071017a01b2076c6f1046502f600083310dde2b3c398406d80e20004158806d0662124405e80990d2a1c2c9c48730817b0d8c1a6807101da000415e82b700da0c8c19880bd092246e49c487310e1a1c2c7f9810326f2175c1fd825f1a5e34141cb8d970012482c93581a109ea088401b823d0e7e25043a89362820700048dc82a1002901c60768001057a0adc19880bd069a0d8c08186ef0de21cc42a986591912) (ReplayFast.packedGroup 6 0x4dfc994861d0d22182c0b8806b06be0c4c7a88777030633aa0cecc69228246a44ba406b82e21a24469806b033a036c09a948a833b18748f5932903f105c6035932902e20d7c7a8836917f607cc30e869106261c940c1c2e90e6905c699f802105d24132035c1710ffe16e42de8135257a4c9c075938326521cb400680512462123c0ce8f511b0201ac0f081a3226d01ae7a8805106fa186c30584150e5a00342de85bb1236252442b88ed236a46540168183040601ac5fa8c0b025207420ced2cd033a4c8c42b41a383562ff40d141ab9ea206ac028421180a20df430d860b082a246c219919482e305c46269329001a01441be861d0d2245041af831318e62444179835318ed05c630e869106be0c4c39280e924ee4ca4006805102e2068c2df89588347327c2bf8c9c82e31cb400686cf0b72252442a894b0346123c0b882e9078d05c6028803319ce05c42ee910883f3182c99b41f380a22ffc5998c9483df339c2bd8cee83cf03a463680c517e907869aa8bf4819b03a463e80cd18d9074693b800d0d9e0144019873b2212444468993ad1815068e09a82e9020d05c6639812919cd03b607691630382324a05ccccb01710576028837d0c361a24469943d0db5046e0ae8ba31905046601e8037184900363968171001a04e48738119001a05c439686910b7a1b8c1b6811b057e068c7a581b1a342065a0d1c00d0e5a4d1a08dc60b0c2605c4006836d0cd60464396805106fa187434885bd234232fc1ac871f0332034406b92c9061a097c5fd81a30cb6228208cc365001b05c4396805106fa1a0c30d868f0d221a2430585bd03620f2c08c800d03a2023c9cb84190dc6118c15f88d7032e017c395821e801b04640d881710e5a046c0bb92cd001a1654822400d82321cb40b881b1023605dc3ff92af01b648bc1f48cdd00962f7c0fd92cd008604dc1e580510d2216e42dd8ae10a26123c371806d057e484c055800d0a1a08643c88c25195e06a4660411b8942058208cc171026e06c41e5872d221a144c08d81d101f6046402885b90b7605c4396910d15c204dc0d883cb0a26128408d8d0d075a074415e82b706fa186c3058419091e00cc02592ff00da118c04b81e10e761ef427b41e180a20df4890411b82e2046c9578bdf065210ba08dc171026e06c41e5872d221a144c250848f0b7216ec57080510d06184c30d868921c2078449387450e3a046c93d83e91a1a340492441e182e204dc0d883cb0e5a443428984a121c2271a0edc0bf182d06c60b8872d036213fc886904502ee05c439681b1221a13fc822808f026e041c28286910b7a1b8c15f93c300be065c3d3809d0aad07666948d170afa321a0d8c1b103b106ce028837d01d64e5c0ed41b182e206c40f081b3011d07860b881b100a20df430d860b082a1cb438b893503671ffc49f41b182e21b8c08e806d0b7216ec57092ff009604dc028837d26721cb436780330d2216f40d881b30542411481b948b03f60cbc15f920503be072439e90030f4a32ac171935083bf32ec629815718d9076e865934283b32d240b841d1a58e4b5a0d9c1b102e203ec0268f98836305c4028837d258e432c0d7d39f127d05c6444836b02e106ae6348c7317fa2fd20b8c1711111068637d907e82e3076c0b840998132320a0cec0eb0d124b3400784cd11a505c60b88888832b014401991591c1a071c9a84171832a05c41af808e832b1a2446991eb02ef1dec64341718e5a1a0c347861d0d221a24305872505d20da41af8bb911aa0c4c99f8a09226e28420b0c51d0f4e48820aec12b025231c2077cc8b18ce055460840eda2c632e2070c61b0b7a16ec0a393728173320c0928c32815b00ec01c8c348133302c0ad8ce6811f315c5988bf502b2313203cc351061901d602d805508dd01c65e886fc806315fc0ad8b348027283c2048b00800746e43908002801f007402b81008007004c114800f00061bb437885510a89000e007800300620364140918327122782018c003001e19248fd89e1128e3f1a007c013000608a40008491001e1bcc14a9429062649d449986190c4643442eb8575099e0a92007c0030002003c01880710dda1bc46878553080e0a04141937918620e7c07e91c680e300c403a80028063003c01886ed0de22a52018c003001e01c439380310ada154c31981ae80e3197c06d84071f8d00c6114800109221c9c0019275001e004c32c82a10aea14ac29490d10c923f1c06d8261054a00c41b782ad0d2a1ea436680711936061c040815d02ee3f2a018cfc701b602cc13080b900be49d403c8659069608dc9f080a50046065c27a83531422061c0188081011e3c3c2f88f22811f05845668eb11e823e547318e011f1e11e4275921c80f300e401b8b4717a6055c6ea400f8026000c1148545001e01d606c8281230619244b4400f802608a42a282290002004c59b80fb000649d403a834b06de492c78881b3001d01d659b92750922192c03a801f00f241bc02f81d90c22199c12e84cf074e243a03cc63523020f7c9f040758c96036c2eb92731f8d004e00180130de649d4000829500ea08a424880eb18aa1334056853300f21304267808f19e61f2c918942b043240ec02b805d1afe027c31a860706f6100c6ab90de811f000424880130de60a5400180790982315429980eb099a01d48b58403003e)) (q (ReplayFast.packedGroup 6 0x14401992fd0e7e32ec65c8c53183a1dbc3f241518c16184c0068047034206e40b5866b0846333432c811b00020a840ed92211096079c0478099182a05445f341db80a200cc0fd8f4b267e4b3403981df0232072480192fd03b506e60d08047001a187430585b9265208b40ce829f084648840dc8bfb039207cc1228975054623cc2ed88ee85471874305822d033a03a4028837d1bf6026483f93bb02520fa42478ba0853f011c00686130c1619ac12e827d12b9097602392cd04b9067630e860b045a01441be819c84fb00349a98bc484eb337c63d425d91ce41fa0d0c047001a184c305825d034248a492941a1808e097400682290c26182c3358423199a0d7c08d8273244209d40d0812f825e4eea13ac1e702363334028803306fa187434888fb057a08fc07690cf192109ce1af860b0c2619ac32c805100660df430d861d03f60cbc9608df100964bfc5129003271a30da12ec00d04522572127c00112b907e61a3914882d705ac39841d1801a2572023c5a3008d07160e28c22832b48c429f40478b3e011a098c00d00a200ec6548c8f119632ca066c00d0b722cfc09840478b4e011a035d1c1069d011e03580470b1a01b4006808f03f102e6473800d00a20df42dc9195019a2d745aa406b8b1a51ec2c6804724ee15dc02880330d061a3c30e86910d12182c2dc85bd0cf6012c05c84db03a206549028369057e4184056821f0e6601ac3ab854b020e041403280e3228e33fc579930118862c3c61c4195808e16340e8800d032a07e6397895c832b1874305822d03f2064c99481fb0b1a02e402592cd24ee184c0ef806b284e4bdc90f80ad046e06520fcc5bd0332218c2a5934483a34de46014183801a184c305866b12b904c600685b916c100de0068051006e30a460f88cb1831011e2c6834d0e461cbc023806d8ffe300a023c00d0c3a1a442dc804680d74e7c6014047862a37d2006c04700da04e400685ab21cd01360358cee801b011c1b68131009a182c3bb800d0c2619ac98f8964826301b402385a100a20df430d860b0e4a12848d3855680db01b444440959206250c18c8b2080d701ac028406d86d6011a035cc1117fa3292027c61d0c1608bc8b38974809b0d94023c00d00a200cc34885bd00d607e40268183009e016c02080350086011402b804b00da087c9098131057e48148e081fb03a2118c2d483e9012a011c60241d1809a060c34881f902620afc8e081fb0b7a4814006804f0086087c0229213006a010401f839900a200cc025806d219d04c602780570261033602885bf1929013e02681830d2207e406682bf238201ac09b81d310f216f4902804f001a0744918850920610746028837d2672186c3058419190e335468b8c0d18c6049c0e583eb10a20b7a066c06b026e01340e8846310f20fa40db804d161a01ac0c19201258201b406641d1849e4b040e8424f809a013c028837d219601ac09b8b0d03060034127850920622492127c05106fa4ce4019880b0096321c6228dd726ed013e035804f030601340fc8114843f072c0df8ca883a301340c192a5015a2c3499e806d009607e40d5800d00a200cc1be9339219d045625081370d2216f496382bf240a074c8e088790f4e239c2ab404f80d6140c2d48593169101360fc806b001a01441be86130c3a1a442dc85bb043e013c86590c90796036c0c18115057e04dc9e184ff01f62b8402681d100d2073412e824f150a2f7447b424f843e01441be804f2196432406d806b03f21a440c18115026e0f2c15f800d03a201a40db93c301f6013427f85b90b762b8408c9213006603a4867811d00d9074600685b910ba217c39585d910c104560c1805106fa087c02790c907d201ac00685b90b7a16ec6f8931103a2066c0cc907d268a4b0424784ff009601b42868ae1199e317461f8caf022a31ea0e8c04f00a20df410f90c900d604dc86580db03f2182c341861d0d1208b487740cd809616e42dd848f09fe2b8497f8ba0809f01ac027859d09420f2c09b8513272e1c942ce8782809f01ac25087250c16184c0358183049e19ac2cf8c3b272e0a8400686cf0d1e013c97492ff12ca07440e580cc849f4b1c03540cd80a20df499c80cd006632ac7b481d0843f07e403586910dc61cb410f827303f216f413e824f03f21874305822d00a20df46758cc7194244846f5421f80d616e42dd821f09fe2b84909850b0a12093c0fc86e30d9e1a44066827505420afc07d829f10964c9460a825380a200cc129429f9e96064c97c427583f216f413a827d833606644318f4a84eb01ac37185b90b76087c27f8ae1049e1b3c06680510066321c66a931f1a1a3284093803d08f1087e0fc806b0dc61cb4348821f240209ce15f872b0796187430585bd2486258402f912884a7321c7b48cd4843f182c309866b049e003410f424f80d612843928272848f400c122c1fd04022fda11fc05106fa00f4880885a83f307e42dc85bb00d60864570800d00a200cc6438d0d01d200f41d686e319aa072c09390ce846b0af40cd421fa63e0144497895506fe24820fcc06b03f20866281910c83f301ac963813709420404010859f206e14849e88717158a239a0e8ccd10cb632e20d1c6830d1e1a242de867b226a37e20c1c6e300d701ac4444171823250dc60a4135a4ee4d241b092c1188215fc621406b826a) (q (ReplayFast.packedGroup 6 0x125c25884fb188a24fc090804702ce4e7c8228934808f048402883b501d200342dc8771175a1f242f18450806f00342dc8b3c802b1cbc344801311a61a0c34780150b2e00dca4a8b42806f004c694800d1a421a0c34784d71a1a12cc5cc4015806e004c006868911a601441be90cb0f7616c4026804712ba15a400986830d221a242dc867b228e0054030806500ce0d8c0ae81a3009d013634480130181011e009800d0d061a3c26e8be316cd00de009868f0f0900560098ceb190e05dc0ad8c551819004e00a80370026015c02a816c806f004c00a8037001a011402086830d1e16e4835851919fe22ec45a85db116d00de0238013003600dc99f804c808f011c009404d802a004c0068229011e14b48984047801a16e4432885d0bb6217a01bc013007e022200ac613002600fc30d80450b1a1112009c01506da00dc036801500261a0c348806b0f4e470402383692442046c15f804d090e2d0c95281712426087c8e081ab01d20144019873f0ede433c0b4857b0131011e035806d0026011c991872701c101ae00a8013008e0034341861300d619a408a406b806e01b400a8013008e4c8c09787210bde0d5c13c828108662a4466d403786c6005602380730266439c00a87a700e6011c2de81b100d61a4430e8073002a182c02380130f4e04cc05586130cd60d64186871b08e20dac01b8683009a02e415f8487012901ce00a8727002a1bec3d380732442079c0368013008e00342de871b01c203b499481970336419408d806700be018c0db82a108de00dc2a687f124620854056808f0ab603ba076c05106fa32445fd811903dd03860068bc480e701b40098047001a184c305866b26462f12036c013008e0034341868f04fe494c1e28c3b09c101ae37d8014806f004c30d868f0a8e065200ac047006e04cc8738037002a004c02386130c361a3c348860b0b7a239c33585530a7e46844b7806b032e01cc1b582be80d70cbc7a54037802a079c0098047001a014401986830c361a3c30e86910d12182c2dc85bd0cf600dc11880ed2652065c0cd906500ce06dc1509253023601ac39091b909b602b48a380ef242633c439987c300da242c1f187ff04ea2572036c18300da023a035c0ed2652011c006860b002a187401b823106de4194009873101c208cc30e86130c361a3c03540ef80a200cc66c8c7f1a49038600980470c3a1a44070831281db005430e860b006e08c400980470d06184c348819d17f601340f9824512ea03bc389834706a610cc15f92c701d903be00a861d0c1608c45fd81f3048a25d4009804d008e003430985b90e6219ac3b280ed1156283a076c0510af62ae201bc0150026011c00686830c261a3c348860b0b7a19ec039866b0eca1c841af811b006e0af40d184870336018c5a19057242609cc2fb874501dd00de00680470c16184c00980730cd61d941af811b069a00540f3805106fa18741178c91046603b432c80510066186c347853f0ffe00dc5088cfd0af60ee46628a8b185100de0288033194a336469280370da611e2070c0e1046501ae29f87ff250900560239347008e1a4433d868f00261a0c96685f7272201ac00686130c164c8c33587310e260d1c1a9801482630d64186412f801a1a0c3098115a32e1cc206bc00d129901ce00686830c2631ac398406b81b6004c023840702c2245c2a9401380260db4039801300d619a40e8407380d6004c006804701ae187434885bd000204d415f9205011e01cc186914880e707e4097406b801a01ac9a6806b01ae004c023805106fa16f412e8135022a01cc586920503a6239c2ab80fb01fa45145688435079901ce08d861d0d220c4c028837d26720afc952821f026207441408151035601cc1084151a582012c028803300a61edc1be941b1ace0fa42478387219e450209ac369002501ae06b8013008e00343488001026a1e9c0354135808e003400080d700261a442de825d011e48141a740d786c6004a039c13503c1004e02380130266439c023860b001a184c335824f00e61e9c02386fb00260dac34885bd03620afa055c13301ae47dc949948a802701cc02380130e4e1e9c910800d0df61c6c055812f884600343b286830d1e14b463c85748233091408c4013808e01cc37d87a7001a184c305866b0026494c09b84a1272e0184a4580ab811e2572009c60b0c2619ac3d3800d00a20df42dc871b002602ac0c1827d00022f9c96687ff05421b444739195226e2d745a740ab8c16184c335800d18e2320c655833a8027182c309866b001a01441be861d0d224ca41a9819d061a060c13e92cd0ffe2fec04c825f114215fc0094073808e01cc09990e7015601cc023836b025e182c309866b001a187434885bd046246840cb82bf049d04be0398047268d046600685b912ea4b845398a7081570d94039c047001a184c305807304fe494c9c8856f24521cc2039c1a1008e0034309860b0b7a06e40b5811b0cb219ac2118ccd02a201cc91081e70156066c0cb9065054206dc9558721023205cc097907e82e7187434883130695046660a805100660df411b9151237232e465381788157014401980ed047e2fec12381f280e7182c309866b0cb20144019837d0c3618742dc81fb1e9608b499f92cd080e01cc08c83dd0156076c6368c17017e2892055c5b9036e05cc05541db81d2) (ReplayFast.packedGroup 6 0x4f45494253814e16c2127c6c50d4e11f409a422d852e08b2123d239168909166f4835c847f162405341518c6a054211ac13d16d508ce1ef86af0059085635e8645042908bea1682be845b064415f422595062a3c54e421f94a2288210ac34111e102ae0558a2684231c944bc40a78e52029a107c9f315562b5a053c5a3014d003609f89ce800f00340034077801a01da105c00d07ed000e006800283f3003426141f3801a2b020f7c00d1ab5079e006915283c300344a941df801a26120edc00d1a0d0766006869683a700342eb41d1801a27ba0e6c00d12d50436006810c837f003423b41b9801a462a0d9c00d119106c60068482835f003442941ab801a1172089c00d0225068e0068a7e83430034a22419d801a20e20ccc00d274106560069272831b00344eb4189801a42d20c1c00d27e505f6006883482f700349ba40f5801a03d20bcc00d271d05de006927482e7003492c4171801a49520b6c00d105905ae006882282cf00348394161801a133a0aec00d09810546006905c827700344084139801a189209ac00d0d29029e39180a6825f2ebc5024127940a2ebc4f140ad815a289a053c72f014e049c8bf872d0b6d049e053872d0a86152c3978a1d140e28b44f686bb13f603bc23a84e70d36046e3f9910a823303a450141159386039c4d6410f841e25ea012c02500560f9441540a78e5e029a01ec63503d600f2077c9fb0ac2281a070c0e1140903b64d78341130d02b651f8bc0814f28a439680a70a82163439180ad08fa4a648de40e981ae2812070cb9f1389035e2f28a00819f099c11240ad946218fc05640cd81d647c2060d1b9154902e600686f3106a454a058cd411c8a0fac72040ad940e27ec5c289dc814f029c51440ab95de2e1c58f40a7814e1c8c51840a78e5a16343f88555014e121426d86cb2379029e396858d0aaa1aec51689ed13f611cc27394350fb61f8441f87d7106e4244a088a7d07c2193c21d8395122a12fa052c07b24e102665ce89c0812f177c4e4408f814e506c02f808e812b427c1a69402811f4e7c05280a704b2008c0584089939a0cf44dc407388ae171a036c5610a4d01ae471908480cf13b45ac4053813a05f2028c3250535013e31a8886809b082c420404b8d460622023c295209500de01b91be807b1bcc58540378bf617e201ac125021d00ce1d888ac802b1a1c0bd4013864a2d7a006c015006604e401a86130c160db400690e70cd500360068015002604ea006c00d14f100ce0098d210d12234c00a805100664c6c3f882a10096311401c85f106d6335201ac01300a20df4305803521a6014400a8013006e303402380130d12234c00a93ed18c64c6c006805106fa00f40ac8ceb23d60af45e3912116ad011e1f585af1a2d00de344801311a633e400a40358b5a00560098c87006e003400a86890026003c46985190962011490980410096010c01a801300a200cc6228cb51a1a04840df83710b8a47b43994037806e0054009800d00a200cc1be8c8701d2011c2478137077201341f490cb21920f2c3a780db259a12c40348c63036e013c6228039024244cc5e6404f8962004c028849724923432026c013006e04dc643804d0796118c0298013181a01340288037008e0ee464380e9002a00cc2de8cc7012e013c9948cd5024e019c02f81cd14c632d432c803b200621340fd823519d5019e30585bd0b7606640cb80fb057a4a02029c0e9002601441be80db0fda4e7c256806918c630ac0fd81b710c6064c90a82a122420634650404f802601441be9121009d013601b8047091e004c68b8c87002a014402681d925d2343402983eb07163032029c05106e2004c68b83b901d200342dc8b5d07021ef43e9844e809b004c68b800d00a2184c3058bc501ae19ac02683eb181a06cc7b3877a809b003450785b91696176c5a64047802600dc00a800d00a20df43a991ad008e04dc03483cb21960054006801321be076468b8051009a014c48f83eb035e3032026c015001a004c8d690df0ea6013402993b103b101360068051009a248a029c0150026321c8228066808f00dc0238015001a004c8d690df0ea6321c02993b1208a019c0ec4047802600dc00a800d235a16e402883b906fa1a0c34786890cf62dfc5bd91210bba37e4150800d1162004c64380e9008d014e2dc892a806f01441be8013006e43241f48015001a1a2446990df25ea321c69080e9025215ec69484231a1a014c2728b8f259a019c344801311a600343f892fb1279019e009800d04521dea029c01300a2033428686690392331a01ec91f001a248a01bc03d006d01361bf8956807b004c00a800d0d12234c86f92f5190e34842bd8d2908460144341868f007a13945c7837f290a2e6a01ec05100260054006868911a6437c97a8c871a4215ec69484231a1a0dc401e812901d20ee401980cd0cd2331c0e480530f9a1edc1c2804d0962478c2ed839a809b004c00a800d0d12234c86f92f5190e34842bd8d2908462d8c0678be2806f004c00a800d0b721a2446990df25ea321c690857b1a52108c686803d025203a402883b900661a0c347804d006e2d743cf8669171e137466384790392202c65082a1008f4ca41294015802a16a4023404d801a16e45ae8b5525c22d6a023c01300a20df486580150aee16e42dd8c871a2e03a42c9932d15c2))))) (q (q (q (ReplayFast.packedGroup 6 0x18fc38088430fea0bec00f80e881733d847f28dd3040625da049c32727d6024c1878327012609cc08c93eb0dee1aac37682c9026a0c1c14e81088127046437b83270d561bb484c81b901720d5c1648309026a03d47b5889f012506e68bd86510332001a05cc32704f61aac393832d061a1a1c34980b9209e06e41c9430f864e0c3c1888687053a07dc1c0802c865b03ac91642c98d0e0c9c1ab809303d62f2c62a831281271c6c39485750e8a0c9c9f592930e4e1c940cd8933012625d44bc85e512ed046635586ed0592046419642c9852a1aac39483270e4a1c6c3ac882506b20d4c17582bf204e4fac0cb41198e520bec19392930e4e2b64392811923660a549f58bd90d621574164801f027a0c4c30c81f701f6174c1d2802c859315743fb87fb0fce21241fa8701102e19145138aa3150e2a5c34c84eb08f600dc16490c6865b0a5424d813482331c9c392811884f718e4193929312ce0cb402f827b17010b0634d86bd0dce330c160882e8717037409389b91356265c29289a6871326640738996870f0c6c8aa4385a5822df21c0c64f16e50dde5538d3686eb3c342bc8f068083010478b8f150af23c6a1b8d01b108a1644079436186fe1d343e885c1204a0fba1aec35d148d06fe06a81be86bb29040738a5486ab489478680c51ae90d3e30c861101aa05b20b9c17311c10d2e1a291b304e2102c0bb82ac869316342d185a70b3e094a0b9c72702e501ce2c1807281b743440a38805000f001c06d4259800e09621a1c00721e908ce0038232807b001c01e4025800e009204ac007012907b600381ec83bf001c0ef406b800e01aa19dc00708990cde003874685d7001c175432b800e11a218fc0071ce906ce00381b2809f001c0274047800e011a181c00728050bf6003860685db001c84f42a3800e426a14fc0070a0d0a660038298850f001c2354273800e4612107c007252d042600391f4819f001c87240b3800e122204fc007200901d600390fe80d3001c803405b800e0f7a02cc0072141015e003882a805b001c0164055800e01a2022cd891f3d010e6c48fa280830a7c1518fbe807f001c25480fb1979007e976852307a2275200ec71b1375006e2a9816b0aad003e78682fd1e0d001e01f8045000e10f444e871b113a083c00d8007003e15d42a3800e8037006c2ca800e8037225c020801b0bbe222a00dc04500861752003c89d041e001c00e801b00aa15b40a580b3001d015644e8303041e01d431b80070e9209cc4488109019e1bf2003c20f0606227403a80cf060601d402a805b113a18dc143887d1122015c02c809f27320bec55f88450f82001c3ac886f0b321d8443d428790fa0c0c448805700b2015402d809f2732213c17d8abf10861fd444e8075003a006c0a48877019e4bbc43f831f203d027e44e809f0e320c0c176409f909e007444e830300ae15ac03a871504524a4c080404186062242003c303041e01d402a805b013e111c02b8045007e010402c889122620bec3c49399000e43e4195887b09b22b2443e40078606083c04f9131003a006c0a4830b00ea109c00386371139083e394889c813f0d6404f40cf8a9a003a04fc057003a027c080889d06061ca42ff854d00e9027e1a68057003a213c08080550036027c0678f9d0ce60c0c427887710ce0c74107858b00ea4a4c44e420f808a010426c820f10f9033e181884f00ae015400e801b00b222441a2886b01fe50a4191809f10ce0a1c067432b80ae016c28d858f0a250c86366817c863f11fc00743038e4e2272180c63f10350bfe0598b3681e740bc38040db81e640f40a440a381b6028a17ec57d17110aa61eb82a883d318ec0f4813885db00fc022920f217601d2154c63b0271093614986bd05d907be2ae87f9108e093428f40c787d6031a0b0c657100d038683c93ee81671c9c059854d02c2404c0b9871b0e4a0bec51589df0e4a03742ac8ad9102e079407041738e4a236c46e40b381661c6c0b087250452237a059c6ab0dfa4a4c31880b3098a13f40b982a9233607ba0b9c6ab0dfa18c430886090dda421c0b942a981661c6c0b08f9d09fe237a0f7c6ab0dfa1824307843f0a025202059c6ab0dfa18c4307860925261c6c0b0847d22d602cc0f791b909ba29d436282a9087e10047ce879c85532a9c8738f9d11bd07be94980b30d561bf4318908725b2199a0b0c161052a1c9439382fe82c307bc2a6847d0d561bb409a824f02c21b2c193831324da0c3c31181eb03ee07c4393835305fa1fa403a8cb71cea03ec15442fd8e4e017c0cb82bf0553000417e41ef8d5607bc193924483df0aa435586ed0d0e0c9c94991b903de0c020b9c1730ccd0c0623e84ae85ff000487482fd9442237217dd0df0e4a284217cc13d02bd0bd62a386a911c90bce297814a80db0f4403642df8cf20c8216dd12502210b4e1dd926685871d5c3b59074857712d408842b382424862158c1290f5d0ab61158f2911490a969f680eb00f61f3c0a541b9837225ba066c52d01990a8e2bf8fc2853f15f42bd8fba853704fc51983f50cde19d43fd93e90c0a17f4a524297867a1af41fa87fb27d218142fe87b105f9096624891cb23860ce412c42479d263efc1638f7e839f073c123427d879648d213ac3af07d645e41f1426f84de08a48814273808244ea12fc82105510976672897484b3) (ReplayFast.packedGroup 6 0x202476d8773094613cc76a403380123b647508d5f005e042c535894103fe0ef46404017805200247ce8021056e3b0c15e8ea3038646e471980d5084a005c1628ed104aa02dc01181b522da2e9a00bce3308523b742128ed70972357c75080c302420ecc00b402980123e7401082b71d860af475182a11abe3a8463291b91c66048401c8ead058e00a476d810d00663b6421484251dba3b5c25c811126d61d7a019c03307560ebc1da8ed71daa132c1b9916501ad00ce0e180c326b500a67198ead058e070c6af8ea1018638cc0908039005e1f1476b8425086a3b6476e80cb057500860048d5f1d42030c7ce91b91c6600bc0148021209a03fc0828ec3026e123c76d803301c63ab416380b481c700a401080ff00c6008c04281ac818f1f1476b40b5806a1f1476c84251dad00ce0de81c3038e3ab475187791d7100a60048d5f1d42030c8dc8e33005e00a482680ff020a3b0c02e8137091e02dc76d8033037a071c75682491d7100ce01a8ed90852109476e8ed70af600ca01ac12100720eec2bf80330e823b5c25a84351db900a600480c71daa00d42148ed91d4202d476d857f0776038c01491b91c6610d476b84b7020e123c42c4107820e01941c840c7801200d42148ed91d4202d476d857f1abe030c8dc8e33086a3b5c25b8274816b002401a8f9d18ca04342c986d7045100d607180091abe3a8406191b91dba00d4004920109463b547ce8c65021a038c8dc8e331d42048401c8d5f005e1b5c05a80c70aee15f476c84250e9e3b5c25883ad02c5031e76a8d5f005e0bec2d480c71db102d67ce800918ca043436b920109463b5409b8d5f036e314476c841307d6276c4cd82d902b100d676e8e331d42048476d857b096a445c05a4009801200d410b4133885606fa06bc1370a2d00d61ac8009a372035c004836504f6039462c813f18020494099835f284600d4162877f1ae61d7c3ab87a50ed60b8436781af02d20d8c91141af8aee08a419f4133826605661af9422827f002406b836506be508c099800901ae0d945e4827b18b20d8c9118a6b03ae04dc07294230efe231c3af875d05421e5407f813f046e095c128826b04d207ec47d92bb0df21ca4147813905f6491c0ff84210896373209fc02117564a7a01ac0d706c6002406b836504f600e4a11812301ca31643bf813302aa1d5c169895b005e0b149118035084a3cd2099c1c3038e0a3c3bc8a6a81970eec3ae8757219a0b4c0658d7281af3e740688133027e34d48dc81b9035e048c98d80ff03664c3c2478729004215dc2cd85af0b5a0db405b827302b20ab45258fcd1fca3f7416280d6835f0a8409f800902b209240e7413f86d63e72004c13f06d6002409f91b904b20a841b681599a6a06e40d7815921163f3212cc365027f00247ce82b728460af414781c3054246e413d826d04b20a42004c2a31f3a4b041af8f9d284609b44dd83270e521c944d38009027e14ec4d742a3a5820344099931b03664c3c07f848f0aee166c2d785ad06ca1ca41b6836b004209cc0dc80b7024a24e48ea8a091fca3f7460380d68523370c8dc8e8302b23f3415b8fb502460af47ab81c30542039437082dc851f3bac0aa8d8684f7354c0aa8e4882f31a1423e817884e737440ac8fe0837306e46a9425f9cb225d212cc0e5058a048c60d877e8373056473f400d801a281a0d9c0d102662dbc07f8021053a479c05b41af9aa6368c6af8dc3118e36c20d3c00722f5066e06880a482cf196455341358af60bea08dc24927790466379838281db2aa42c240e982ce413206bc3bb096a0b6a05cc55d08920c0200fc3d7035d006600f80190e4a02e406b85e513d5035e00f89e700331c9400c872921bd006605c8ad901d2006407680d7017103b62bb8b8f0c7e11d458885e5108a180c4ce401981d22b6405c863f003e1b9c19387250e3633d44d08a7b01da1c04423884510861e2c3e087f5023211d46618495239e147c561828905220a3c09e83d307aa45ec1898d1111522a2458381eb0032290c3c082410bb217a40d341198e4a2812076cad90e4a1af435d90e90d7103a656c83270e4a0a5407680e90d621af435d825915f903a607691b315b202e4392871b19ea3384423878b1a220464549813d285203a4392832715b246cc0768d1102322a4c09e926d052a0c4c30c8bd901721c6c67a8ce1108a1f9c24882a30ba60e5481a89f882331c9450280eda3662b6405c80ed02322112076c6b32122092c07641198aee2e3c34d87c10bca177c249943508ea2e348748bb281d325e44c8944b137102e6392872921be03a431b872907d20c9c00f8ad90e4a1c9c51381b313d202e4276869b0d66046445f88bd153619141b88700823313b434d86b3021311d408d40e98e520c9c00f93eb01d2153c12f87250e4e2b6405c8109064e007c2a780e927d6097ca4d4109a1be153c19c83590212000496f91f8821324bc4a28a77124103a619393eb003e18e40f587290a9e20945f6867f283a51949b0835700be2e02063c3b5018d007e00f87251442007c39380e9143e1c94393908e81d31c9c50b40b981263d8c5d840938aba0bea00fd0e9064e1aac39487250e36046404990090c12007c922926d204642f4343835905d6409c522401f827a1c6c39485750e8a1aac412872515b21aec19392930e4e01c49f5819b0172)) (q (ReplayFast.packedGroup 6 0x36636b8112802308ac06c80ef013a07ac0708687061a0c4c07e8f291e66064407591b301fe1ff40408a2906b21a1479980110e620d2429b40ff80f63d1c07f802d11fe10ea008c7310692004484a817280231cc41a491b9144200446b48e2880231b2c00840ff80f63d1c357802c81fb032c06c822b03d603843438313061a1a1404e87fd01023ccc0778359237203ac39883490a6e47c45cb8e111f6236c47b68f8902b623aa06cc1eb01c202743fe823101021cc406c8687062625bc5dd92af21ba0b7c91b825281c33ca411580e10ba241f4077d1b3247103860f587fd0b6d03661a48730819707ac11582ab06a60c3205fc05f1ad902767948347013902ee23f8074813b51fc8c9407585da051481686f30aae4fd429b802d0cfa1a140c881a0809b4ad48fe4049a02e0baa012c72f05f60db4395872f00060a0401283630cd21994330835706d209e41418285088234dc06581371f3a36a40cc81a3026e415c54c91c5045d0096393802506da4b1c05382fb0e56011c140810f0cd20d8c55a402580920d2417d8025023a19a4393836d0e56011c13c828108820d8c1b483570196078c0e78102804b1cac1b6804700921c9c1a4804d05f609e414091df01fa126c03a83a1004a154c0f6844123720d8c1b48357019640e408181e2804b03f403a83a101f61c9c13c828506da245c29f8025053246e431183e7005a40e426c817f083a0ae4020835702050136250827f20ee4e42024c8af272e029c17d836d272e03ac395804704f20a041b1836906ae198433287270cd22ad40878049052a41c402682be8093066469882b50271011e11f8002804705d45d4802d01d62dba008c0ef14610016002810d188e00140bb8d5300d2051c0a28e7f256a00b424593f500224ef43c293fb22ae1a1c0b9815b000207cc724401180d2051c0a292b5005a4fd47418c47000a05dc6a98e7f01c239240ad836f192e50ac827915703be1c2c13b400580d2051c0a28c471bc6001474192b5005a008c0089193231219fc34380bb03ce01240d084810885008e0348147028a001495a802d1cfe0384724817302b6354c9df80d9245e464c8c48805020900161ab8011000a07ec6f18e6b017e01a41858147028a0d6408290571c92017408f8345068e04449179041122e05cc08581070aee03fc00040059cd601a41ac8e49028e05140238685054207ec6f180bf068a0444002863b013a060c5da80232102410c0c98e5f1ce647cc11d89310da63a5490381371b520f62002c069245e00149e541119cfe39ac6a9822b02b623ac91c8e5e800b0d64724800506a647ca002cde31cd60d1c1a98069028e05140238491054202fc1858309053e0e74113800521ed043673f8c4702ee354c0b9815b06b23922008c0691cd639fc00882011aa650043dc805d03fa393c1788de320ae48c494990651cbe08ec2f5401180d203847248011025247cc74a92072086097a008cde31cd601a40708e49021a410c8278e4f05420d4c0088e82821b01a40708e4902e639cc0348de31cd602fc73f8c4702b6354c3dc940100be01749e583db20ae1f8c87b80db0542124415f81db032e41940b792b51cbe0694388823b0b860434498400583f603ac623941d0276410c73990811cbe08ec0d489310f220014086c6cf188e1b340ae86d31d2900162e185c9034a3a34002874a8217410c73992af1d2a41f472f823b0da624c2083d0431ce60a849578bbb1d2a123c83e8e5f03521e443f587be81c325bc075819b06ca39fc1b68e6b1bc603840838e7281c30d647418de3047a30846a983651cfe080406281c701c102ee0fd8d53017639ac115823d20864fbc7398755038e229a083c36d1cd602fc82183511c9e3a0c61081c103fa08f46a980e181c209a207fc6a721a21bc406d8145028e03fc12786d705d60cdc1ac92b481ff036c0b540e38c9205b206bc6eb0d7d034619e8bda819719940ec40478652011a064c67d02f1031e2ae829a816b157414b40818de62b72024c1ab03c100d611f907e806718841a74029845621d2013c0c51099008e1a182fc8023070400840218dd2330a00bc9cd0e4a273a006c08112f500260068365002e00249bc800d043a05dc66493411946070490f82370de21bbc0fd8c89023a311c09080c90aee27c42ba8950802f00240bb8c650de61bc40068017085215a446c82290432117c1b28c88802f00240bb86ef002e33ec345868100461384212802108820e1408c402380124de4006832f25810086150800926f2003410e82b718ca0084664400d80124de400b91ff02ee294c378800d18c9008662388c719ad005e004817706b20d342a24009802e0d6400480231d72005c0108ead1da208e48dc8e33059606ec6af80c501a24c3c0138ed9237238cc014812306d63b0a014c039005e062a013c5ab084a031c76d402386da005a010c0d1004603449878d5f009200bc8dc8e3301a24c3c75c80c50b5e3b642bb8039024a0eec76c8eb912820724893401780123e7401082b71d860af475182a11d4246e47198d5f002e3b6401380288047092405b8023021500a60e180c3024200e401783bd26d9009e00480171db200a47ce8021056e3b0c15e8ea303860a846af8ea1018646e47198121007200bc1628ed104aa00cc011802702de02dc02e80d3020229ac24781ff006a) (ReplayFast.packedGroup 6 0x87a030c01302e61244198801928f246cc14a85470c821d64499835906ae179484a825d04ce262a008c0610021017e00b824a80230cc402f929315b2004c359801100c62c5c59383d10dfe23641c1809316d5004602f833109222b6437f87250a8e4a3c16782f70c12183c0338f6500220bac130874f104e03ec052843e8023151c85b8143002245c2033c05f0a8e405a031c33100be4a4c0b98ad90e4e004c03189c514c22c6c1e8855d0d662fa45b5406380be2714198929302e62b64009824b002e26fa02fc01315b21c9486f805f08ce0264030806300ea019c2f28b1880eb2b64032c7270e4a1bfc515406380be0184009872713ee025c56c872521be017c030855f2942270a030c72700c22b6400980e70bca26ca030c0130bda2b6202fc01315b21c9486f872702e61bfc376805f00c2278c055855d0496079442189d3032a0d7455989c080c3004c56c872521be2e3c093869b0d661574084405f95b21c9486f872702e6004c02f8b8f00c2018c1128d1b06822b92031c6ff058226cc2f2898e80c31a6c030847507ea1f8424940618dfe02b42f289f480bf004c56c872521be1c9c37f89e30156017c06385e51639017e5408a8d06822b8a018c31d0aba0b54125401b88ce037a009c01302e5005e2ae81e480271c943938a270e52283c5b8871b0062004c00d8cf5140a29bc4ed40138062006c5b88725002626843938a270e52283c38d89db00be084431f89b901ba424442388431026403c10494ad04ce2ddc00b405f957a27ac53389f929422882018c725002626845b880892366344200dcb710e4a004c4d08729141e119c00c8a05139a02d44dc40138e4a1ca4507871b05420004009801901f2053467a803080271ca439282a100021c9c5138a0f0e36006c1938ad9295e0bdc50c89db13d61cdc22482110c72004c0f58d1101ba0d84423909080371c94393871b003604f451389cd145e0c6c06889b880371ca439282a100021c9c5138a0f0e36006c49489eb13b628bc533901313f1016676985151f9d01562af84eb16b100ee317881480531bcc21080d5033a038a011c72100521cac14a91b30cbe00ec1ac836b231241c48db82bf03ee4fb401181df24721b341d285d280771cbc33186690cbe46cc393872100521cac01d829505421bcc1758059057e4aac0df811d247237640508d0300c201542a9874504160ffc203835506162e2c03182230be20abc02f40639f163ecc70981e31ede23ac6d9406180b24aac390803b0e5e00a417586630cbe018404a8531019d01868d9829500b20afc91c872100521cac10784d106410166172833a80ab11842ba4029852a00a4189805500761bcc8058058805319a4397802880bf05943b782b1219e0ee47fa40298c321bcc0f581d300521c9c185901308b2154c69181728053015402f8287065612448db900b03e200cc14a80b30d9607d45ec81eb03ee12c4395803b21ce018439380a31bb203aca1582b9005a123c17d8173000643741318aa103aa018c0148b0500ca35ac773406582b615ec6e240639a2a091456a815b123235dc6d281c51b41018687392aa80bf015402f90212495016e2148b9280ab0b9c01d82950de60afc09680f700aa05d402cc1d100ee338a02ac65f00c6016c0a8819680770f2c09b803b08ca0152028c2c71b2500ee14a81370e561244379803b0c4607dc0fa805104fa03ec251831e80a30f2c0fc924080770a5418980eb0de60b9415f81d1031e020c02c814a8063005c76e831b0df63b2a015c3d1089251740f7401b8a8e0bfc9cd401187224a4c1c7400b803600c400580110de64fac61380630dba1b5c0f3401b802207ac89780811e6608ac00d85370e5a02ea00dc0110e5a0bb4018822b00360c2491d82ab2971006e005801103d6020489786d70035002e115802b007600440f5912f01023ccc11586f300a20184184835904a600c400590b301e2045c127806300ea2ac2030d453232501460f59453062500ee00881eb00760144a29813080a308ac0f5803b055601e201dc01103d61ff489780cb24fa514c189803b0d8a136c078872d13fd00ee0088f290456032c93e803b282e07aca2983130ffa44bc7998061006201447a3844507860ea405f846e80c31cb4008403ba0fa40ec361817c80570aac1b3400b80220144115803120fa3ca4a0b927d001600ac07e8172805700447998f2922ba018402f843b184e00ac8b284db0751002e008872d05f607ac3fe8011045600c483e836f0e5a3ca4a0b81fb010244bc1df803b0016340c6c1830901421b3c69b837500362eec82b848f00ca018c613802b22ca0cd480191e311ea24da01dcd031b061b3c17d8ab5008215ec2bf8dcf048e056c730400b807600e4732800b1cb63974729857b0cb62312018c0110d9e02740f587fd225e020411581fb054250a417491b301de46e4656872d01c2032436282eb0aae12a405784f51b06340c050817305f62ad402082e30f4603fc866803b0072399443980311cb503fe6ce888c815f3d1c17d8d151bb2340c050817301fa02bc01780ff16124e9a07fc02f01fe056c2bd8e1c81ff17c46f640af81fe040c0578d650af63692081cd950af6358a07fcd2d0af634f207ec0a10aca2cac0ad8b351b42354469d8a0b1b21032614a86f302fa006c17582fb06ee0322070c2950de6))) (q (q (ReplayFast.packedGroup 6 0xbc404c809f006e00b405f403788ea026405586bd042a00dc063828b010501765c280ae80b70a9c3508070801f1964007401d803a0222023c047011100a60148088800f001c04440579722022201ec03d0111000e001808880ab23f4044405383a20222027c1cd01110136027808880932034044404583120222020d3d3011100fe39580888077192c04440398c920222019c647011100be3198088805b1cbc04440278cb201d2012c66b011100563438014804718a405c40098de60022010c0cf01310076191802280230f44322870710861fd428f86710cde00ea007c4ff0d4e032456d400d8a8601ca004c3250695001e0128172800b05dc18b8009000e003c1a48005055e004400e802701b22dbc006401d86920bec18b817701a623440068271003a02dc2bc807d00fe035c31d805502f603dc5bc401186ae001c18b800f0692009c06c80110041009e0bb8f331e52035c0b8912f0c7607a403e816d00ae014c0514021800e003c1a4802100d60f8406b4021862e003c1a98007069200340bb8f331e5208b40b8912f0c7600cc03e803f00ae028a008c17705da0a54051806b062612a4308813306b5003e003831700f603ac9cb8be50292029c298852f001e3d1c21280d106f6069a007c00700120c5c007801100f64e5c05380eb029201bc1b7904f01921ea4838401180f603ac18b8149277a4fec13880d8801f001c03d8009272e03ac0a4802f237205dc0488309005a02dc02e810120ae12a4255801100ca0a846c180a700720c5c1a980a1057e48e400786cf0e56340c27a82fb00820b8c3d180ff2199003e010865905f613d46818d830072003c02080270092088c0228f690da63642024cd751ade15e46b8402d862e01ec0758149061245ea003c009062e05dc7ce90dd00f603ac016814902960134003804923324112024c3170b620d1c024400780120c5c0bb8f9d00f603ac86e8149000e45ec7a3402f805e002620082a50b4e0022017d1b902ee34fc066802f1a82354c9cb80a7026a3542017c177237234fc03d80eb02960524066831702b639249cb80a71c8e00bc8279043192e50ac71a90f90952080c02d8e45016215e452691930122002a02dc0d5014900be0ad91b902ee34fc72493971c8e029c03d80eb029600bc0a480cd0142037c7a3842501a2016c0f8818d207e390c47a8e41080a0ec44ea83e301161f0c061873281bf34fc0ad8e49272e391c05380cd1c8a15e417d40cd9aaa056c72540c382ee34fc061811b1646072c0ad8d48818741a40ad8d47038e3522037c07b01d6033406f814880b300b411983a506f20c8200ed1b9243e01649de836f01e201bc07b872124c60072037cdc51e5e3f3c0ad817280b3487c07c8e851b8a3b4c79780591f9e03d409080c300de03948d180e70ed61db47ac8763222248e40a0934f12260c6415c808281f303dc39092630e3e00761108013003a177c0a7898c81ef0bbc5fc91aa81eb3a146e28ed31e5e016409082c3056503c600d81b102a502660748098804f00e40178123004d01860cf896d00c103be0cf90a900c103a639080890e3e037606e8012818315a406040e782ae080c10940518b6a0142071c0fb0059038637280f2808b06f402240df80ca137a06ec5e500e1019639086c70d8216da002d3970009006e1748064800b001400d40d9800a043a006c0050019035e002918c81a3001413140cf800a495a065c00516d100d600280348193001464240c7800a17aa05fc005227d02ee002889a8167001444c40af800a27ea056c005132502ae00289ba814700142a8409f800a281a04ec00513d902660028a30812f00144e74093800a288a044c0051451020e00289a2810300142ab4079800a277203bc00512f501d6002863c80e3001450d406b800a154a033c09f17ae01ac18a83e507ce0a7401640658db21b7c37880e880c7001420b4061800a103202fc05f00c2366c0fe8d7c80c3080c1008f4280bf3d347c681ff1b69011601c81231af50016394800480330f3c11a400f801e00642bd804480ab194c1544017802e42c2028c4730d3e035a021c29501b20baa00ac0150b9d00ae314802a8027004c51640318692405a010c0050e61006e25081ab0a724e4200cc0431e19004607a82f302f900160088019000a004c56c86ff0e4a26a417d8173000201440098ad907121a7435987250036269c16b828b0062026401087dd024e435408a403195b24a4c87c854d138a0d7c2ae8fc4803705cc56c86ff0e4a004c073801b252643e419989af0062061a00dc17315b21bfc392801b071500460b980130032001456c805501ce0bec00886ff0e4a00043938a2b00be0bd44e2405580aa0bec0b980050e4a00040098ad90022006402f82f5135d015639389b680232b6400c801100c901463938a2a8023004c56c8019294e1acc392863f0132177c2f2883b14ce1ab4008812e80330064392800502e60c9c00082f725be0bb2008d4a114290016008817300321c9c19891b3092251e402a89b705e227dc56c801315ce47944ec8845052a01844f485470c8211fc167875900e225dc1a9808d057e203c8dc923900a20012030c7df00262b6439386b314ae2f8202ac01315b2004400c82fb09220cc4a3c829500c201544e9869b0bca177c3ee89d50ed22d4a02ac2fb00262b6402a85e50e4a) (ReplayFast.packedGroup 5 0x2ac22481730c7e1af407984e30c520c040048005217a0bb406581eb28520c4c000801b28a500260018629013218fc05586bd017602cc04f83d100120bec05f844903de00ac01190b101e607943e88849076e513439c80c501d9002604f8099000618fc02e800507d200248d98345217a40a4047831702e601dc04680108013026405580ad06821af4a3988470f160014001856901de090403b832503d60c4c87482890d0e1a4c1688092800b05cc0018099027a001404f83e90156002c8d98345001203640478077011a004417d80bf002d004604180ab06921cb46dd801306be0b5c6d8400b8132027c03680af01561af4056834128e600f442187f521d25084049809d0bbe03040094005827a05140a38173000a00440048099015602b41a086bd28e6210c3b3884710261f44001863f01ba1cb417d820904ca002c0af808704563ca403892390bb2505c049400b813218fc10482650892002c1f7807106fe176404e80930d86193c00a816a8017021c0ad800b0ab2480a008c17300ee02341f49401000a0514001862905e2026405586bd01d200440098063003246cc06380cb068251cc0ee88470f0e08140c087cf0f2500660b980ab0106036416b904d1b4d00460b98077011a0fa4a008005028a000c07480990e5a0bec2248011006a020400c80d91b6e36f40b3855f022e2a9405740198006112431486f3013202ac35e82952366093c06580af0abe0c02008c1730de637346dd816701b2405c8738042800b05cc00183e9062e0c94191830500ee500404680050e5a0bec2248207015a009c0c64005810602ac074801305ae018c1a4835f1b61000e04c80ab0d7a00fc01b802d007602b41a0947310861d9c00c8077002205cc04683e100060c5c17c826e80070264055803b015a0d04016801900ee004401f800707d2000c936800523ee46841ac819700bd000e016803b015a02640558341003201dc008817307c200e404683e9007e03a40018145028e500495a8dc31b6a00d406c801d00b2015a008c099013e02fc008400580d20254023817280070d6400c8077013202ac01d80ad06821af4a3988430ece00b401f80070de604f4185803d07c205cc029808d00060104002815e807b026404f80bf0179006604c80ab007602b41a086bd005a1bcc19281eb008a00f4027809f017e006201dc03b009a453a01dc17300ee0d140f8803b000e096c8d992bb00aa0fa48f780ab007e004c04182d700e202340c2820d06be35e201bc09d05e2026405586bd0dce01c401b802d05f600fc00985db171e024ca5080af08e6453460487db051620fc0418703018d00de04e80710d3e)) (q (ReplayFast.packedGroup 4 0x403c803f002600bc00385db012600cc01240058156000403c8003000a21143ef879b007e004c017800701320a2c34e82d7005a01c417d85db0daa024c0578033009200940cf8029059a01541a080ac800b00bc04c8703003e02b2001c0030e5a0372001c009015e02640558003017e42c4422800501061b9c35e809f08f6086c0384005813202ac00180bf2162211c00080790de646cc00580048007000c04c800100f2003417d855f015e00268748008801b156487c800c8007026431f80ab0d7a1c0400180ab0646020c145832500ee0c5c55b80708007026431f80ab0d7a1c044228799108e000403c8173002201dc00a8005236645ec04180d90512036c001809c802b1f3c01880af002201dc31580990c7e02ac35e8701108a1f9c42388130f16000403c809d002a45ec05680cb06821974396801303ba090c2238a210d6a02a41ca8aca802b1bcc33f8687052a0682008c00100f21bcc005c1eb0c76416c004c0930bb201c2002c099015602b41a0878b01d201dc120806100c5000e5de818500e100060028009012a15642b383e902e6000c17d844900120014314809901561af48588301108e09943e88001064a01dc065808d03e20d141f883ef011e019c18a830317ae0f3c1be808502c2020414e8435063d000617d80990006) (q (ReplayFast.packedGroup 3 0x210c807800301064a1c03b872d05f602ec0598005013a180404f8173051a0c6c056866d009629942ec8092800b05cc0018083013202ac35e8001004200fc04b833d2122210c807872d05f602d41c384f1013d000e04c80ab0d7a0004010803f012e0cf48488843201e1cb417d82e9000602740b994ad016a01dc04f832f045a001431d90f921a2156409e9431049a038c056809b23610016000809901561af4010803f0006027417484910e5a0bec31f80e900f21124038800f0bb202bc049855f0d860382001c001012e026405586bd004200fc19e9091108a01c42ec8051012643a4057400180e2000c0028083003a) (ReplayFast.packedGroup 2 0x173013202ac35e8001004200fc04b833d2122211c409872d05f6001403c863f0412072422486291086403c0018083250e212439c88450f321f4414980bb01660a3418d8387251a18141f883ed018a05541dc91590b0e04ac02d4005813202ac35e8001004200fc04b833d2122)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31651 : (runProg 6 (evenMask 217) (s31651,get4 s31651 0) p31651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h46 h52 h62 h64 h74 h78 h79 h91 h96 h103 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s31651 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1090,(R (R (R Z5030 u15 15) u79 79) u114 114),Z1090,Z1090⟩,⟨Z1962,Z5992,Z1962,Z1962⟩,⟨(R u53 Z2731 53),Z6972,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4093 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1223 96),(R Z5212 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2117 121),Z6329,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2935 121),Z7254,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R u74 (R Z488 u66 66) 74) u78 78),(R Z4796 u78 78),(R (R u74 (R Z488 u66 66) 74) u78 78),(R (R u74 (R Z488 u66 66) 74) u78 78)⟩,⟨Z1478,(R Z5490 u91 91),Z1478,Z1478⟩,⟨Z2272,Z6606,Z2272,Z2272⟩,⟨(R Z3232 u64 64),Z7425,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z864,(R (R (R Z4922 u15 15) u79 79) u91 91),Z864,Z864⟩,⟨Z1734,(R Z5781 u62 62),Z1734,Z1734⟩,⟨(R (R Z2475 u46 46) u64 64),Z6799,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3505,(R Z7623 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1118,(R (R Z5048 u15 15) u79 79),Z1118,Z1118⟩,⟨(R u103 Z2007 103),Z6062,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2750 117),(R Z7005 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),(R Z4167 u114 114),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1288,Z5297,Z1288,Z1288⟩,⟨(R u74 Z2175 74),(R Z6386 u46 46),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u57 Z2955 57),(R Z7303 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4845 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1521 u32 32),Z5551,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2318 u46 46),(R Z6674 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7447,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z935,(R (R Z4949 u15 15) u79 79),Z935,Z935⟩,⟨Z1799,Z5807,Z1799,Z1799⟩,⟨Z2493,Z6824,Z2493,Z2493⟩,⟨Z3583,(R Z7674 u46 46),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3881,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1151,(R Z5092 u91 91),Z1151,Z1151⟩,⟨(R u103 Z2027 103),Z6210,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2810 53),Z7194,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4652 u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1342,Z5382,Z1342,Z1342⟩,⟨Z2216,Z6466,Z2216,Z2216⟩,⟨(R u121 Z3026 121),Z7348,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4875 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1571,Z5669,Z1571,Z1571⟩,⟨Z2375,Z6749,Z2375,Z2375⟩,⟨Z3355,Z7502,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4969 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),Z5834,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2585,Z6851,Z2585,Z2585⟩,⟨Z3641,(R Z7723 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4036 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1180,Z5164,Z1180,Z1180⟩,⟨(R u103 Z2064 103),Z6274,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u128 Z2894 128),Z7224,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R (R Z4749 u15 15) u62 62) u78 78) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1419 u32 32),Z5414,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2241,Z6546,Z2241,Z2241⟩,⟨Z3094,Z7399,Z3094,Z3094⟩⟩,⟨⟨Z771,(R (R Z4896 u62 62) u78 78),Z771,Z771⟩,⟨(R u96 Z1646 96),(R Z5707 u62 62),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2413,Z6779,Z2413,Z2413⟩,⟨Z3430,(R Z7561 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z5012 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5864 u62 62),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u52 Z2672 52),Z6912,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3713,(R Z7759 u46 46),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1101,(R (R Z5035 u15 15) u79 79),Z1101,Z1101⟩,⟨Z1966,Z6009,Z1966,Z1966⟩,⟨(R u117 Z2737 117),(R Z6978 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z242,(R (R Z4101 u15 15) u79 79),Z242,Z242⟩,⟨Z1235,(R Z5219 u91 91),Z1235,Z1235⟩,⟨(R u121 Z2125 121),(R Z6336 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),Z7269,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z493,(R (R Z4809 u78 78) u91 91),Z493,Z493⟩,⟨Z1485,(R Z5500 u91 91),Z1485,Z1485⟩,⟨Z2282,Z6630,Z2282,Z2282⟩,⟨Z3237,Z7429,Z3237,Z3237⟩⟩,⟨⟨Z887,(R (R Z4930 u15 15) u79 79),Z887,Z887⟩,⟨Z1743,(R Z5786 u62 62),Z1743,Z1743⟩,⟨Z2481,Z6803,Z2481,Z2481⟩,⟨Z3534,(R Z7639 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1122,(R (R (R Z5052 u15 15) u62 62) u79 79),Z1122,Z1122⟩,⟨(R u103 Z2012 103),Z6082,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2756 53),(R Z7031 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z281,(R Z4359 u91 91),Z281,Z281⟩,⟨(R Z1313 u10 10),(R Z5305 u62 62),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u74 Z2180 74),Z6406,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u121 Z2976 121),Z7323,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4859 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1531,(R Z5560 u114 114),Z1531,Z1531⟩,⟨Z2322,(R Z6690 u46 46),Z2322,Z2322⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7453,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z942,(R (R (R Z4954 u15 15) u79 79) u91 91),Z942,Z942⟩,⟨Z1815,Z5813,Z1815,Z1815⟩,⟨(R u128 Z2497 128),Z6830,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3591,(R Z7682 u46 46),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3885,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1161,Z5111,Z1161,Z1161⟩,⟨Z2044,Z6222,Z2044,Z2044⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7198 u46 46),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4679 u114 114),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1353,Z5389,Z1353,Z1353⟩,⟨Z2222,(R Z6480 u46 46),Z2222,Z2222⟩,⟨(R u121 Z3037 121),(R Z7358 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4883 u78 78) u114 114),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1594,(R Z5681 u114 114),Z1594,Z1594⟩,⟨Z2382,Z6753,Z2382,Z2382⟩,⟨Z3375,Z7512,Z3375,Z3375⟩⟩,⟨⟨(R u52 (R u4 Z989 4) 52),(R (R Z4974 u15 15) u79 79),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u68 Z1859 68),(R Z5842 u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2656,Z6858,Z2656,Z2656⟩,⟨Z3647,Z7735,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),(R (R Z4053 u15 15) u79 79),(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨(R Z1203 u32 32),Z5173,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2072,Z6294,Z2072,Z2072⟩,⟨(R u128 Z2905 128),Z7233,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4754 u78 78),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u96 Z1433 96),(R Z5427 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2247,Z6552,Z2247,Z2247⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7403,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4901 u62 62) u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5759 u62 62),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u103 Z2432 103),Z6783,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3456,Z7578,Z3456,Z3456⟩⟩,⟨⟨(R u117 Z1056 117),(R (R Z5017 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,(R Z5871 u62 62),Z1924,Z1924⟩,⟨(R u52 Z2679 52),Z6933,(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3725,Z7771,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3793,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1107,(R (R (R Z5040 u15 15) u62 62) u79 79),Z1107,Z1107⟩,⟨Z1971,Z6018,Z1971,Z1971⟩,⟨(R u117 Z2741 117),(R Z6988 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z250,(R (R Z4108 u15 15) u79 79),Z250,Z250⟩,⟨(R u57 Z1245 57),Z5228,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2157 u46 46),Z6354,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2943 121),(R Z7279 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4820 u78 78) u114 114),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1497,(R (R Z5506 u62 62) u91 91),Z1497,Z1497⟩,⟨Z2289,Z6653,Z2289,Z2289⟩,⟨Z3256,Z7435,Z3256,Z3256⟩⟩,⟨⟨Z895,(R (R Z4934 u15 15) u79 79),Z895,Z895⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z5794 u62 62),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z2485,Z6813,Z2485,Z2485⟩,⟨Z3547,Z7645,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3859,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1126,(R (R (R Z5056 u15 15) u62 62) u79 79),Z1126,Z1126⟩,⟨(R u103 Z2018 103),Z6170,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2781 117),Z7183,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z310,Z4579,Z310,Z310⟩,⟨(R u74 Z1320 74),(R Z5313 u91 91),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2189,Z6426,Z2189,Z2189⟩,⟨Z2999,Z7333,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z581 68),(R Z4865 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1539 96),(R Z5570 u62 62),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2330,Z6718,Z2330,Z2330⟩,⟨(R u128 Z3311 128),Z7461,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4959 u15 15) u79 79) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1827 4),Z5819,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2502,(R Z6835 u46 46),Z2502,Z2502⟩,⟨Z3596,(R Z7693 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4003 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1167,(R Z5151 u114 114),Z1167,Z1167⟩,⟨(R Z2055 u39 39),Z6242,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2845 117),Z7212,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1367,Z5396,Z1367,Z1367⟩,⟨Z2232,Z6510,Z2232,Z2232⟩,⟨Z3062,(R Z7366 u46 46),Z3062,Z3062⟩⟩,⟨⟨(R Z650 u78 78),(R Z4888 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1638 96),(R Z5691 u62 62),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2397 u78 78),Z6759,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3385,Z7528,Z3385,Z3385⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4978 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),(R Z5852 u62 62),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2661 u116 116),(R Z6874 u46 46),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3675,Z7742,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4061 u15 15) u79 79) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1210 96),Z5183,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2083,Z6306,Z2083,Z2083⟩,⟨(R u57 Z2926 57),Z7243,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4764 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R (R Z5471 u62 62) u91 91),Z1447,Z1447⟩,⟨Z2261,Z6570,Z2261,Z2261⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7412,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4906 u15 15) u79 79) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5769,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 Z2441 103),Z6788,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3472,Z7588,Z3472,Z3472⟩⟩,⟨⟨(R u117 Z1064 117),(R (R Z5021 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1948 u46 46),Z5962,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u52 Z2684 52),Z6940,(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨Z3732,Z7803,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1114,Z1114⟩,⟨Z1975,Z6046,Z1975,Z1975⟩,⟨(R u117 Z2745 117),Z6996,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z258,(R (R (R Z4113 u15 15) u62 62) u79 79),Z258,Z258⟩,⟨(R u121 Z1271 121),(R Z5283 u62 62),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u74 Z2166 74),Z6370,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u57 Z2948 57),Z7295,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4825 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1505,(R Z5526 u114 114),Z1505,Z1505⟩,⟨Z2293,(R Z6660 u46 46),Z2293,Z2293⟩,⟨(R u128 Z3293 128),(R Z7440 u46 46),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R (R Z914 u66 66) u114 114),(R (R Z4938 u15 15) u79 79),(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,⟨(R Z1788 u39 39),(R Z5803 u114 114),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2489,Z6819,Z2489,Z2489⟩,⟨Z3566,Z7649,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3866,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1134,Z5079,Z1134,Z1134⟩,⟨(R u103 Z2023 103),Z6190,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2788 117),Z7190,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z334,Z4609,Z334,Z334⟩,⟨(R u74 Z1328 74),Z5339,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2207,Z6450,Z2207,Z2207⟩,⟨(R u57 Z3010 57),(R Z7339 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4869 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1553,(R Z5586 u62 62),Z1553,Z1553⟩,⟨Z2344,Z6725,Z2344,Z2344⟩,⟨Z3337,Z7476,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R (R Z5826 u62 62) u114 114),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6843,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3620,(R Z7708 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4025 u78 78) u114 114),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1176,Z5157,Z1176,Z1176⟩,⟨(R u103 Z2059 103),Z6256,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2859,Z7220,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1409,(R Z5405 u114 114),Z1409,Z1409⟩,⟨Z2237,Z6522,Z2237,Z2237⟩,⟨(R u128 Z3085 128),(R Z7384 u46 46),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z660,(R (R (R Z4892 u62 62) u78 78) u114 114),Z660,Z660⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5697 u114 114),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2401,Z6768,Z2401,Z2401⟩,⟨Z3424,Z7536,Z3424,Z3424⟩⟩,⟨⟨(R Z1018 u116 116),(R (R Z4998 u15 15) u79 79),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u117 Z1903 117),(R (R Z5858 u62 62) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u52 Z2667 52),Z6904,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3696,Z7751,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4076 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1217 96),(R Z5193 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2093 57),Z6318,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2930 121),Z7250,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z470 74),(R (R Z4782 u62 62) u78 78),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1471,(R (R Z5482 u91 91) u114 114),Z1471,Z1471⟩,⟨Z2268,(R Z6586 u46 46),Z2268,Z2268⟩,⟨(R u128 Z3199 128),(R Z7419 u46 46),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4918 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R Z5775 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,Z6795,Z2459,Z2459⟩,⟨Z3496,(R Z7601 u46 46),Z3496,Z3496⟩⟩,⟨⟨Z1070,(R (R Z5026 u15 15) u79 79),Z1070,Z1070⟩,⟨Z1954,Z5978,Z1954,Z1954⟩,⟨(R u53 Z2726 53),Z6949,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3738,(R Z7823 u46 46),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1093,(R (R Z5032 u15 15) u79 79),Z1093,Z1093⟩,⟨Z1963,Z5998,Z1963,Z1963⟩,⟨(R u53 Z2732 53),Z6973,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4095 u15 15) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1226 96),(R Z5214 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2119 121),Z6330,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2936 121),(R Z7261 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 (R Z490 u66 66) 74),(R Z4798 u78 78),(R u74 (R Z490 u66 66) 74),(R u74 (R Z490 u66 66) 74)⟩,⟨Z1479,(R (R Z5492 u62 62) u91 91),Z1479,Z1479⟩,⟨Z2274,Z6610,Z2274,Z2274⟩,⟨(R Z3233 u64 64),Z7426,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z877,(R (R Z4923 u15 15) u79 79),Z877,Z877⟩,⟨Z1735,Z5783,Z1735,Z1735⟩,⟨(R (R Z2477 u46 46) u64 64),Z6800,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3506,(R Z7627 u46 46),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1119,(R (R (R Z5049 u15 15) u62 62) u79 79),Z1119,Z1119⟩,⟨(R u103 Z2008 103),Z6070,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2751 117),Z7009,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z277 u66 66),Z4175,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1299,(R Z5299 u114 114),Z1299,Z1299⟩,⟨(R u74 Z2177 74),(R Z6388 u46 46),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u57 Z2956 57),(R Z7316 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4846 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1527 96),Z5552,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2319 u46 46),(R Z6676 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7448,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z938,(R (R (R Z4950 u15 15) u62 62) u79 79),Z938,Z938⟩,⟨(R u103 Z1802 103),Z5808,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u128 Z2494 128),(R Z6825 u46 46),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3585,Z7675,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3882,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1153,(R Z5099 u91 91),Z1153,Z1153⟩,⟨(R u103 Z2028 103),Z6214,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2817 53),Z7195,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4656,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1346,Z5383,Z1346,Z1346⟩,⟨Z2217,Z6470,Z2217,Z2217⟩,⟨(R u121 Z3027 121),(R Z7349 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4876 u78 78),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5673,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2376,Z6750,Z2376,Z2376⟩,⟨Z3357,Z7503,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4970 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),(R Z5837 u62 62),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2613,(R Z6852 u46 46),Z2613,Z2613⟩,⟨Z3642,Z7724,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4039 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1181,Z5165,Z1181,Z1181⟩,⟨(R u103 Z2065 103),(R Z6278 u46 46),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u128 Z2899 128),Z7228,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z387,(R (R (R Z4750 u15 15) u78 78) u79 79),Z387,Z387⟩,⟨(R Z1420 u32 32),(R Z5421 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2242,Z6548,Z2242,Z2242⟩,⟨(R u128 Z3097 128),Z7400,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z773,(R Z4898 u78 78),Z773,Z773⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5755 u114 114),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6780,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3441,Z7567,Z3441,Z3441⟩⟩,⟨⟨(R u53 Z1041 53),(R (R Z5013 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5865,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u52 Z2673 52),(R Z6913 u46 46),(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3716,Z7760,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3778,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1103,(R (R (R Z5036 u15 15) u79 79) u114 114),Z1103,Z1103⟩,⟨Z1968,Z6010,Z1968,Z1968⟩,⟨(R u117 Z2738 117),Z6982,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z243,(R (R Z4104 u15 15) u79 79),Z243,Z243⟩,⟨(R u57 Z1239 57),(R (R Z5220 u62 62) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z6338,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2940 121),Z7273,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4811 u62 62) u78 78) u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1487,(R (R Z5501 u62 62) u91 91),Z1487,Z1487⟩,⟨Z2284,Z6634,Z2284,Z2284⟩,⟨(R u128 Z3243 128),(R Z7430 u46 46),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z888,(R (R (R Z4931 u15 15) u79 79) u114 114),Z888,Z888⟩,⟨Z1749,(R Z5788 u62 62),Z1749,Z1749⟩,⟨Z2482,Z6807,Z2482,Z2482⟩,⟨Z3540,Z7640,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3841,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1123,(R (R Z5053 u15 15) u79 79),Z1123,Z1123⟩,⟨(R u103 Z2013 103),(R Z6086 u46 46),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2757 53),Z7173,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z4361 u62 62) u91 91),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1316,(R Z5308 u62 62),Z1316,Z1316⟩,⟨(R u74 Z2181 74),Z6410,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u121 Z2978 121),Z7327,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4862 u78 78) u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1533,Z5562,Z1533,Z1533⟩,⟨Z2323,(R Z6692 u46 46),Z2323,Z2323⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7456,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨Z956,(R (R (R Z4956 u15 15) u79 79) u91 91),Z956,Z956⟩,⟨Z1818,(R Z5814 u62 62),Z1818,Z1818⟩,⟨Z2498,Z6831,Z2498,Z2498⟩,⟨Z3593,Z7688,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3886,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1163,(R Z5113 u62 62),Z1163,Z1163⟩,⟨Z2047,Z6224,Z2047,Z2047⟩,⟨(R u117 Z2836 117),Z7199,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4683 u114 114),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1358,Z5390,Z1358,Z1358⟩,⟨Z2223,Z6494,Z2223,Z2223⟩,⟨(R u121 Z3039 121),Z7359,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4884 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5687 u114 114),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2385,Z6755,Z2385,Z2385⟩,⟨Z3380,(R Z7518 u46 46),Z3380,Z3380⟩⟩,⟨⟨(R u52 (R u4 Z990 4) 52),(R (R Z4975 u15 15) u79 79),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u68 Z1862 68),Z5843,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2658,(R Z6865 u46 46),Z2658,Z2658⟩,⟨Z3649,Z7736,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4056 u15 15) u79 79),Z175,Z175⟩,⟨(R Z1207 u32 32),(R Z5176 u62 62),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2073,Z6298,Z2073,Z2073⟩,⟨(R Z2908 u116 116),(R Z7234 u46 46),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4759 u78 78),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u96 Z1438 96),(R Z5428 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2248,(R Z6554 u46 46),Z2248,Z2248⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7407 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4902 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5762 u114 114),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u103 Z2435 103),Z6784,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3469,Z7579,Z3469,Z3469⟩⟩,⟨⟨(R u117 Z1058 117),(R (R Z5018 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,(R Z5872 u62 62),Z1937,Z1937⟩,⟨(R u52 Z2680 52),Z6934,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3727,(R Z7783 u46 46),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,(R (R Z5041 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1972,Z6034,Z1972,Z1972⟩,⟨(R u117 Z2742 117),Z6989,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z251,(R (R Z4109 u15 15) u79 79),Z251,Z251⟩,⟨(R u57 Z1248 57),Z5232,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2159 u10 10) u46 46),Z6358,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R u121 Z2944 121),Z7280,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4822 u78 78),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1498,(R Z5507 u91 91),Z1498,Z1498⟩,⟨Z2290,Z6654,Z2290,Z2290⟩,⟨Z3263,Z7436,Z3263,Z3263⟩⟩,⟨⟨Z901,(R (R (R Z4935 u15 15) u62 62) u79 79),Z901,Z901⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z5796 u114 114),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u128 Z2486 128),(R Z6814 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3548,Z7646,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3860,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1127,(R Z5058 u91 91),Z1127,Z1127⟩,⟨(R u103 Z2020 103),Z6174,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2782 117),(R Z7184 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u103 Z317 103),Z4593,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u74 Z1322 74),(R Z5326 u91 91),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2194,Z6430,Z2194,Z2194⟩,⟨(R u57 Z3000 57),Z7335,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R (R Z4866 u62 62) u78 78),(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨(R u96 Z1541 96),Z5571,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2334,Z6719,Z2334,Z2334⟩,⟨Z3325,(R Z7464 u46 46),Z3325,Z3325⟩⟩,⟨⟨(R Z968 u91 91),(R (R (R (R Z4960 u15 15) u79 79) u91 91) u114 114),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5823 u114 114),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨Z2507,Z6836,Z2507,Z2507⟩,⟨Z3601,Z7694,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4016 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1169,Z5153,Z1169,Z1169⟩,⟨Z2056,Z6246,Z2056,Z2056⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7215,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1394,Z5399,Z1394,Z1394⟩,⟨Z2233,Z6514,Z2233,Z2233⟩,⟨(R u52 Z3072 52),Z7367,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4889 u78 78) u114 114),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5693 u114 114),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R Z2398 u78 78),(R Z6760 u46 46),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3386,Z7533,Z3386,Z3386⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4992 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1888 53),(R Z5854 u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2662 u116 116),(R Z6878 u46 46),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3690,Z7743,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4063 u15 15) u79 79) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1212,Z5184,Z1212,Z1212⟩,⟨(R u57 Z2086 57),Z6310,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2927 57),(R Z7244 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4765 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1450,(R Z5476 u91 91),Z1450,Z1450⟩,⟨Z2264,Z6578,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7413,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4907 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z5770,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u103 Z2444 103),(R Z6789 u46 46),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3489,Z7591,Z3489,Z3489⟩⟩,⟨⟨(R u117 Z1065 117),(R (R Z5022 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1949 u46 46),Z5966,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u52 Z2691 52),Z6941,(R u52 Z2691 52),(R u52 Z2691 52)⟩,⟨Z3733,(R Z7804 u46 46),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1115,(R (R (R (R Z5045 u15 15) u62 62) u79 79) u114 114),Z1115,Z1115⟩,⟨Z1976,Z6050,Z1976,Z1976⟩,⟨(R u117 Z2747 117),(R Z6997 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z264,(R (R (R Z4115 u15 15) u62 62) u79 79),Z264,Z264⟩,⟨(R u121 Z1279 121),Z5288,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u74 Z2169 74),Z6374,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u57 Z2949 57),Z7296,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4842 u78 78),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1506,Z5528,Z1506,Z1506⟩,⟨Z2294,Z6662,Z2294,Z2294⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7441,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R (R Z915 u66 66) u114 114),(R (R Z4940 u15 15) u79 79),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨Z1789,(R Z5804 u114 114),Z1789,Z1789⟩,⟨(R u128 Z2490 128),Z6820,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3575,(R Z7656 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3868,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,Z5080,Z1135,Z1135⟩,⟨(R u103 Z2024 103),Z6194,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2789 117),Z7191,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4612,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u74 Z1330 74),Z5378,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2210,Z6454,Z2210,Z2210⟩,⟨(R u57 Z3011 57),Z7343,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4870 u78 78) u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1564,Z5663,Z1564,Z1564⟩,⟨Z2345,Z6726,Z2345,Z2345⟩,⟨Z3351,(R Z7479 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R (R Z4964 u15 15) u62 62) u79 79) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),(R Z5827 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6844 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3632,Z7718,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4027 u78 78) u114 114),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1177,Z5158,Z1177,Z1177⟩,⟨(R u103 Z2060 103),Z6262,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u52 Z2878 52),Z7221,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1410,(R (R Z5406 u62 62) u114 114),Z1410,Z1410⟩,⟨Z2238,Z6534,Z2238,Z2238⟩,⟨Z3088,(R Z7388 u46 46),Z3088,Z3088⟩⟩,⟨⟨Z666,(R (R Z4893 u78 78) u114 114),Z666,Z666⟩,⟨(R u96 Z1643 96),Z5698,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2402,Z6773,Z2402,Z2402⟩,⟨Z3425,Z7540,Z3425,Z3425⟩⟩,⟨⟨Z1023,(R (R Z4999 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u117 Z1905 117),(R Z5859 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u52 Z2668 52),Z6905,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3707,Z7754,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4084 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1219 96),Z5194,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2095 57),Z6322,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2932 121),Z7251,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z476 74),(R (R Z4784 u78 78) u91 91),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1472,(R Z5484 u91 91),Z1472,Z1472⟩,⟨Z2269,(R Z6588 u46 46),Z2269,Z2269⟩,⟨(R u128 Z3200 128),Z7420,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4919 u15 15) u62 62) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R Z5776 u114 114),Z1706,Z1706⟩,⟨Z2461,Z6796,Z2461,Z2461⟩,⟨Z3498,Z7602,Z3498,Z3498⟩⟩,⟨⟨Z1076,(R (R (R Z5027 u15 15) u62 62) u79 79),Z1076,Z1076⟩,⟨Z1957,Z5982,Z1957,Z1957⟩,⟨(R u53 Z2727 53),Z6961,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3739,(R Z7833 u46 46),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1099,(R (R Z5033 u15 15) u79 79),Z1099,Z1099⟩,⟨Z1964,Z6002,Z1964,Z1964⟩,⟨(R u53 Z2735 53),Z6976,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z225,(R (R (R Z4097 u15 15) u79 79) u114 114),Z225,Z225⟩,⟨(R u96 Z1228 96),(R Z5215 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2121 121),Z6332,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2937 121),Z7262,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u78 78),(R (R Z4799 u78 78) u91 91),(R (R u74 (R Z491 u66 66) 74) u78 78),(R (R u74 (R Z491 u66 66) 74) u78 78)⟩,⟨Z1481,(R Z5493 u91 91),Z1481,Z1481⟩,⟨Z2276,(R Z6614 u46 46),Z2276,Z2276⟩,⟨(R Z3234 u64 64),Z7427,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z882,(R (R Z4927 u15 15) u79 79),Z882,Z882⟩,⟨Z1736,(R Z5784 u62 62),Z1736,Z1736⟩,⟨(R (R Z2478 u46 46) u64 64),Z6801,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3530,Z7633,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1120,(R (R Z5050 u15 15) u79 79),Z1120,Z1120⟩,⟨(R u103 Z2010 103),Z6074,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2752 117),(R Z7023 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),(R Z4245 u62 62),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1310,(R Z5302 u114 114),Z1310,Z1310⟩,⟨(R u74 Z2178 74),Z6390,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u121 Z2973 121),Z7321,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4847 u62 62) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1528 96),(R Z5553 u114 114),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2320 u46 46),Z6678,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 (R u96 Z3303 96) 128),(R Z7449 u46 46),(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨Z940,(R (R Z4951 u15 15) u79 79),Z940,Z940⟩,⟨(R u103 Z1803 103),Z5811,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2495,Z6826,Z2495,Z2495⟩,⟨Z3586,(R Z7678 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3883,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1156,(R Z5101 u91 91),Z1156,Z1156⟩,⟨(R u103 Z2029 103),(R Z6218 u46 46),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2821 53),Z7196,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4659,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1347,Z5386,Z1347,Z1347⟩,⟨Z2220,Z6474,Z2220,Z2220⟩,⟨(R u121 Z3028 121),Z7356,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z644,(R Z4879 u78 78),Z644,Z644⟩,⟨(R u96 Z1581 96),Z5675,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2379,Z6751,Z2379,Z2379⟩,⟨Z3359,(R Z7508 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u52 (R u4 Z986 4) 52),(R (R Z4971 u15 15) u79 79),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u68 Z1853 68),(R Z5838 u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u52 Z2623 52),Z6853,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3644,(R Z7727 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4040 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1182,(R Z5170 u62 62),Z1182,Z1182⟩,⟨(R u103 Z2066 103),(R Z6280 u46 46),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u128 Z2900 128),Z7230,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4752 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1431 96),(R Z5423 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2243,Z6549,Z2243,Z2243⟩,⟨(R Z3102 u116 116),Z7401,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4899 u62 62) u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5756,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2428,Z6781,Z2428,Z2428⟩,⟨Z3443,Z7568,Z3443,Z3443⟩⟩,⟨⟨(R u53 Z1043 53),(R (R Z5014 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1914 117),Z5867,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u52 Z2677 52),Z6914,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3718,(R Z7763 u46 46),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3780,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1104,(R (R Z5038 u15 15) u79 79),Z1104,Z1104⟩,⟨Z1969,(R Z6014 u46 46),Z1969,Z1969⟩,⟨(R u117 Z2739 117),Z6983,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z248,(R (R Z4105 u15 15) u79 79),Z248,Z248⟩,⟨(R u57 Z1242 57),Z5225,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z6340,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2941 121),(R Z7274 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4812 u78 78) u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1495,(R Z5503 u91 91),Z1495,Z1495⟩,⟨Z2285,(R Z6638 u46 46),Z2285,Z2285⟩,⟨(R u128 Z3245 128),Z7431,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z890,(R (R Z4932 u15 15) u79 79),Z890,Z890⟩,⟨(R Z1760 u66 66),(R Z5790 u114 114),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u128 Z2483 128),Z6808,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3545,Z7643,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3854,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1124,(R (R (R Z5054 u15 15) u62 62) u79 79),Z1124,Z1124⟩,⟨(R u103 Z2014 103),(R Z6088 u46 46),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2759 53),Z7175,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4491 u114 114),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u74 Z1317 74),Z5311,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u74 Z2182 74),Z6418,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u121 Z2979 121),(R Z7328 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R Z4863 u78 78),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1535,(R Z5566 u114 114),Z1535,Z1535⟩,⟨Z2325,Z6716,Z2325,Z2325⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z7457 u46 46),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4957 u15 15) u79 79) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1822 4),(R Z5816 u62 62),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u128 Z2499 128),Z6833,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3594,Z7691,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z3973 u15 15) u78 78) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1165,Z5131,Z1165,Z1165⟩,⟨(R Z2052 u39 39),Z6234,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2843 117),Z7202,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4721 u62 62),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1363,Z5393,Z1363,Z1363⟩,⟨Z2224,Z6502,Z2224,Z2224⟩,⟨(R Z3050 u91 91),Z7364,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4886 u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5688,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2391,Z6756,Z2391,Z2391⟩,⟨Z3382,Z7522,Z3382,Z3382⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4976 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1865 u116 116),(R Z5845 u62 62),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2659,(R Z6870 u46 46),Z2659,Z2659⟩,⟨Z3651,(R Z7737 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4059 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1208 u32 32),Z5177,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2076,Z6302,Z2076,Z2076⟩,⟨(R u57 Z2920 57),Z7235,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4761 u78 78),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u96 Z1439 96),(R (R Z5429 u62 62) u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2254,(R Z6556 u46 46),Z2254,Z2254⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7408,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4903 u62 62) u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5764,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u103 Z2438 103),Z6786,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3470,(R Z7584 u46 46),Z3470,Z3470⟩⟩,⟨⟨(R u117 Z1059 117),(R (R (R Z5019 u15 15) u62 62) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1945 u46 46),Z5934,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u52 Z2681 52),Z6935,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3729,(R Z7787 u46 46),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1110,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1110,Z1110⟩,⟨Z1973,Z6038,Z1973,Z1973⟩,⟨(R u117 Z2743 117),Z6992,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z254,(R (R Z4111 u15 15) u79 79),Z254,Z254⟩,⟨(R u121 Z1268 121),(R Z5233 u62 62),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2161 u10 10) u46 46),Z6362,(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R u121 Z2945 121),(R Z7283 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z523,(R Z4823 u78 78),Z523,Z523⟩,⟨Z1499,(R (R Z5508 u62 62) u91 91),Z1499,Z1499⟩,⟨Z2291,Z6656,Z2291,Z2291⟩,⟨(R u128 Z3291 128),Z7438,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R Z911 u66 66),(R (R Z4936 u15 15) u79 79),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1765,(R Z5800 u62 62),Z1765,Z1765⟩,⟨Z2487,Z6815,Z2487,Z2487⟩,⟨Z3550,Z7647,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z1128,Z5072,Z1128,Z1128⟩,⟨(R u103 Z2021 103),Z6182,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2783 117),Z7188,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4600 u114 114),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1325,Z5336,Z1325,Z1325⟩,⟨Z2196,(R Z6434 u46 46),Z2196,Z2196⟩,⟨(R u57 Z3002 57),Z7337,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R Z4867 u78 78),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1544,(R Z5582 u62 62),Z1544,Z1544⟩,⟨Z2336,Z6721,Z2336,Z2336⟩,⟨Z3331,(R Z7470 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R Z4961 u15 15) u79 79) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1831 4),(R Z5824 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6839,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3611,(R Z7701 u46 46),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4023 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1172,Z5154,Z1172,Z1172⟩,⟨(R u103 Z2057 103),Z6250,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2847 117),Z7217,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4741 u15 15) u78 78) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1396,(R Z5401 u62 62),Z1396,Z1396⟩,⟨Z2234,(R Z6518 u46 46),Z2234,Z2234⟩,⟨(R Z3075 u64 64),(R Z7373 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z654,(R (R Z4890 u78 78) u114 114),Z654,Z654⟩,⟨(R u96 Z1640 96),(R Z5694 u114 114),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2399 u78 78),Z6761,(R Z2399 u78 78),(R Z2399 u78 78)⟩,⟨Z3388,Z7534,Z3388,Z3388⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z4993 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1891 53),(R (R Z5855 u62 62) u114 114),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2663 u116 116),Z6901,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3691,Z7749,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1213 96),(R Z5188 u62 62),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2089 57),Z6312,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2928 57),Z7245,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4766 u62 62) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1469,(R Z5478 u91 91),Z1469,Z1469⟩,⟨Z2266,Z6581,Z2266,Z2266⟩,⟨(R u128 Z3195 128),Z7414,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4915 u15 15) u79 79) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z5772 u62 62),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2450 u79 79),Z6790,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3491,Z7592,Z3491,Z3491⟩⟩,⟨⟨(R u117 Z1067 117),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1950 u46 46),Z5970,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u52 Z2692 52),(R Z6942 u46 46),(R u52 Z2692 52),(R u52 Z2692 52)⟩,⟨Z3735,Z7809,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1116,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1116,Z1116⟩,⟨(R u103 Z2004 103),Z6054,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2748 117),Z6998,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z270,(R (R (R Z4116 u15 15) u62 62) u79 79),Z270,Z270⟩,⟨(R u121 Z1280 121),Z5289,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u74 Z2171 74),Z6378,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u57 Z2950 57),Z7301,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4843 u78 78) u114 114),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1508,(R Z5545 u114 114),Z1508,Z1508⟩,⟨Z2295,Z6664,Z2295,Z2295⟩,⟨(R u128 Z3295 128),Z7444,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R (R Z916 u66 66) u114 114),(R (R (R Z4946 u15 15) u79 79) u114 114),(R (R Z916 u66 66) u114 114),(R (R Z916 u66 66) u114 114)⟩,⟨(R Z1790 u39 39),(R (R Z5805 u62 62) u114 114),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2491,Z6821,Z2491,Z2491⟩,⟨Z3581,Z7660,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3875,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1137,Z5084,Z1137,Z1137⟩,⟨(R u103 Z2025 103),Z6202,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2805 u114 114),Z7192,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u4 Z339 4),Z4633,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u74 Z1331 74),Z5379,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2212,Z6456,Z2212,Z2212⟩,⟨(R u57 Z3012 57),Z7344,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z599,(R Z4873 u78 78),Z599,Z599⟩,⟨Z1566,(R Z5666 u114 114),Z1566,Z1566⟩,⟨Z2346,Z6728,Z2346,Z2346⟩,⟨Z3352,(R Z7483 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z5830 u62 62),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6845,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3633,(R Z7719 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4028 u78 78) u114 114),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1178,Z5162,Z1178,Z1178⟩,⟨(R u103 Z2061 103),Z6266,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2883 u64 64),Z7222,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4747 u15 15) u78 78) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1415 u32 32),(R Z5407 u114 114),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2239,Z6538,Z2239,Z2239⟩,⟨(R u128 Z3090 128),(R Z7392 u46 46),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R (R Z675 u10 10) u46 46),(R Z4894 u78 78),(R (R Z675 u10 10) u46 46),(R (R Z675 u10 10) u46 46)⟩,⟨(R u96 Z1644 96),Z5699,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2404,Z6774,Z2404,Z2404⟩,⟨Z3427,Z7541,Z3427,Z3427⟩⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z5000 u15 15) u62 62) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),(R Z5861 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u52 Z2670 52),Z6907,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3708,(R Z7755 u46 46),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4088 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1221,(R Z5206 u62 62),Z1221,Z1221⟩,⟨(R u121 Z2112 121),Z6326,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2933 121),Z7252,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z482 74),(R (R Z4793 u78 78) u114 114),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1473,(R Z5485 u91 91),Z1473,Z1473⟩,⟨Z2270,Z6590,Z2270,Z2270⟩,⟨Z3209,Z7423,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4920 u15 15) u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,Z5779,Z1712,Z1712⟩,⟨Z2463,Z6797,Z2463,Z2463⟩,⟨Z3501,(R Z7619 u46 46),Z3501,Z3501⟩⟩,⟨⟨Z1087,(R (R Z5028 u15 15) u79 79),Z1087,Z1087⟩,⟨Z1959,Z5986,Z1959,Z1959⟩,⟨(R u53 Z2728 53),(R Z6967 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3741,(R Z7837 u46 46),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1100,(R (R (R Z5034 u15 15) u62 62) u79 79),Z1100,Z1100⟩,⟨Z1965,Z6006,Z1965,Z1965⟩,⟨(R u53 Z2736 53),Z6977,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z228,(R (R (R Z4100 u15 15) u79 79) u114 114),Z228,Z228⟩,⟨Z1231,(R Z5218 u91 91),Z1231,Z1231⟩,⟨(R u121 Z2123 121),(R Z6334 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),(R Z7268 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u78 78),(R (R Z4801 u78 78) u91 91),(R (R u74 (R Z492 u66 66) 74) u78 78),(R (R u74 (R Z492 u66 66) 74) u78 78)⟩,⟨Z1484,(R (R Z5496 u91 91) u114 114),Z1484,Z1484⟩,⟨Z2278,Z6618,Z2278,Z2278⟩,⟨(R Z3235 u64 64),Z7428,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z885,(R (R Z4929 u15 15) u79 79),Z885,Z885⟩,⟨Z1738,Z5785,Z1738,Z1738⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6802 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3531,Z7634,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,(R (R Z5051 u15 15) u79 79),Z1121,Z1121⟩,⟨(R u103 Z2011 103),Z6078,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2754 53),(R Z7027 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),(R Z4248 u62 62),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨(R Z1311 u10 10),Z5303,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2179,Z6402,Z2179,Z2179⟩,⟨(R u121 Z2975 121),Z7322,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4848 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1530 96),Z5559,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2321,Z6680,Z2321,Z2321⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7450,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨Z941,(R (R (R Z4952 u15 15) u79 79) u91 91),Z941,Z941⟩,⟨(R u103 Z1808 103),(R Z5812 u62 62),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u128 Z2496 128),Z6829,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3587,Z7679,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3884,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1158,Z5105,Z1158,Z1158⟩,⟨Z2030,(R Z6220 u46 46),Z2030,Z2030⟩,⟨(R u117 Z2833 117),Z7197,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4676 u114 114),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1349,(R Z5388 u62 62),Z1349,Z1349⟩,⟨Z2221,(R Z6478 u46 46),Z2221,Z2221⟩,⟨(R u121 Z3036 121),Z7357,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z645,(R Z4882 u78 78),Z645,Z645⟩,⟨(R u96 Z1583 96),Z5677,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2380,Z6752,Z2380,Z2380⟩,⟨Z3373,Z7509,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4972 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R Z5839 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2639,Z6857,Z2639,Z2639⟩,⟨Z3645,Z7733,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4052 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1186,Z5171,Z1186,Z1186⟩,⟨Z2068,Z6282,Z2068,Z2068⟩,⟨Z2901,Z7232,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4753 u78 78) u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u96 Z1432 96),(R Z5424 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2245,Z6550,Z2245,Z2245⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7402,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4900 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1649 96),Z5758,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u103 Z2429 103),Z6782,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3452,(R Z7574 u46 46),Z3452,Z3452⟩⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z5015 u15 15) u79 79) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1917 117),(R Z5868 u62 62),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u52 Z2678 52),Z6932,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3719,Z7770,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1105,(R (R Z5039 u15 15) u79 79),Z1105,Z1105⟩,⟨Z1970,(R Z6016 u46 46),Z1970,Z1970⟩,⟨(R u117 Z2740 117),Z6987,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z249,(R (R Z4107 u15 15) u79 79),Z249,Z249⟩,⟨(R u57 Z1244 57),Z5227,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2136,Z6350,Z2136,Z2136⟩,⟨(R u121 Z2942 121),Z7275,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z517,(R Z4814 u78 78),Z517,Z517⟩,⟨Z1496,(R Z5505 u91 91),Z1496,Z1496⟩,⟨Z2287,Z6642,Z2287,Z2287⟩,⟨(R u128 Z3247 128),Z7434,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z892,(R (R Z4933 u15 15) u79 79),Z892,Z892⟩,⟨(R (R Z1761 u66 66) u114 114),Z5792,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z2484,Z6809,Z2484,Z2484⟩,⟨Z3546,Z7644,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3858,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1125,(R (R Z5055 u15 15) u79 79),Z1125,Z1125⟩,⟨(R u103 Z2016 103),Z6090,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2763 53),Z7179,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4499,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1319,(R Z5312 u62 62),Z1319,Z1319⟩,⟨Z2183,Z6422,Z2183,Z2183⟩,⟨(R u121 Z2982 121),Z7332,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4864 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1537 96),Z5568,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2328,Z6717,Z2328,Z2328⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7458,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z966,(R (R (R Z4958 u15 15) u79 79) u91 91),Z966,Z966⟩,⟨(R u4 Z1825 4),(R Z5817 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u128 Z2500 128),Z6834,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3595,Z7692,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z3976 u15 15) u78 78) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1166,Z5148,Z1166,Z1166⟩,⟨(R Z2053 u39 39),Z6238,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7211 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1364,(R Z5395 u62 62),Z1364,Z1364⟩,⟨Z2226,Z6506,Z2226,Z2226⟩,⟨Z3052,Z7365,Z3052,Z3052⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4887 u62 62) u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1637 96),Z5689,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2396 u78 78),Z6758,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3384,Z7525,Z3384,Z3384⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4977 u15 15) u62 62) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,Z5849,Z1871,Z1871⟩,⟨(R Z2660 u116 116),Z6871,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3674,Z7738,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4060 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1209,(R Z5182 u114 114),Z1209,Z1209⟩,⟨Z2082,Z6304,Z2082,Z2082⟩,⟨(R u57 Z2921 57),Z7238,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4763 u78 78),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1444 u91 91),(R Z5469 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2259,Z6558,Z2259,Z2259⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7411,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z811,(R (R Z4905 u15 15) u79 79),Z811,Z811⟩,⟨(R u96 Z1653 96),(R Z5768 u114 114),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2439,Z6787,Z2439,Z2439⟩,⟨Z3471,Z7585,Z3471,Z3471⟩⟩,⟨⟨(R u117 Z1062 117),(R (R Z5020 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1946 u46 46),Z5954,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u52 Z2683 52),Z6938,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3730,(R Z7791 u46 46),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1113,(R (R (R Z5043 u15 15) u79 79) u114 114),Z1113,Z1113⟩,⟨Z1974,Z6042,Z1974,Z1974⟩,⟨(R u117 Z2744 117),Z6995,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z257,(R (R Z4112 u15 15) u79 79),Z257,Z257⟩,⟨(R u121 Z1270 121),Z5281,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2162 u10 10) u46 46),Z6366,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨Z2946,(R Z7287 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4824 u62 62) u78 78),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1500,Z5525,Z1500,Z1500⟩,⟨Z2292,(R Z6658 u46 46),Z2292,Z2292⟩,⟨(R u128 Z3292 128),Z7439,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R (R Z913 u66 66) u114 114),(R (R (R Z4937 u15 15) u79 79) u91 91),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨(R Z1787 u39 39),(R Z5802 u114 114),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u128 Z2488 128),Z6818,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3551,(R Z7648 u46 46),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3863,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,Z5078,Z1129,Z1129⟩,⟨(R u103 Z2022 103),Z6186,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2787 117),Z7189,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4604,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u74 Z1326 74),(R Z5338 u62 62),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2198,Z6438,Z2198,Z2198⟩,⟨(R u57 Z3003 57),Z7338,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R Z4868 u78 78),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨(R Z1551 u78 78),Z5585,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2342,Z6722,Z2342,Z2342⟩,⟨Z3333,(R Z7475 u46 46),Z3333,Z3333⟩⟩,⟨⟨Z970,(R (R (R Z4962 u15 15) u79 79) u91 91),Z970,Z970⟩,⟨(R u4 Z1833 4),(R Z5825 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6842,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3613,Z7702,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4024 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1174,(R Z5155 u62 62),Z1174,Z1174⟩,⟨(R u103 Z2058 103),Z6254,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7219,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1398,Z5402,Z1398,Z1398⟩,⟨Z2236,(R Z6520 u46 46),Z2236,Z2236⟩,⟨(R u128 Z3084 128),(R Z7379 u46 46),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z655,(R (R Z4891 u78 78) u114 114),Z655,Z655⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5695 u114 114),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2400 u78 78),Z6767,(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3422,(R Z7535 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5856 u114 114),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2665,Z6902,Z2665,Z2665⟩,⟨Z3692,(R Z7750 u46 46),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4068 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1216 96),Z5189,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2091 57),Z6314,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2929 57),Z7248,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z469 74),(R Z4779 u78 78),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1470,(R (R Z5479 u62 62) u91 91),Z1470,Z1470⟩,⟨Z2267,Z6582,Z2267,Z2267⟩,⟨(R u128 Z3198 128),Z7418,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4917 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z5774 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6794,Z2454,Z2454⟩,⟨Z3495,(R Z7593 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u117 Z1069 117),(R (R Z5025 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1952,Z5974,Z1952,Z1952⟩,⟨(R u53 Z2724 53),Z6943,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3737,(R Z7819 u46 46),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1117,(R (R Z5047 u15 15) u79 79),Z1117,Z1117⟩,⟨(R u103 Z2005 103),Z6058,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2749 117),Z7004,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),(R (R Z4120 u15 15) u79 79),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨(R Z1282 u91 91),(R Z5296 u62 62),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2173,Z6382,Z2173,Z2173⟩,⟨(R u57 Z2954 57),Z7302,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z546,(R Z4844 u78 78),Z546,Z546⟩,⟨Z1517,Z5547,Z1517,Z1517⟩,⟨(R Z2316 u46 46),(R Z6673 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7445,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨Z917,(R (R Z4948 u15 15) u79 79),Z917,Z917⟩,⟨(R u103 Z1796 103),(R Z5806 u114 114),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u128 Z2492 128),Z6823,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3582,Z7673,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3880,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1146,(R Z5086 u62 62),Z1146,Z1146⟩,⟨(R u103 Z2026 103),Z6206,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2808 53),Z7193,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4635,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1336,(R Z5380 u62 62),Z1336,Z1336⟩,⟨Z2213,Z6462,Z2213,Z2213⟩,⟨(R u57 Z3015 57),Z7347,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z609,(R (R Z4874 u62 62) u78 78),Z609,Z609⟩,⟨Z1568,Z5667,Z1568,Z1568⟩,⟨Z2347,Z6748,Z2347,Z2347⟩,⟨Z3353,Z7501,Z3353,Z3353⟩⟩,⟨⟨(R u52 (R u4 Z980 4) 52),(R (R Z4967 u15 15) u79 79),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R Z5833 u62 62),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u52 Z2576 52),Z6850,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3635,Z7720,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4032 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1179,(R Z5163 u62 62),Z1179,Z1179⟩,⟨(R u103 Z2062 103),Z6270,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u128 Z2893 128),(R Z7223 u46 46),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1418,(R Z5413 u62 62),Z1418,Z1418⟩,⟨Z2240,Z6542,Z2240,Z2240⟩,⟨(R u128 Z3091 128),Z7398,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R (R Z677 u10 10) u46 46),(R Z4895 u78 78),(R (R Z677 u10 10) u46 46),(R (R Z677 u10 10) u46 46)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5702,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2407,(R Z6775 u46 46),Z2407,Z2407⟩,⟨Z3428,(R Z7542 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u53 Z1032 53),(R (R Z5001 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5862 u62 62) u114 114),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u52 Z2671 52),Z6910,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3710,Z7756,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4092 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1222 96),Z5207,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2115 121),Z6328,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2934 121),(R Z7253 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R Z4795 u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨Z1476,(R (R Z5488 u91 91) u114 114),Z1476,Z1476⟩,⟨Z2271,Z6602,Z2271,Z2271⟩,⟨Z3211,Z7424,Z3211,Z3211⟩⟩,⟨⟨Z859,(R (R Z4921 u15 15) u79 79),Z859,Z859⟩,⟨Z1729,Z5780,Z1729,Z1729⟩,⟨Z2472,Z6798,Z2472,Z2472⟩,⟨Z3503,Z7620,Z3503,Z3503⟩⟩,⟨⟨Z1088,(R (R Z5029 u15 15) u79 79),Z1088,Z1088⟩,⟨Z1961,Z5990,Z1961,Z1961⟩,⟨(R u53 Z2729 53),Z6971,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3754,(R Z7843 u46 46),Z3754,Z3754⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31651 ok31651)
