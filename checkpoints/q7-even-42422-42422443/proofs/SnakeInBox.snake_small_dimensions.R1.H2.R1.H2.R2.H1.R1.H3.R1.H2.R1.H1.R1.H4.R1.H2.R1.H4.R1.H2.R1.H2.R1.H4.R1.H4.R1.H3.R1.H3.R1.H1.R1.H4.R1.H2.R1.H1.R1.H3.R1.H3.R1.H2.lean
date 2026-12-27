import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s28118 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359079) (lf 90117) (lf 90117)) (node (lf 10846892702916925472774) (lf 119852807913500) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12249124496039062568972) (lf 8855473095452583051340) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893003) (lf 999880490532110348) (lf 893003) (lf 893003))) (node (node (lf 1384601) (lf 117656804573212) (lf 1384601) (lf 1384601)) (node (lf 26941189349391) (lf 8412643133699505373228) (lf 26941189349391) (lf 26941189349391)) (node (lf 132505178579089) (lf 8486511197877514797142) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194345) (lf 990888685379911706) (lf 16175194345) (lf 16175194345))) (node (node (lf 1812111379) (lf 918836587491065914) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319124) (lf 8855464071760653877294) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794139) (lf 1022431474152505358) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164312) (lf 122060556402776) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550627467) (lf 963864884028997660) (lf 12550627467) (lf 12550627467)) (node (lf 97926681079912863791333380) (lf 9371864826031473524794) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709622460577) (lf 1022431475628900388) (lf 123709622460577) (lf 123709622460577)) (lf 3211559))) (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 1035947767908483100) (lf 7046766629) (lf 7046766629)) (node (lf 1695823) (lf 8486466157483194499150) (lf 1695823) (lf 1695823)) (node (lf 1859787) (lf 999881590177972238) (lf 1859787) (lf 1859787))) (node (node (lf 11476885643) (lf 139646903238684) (lf 11476885643) (lf 11476885643)) (node (lf 1071953480082833550) (lf 8265123224305089069100) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698569875) (lf 8855473103149164445786) (lf 14698569875) (lf 14698569875)) (node (lf 958547) (lf 990899680899006496) (lf 958547) (lf 958547))) (node (node (lf 46732801187861) (lf 1008918475643289676) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279119897) (lf 918833285667848244) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956382669815962) (lf 124809469132820) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17114734817)) (node (node (lf 10805797007) (lf 1026916379263352860) (lf 10805797007) (lf 10805797007)) (node (lf 118211393151171) (lf 1144016568389894202) (lf 118211393151171) (lf 118211393151171)) (node (lf 130307766132901) (lf 1022431476434206768) (lf 130307766132901) (lf 130307766132901)) (lf 3522875))) (node (node (node (lf 1613957) (lf 3473789) (lf 1613957) (lf 1613957)) (node (lf 3154485291) (lf 131949449314332) (lf 3154485291) (lf 3154485291)) (node (lf 131405532684431) (lf 9372026966613175435342) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177933) (lf 990874391325884436) (lf 16175177933) (lf 16175177933))) (node (node (lf 1171471) (lf 1080958476085460999) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 6862999539014284247086) (lf 11879686313) (lf 11879686313)) (node (lf 122610110881943) (lf 1080990362460094566) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056371) (lf 990906278237306916) (lf 2056371) (lf 2056371))) (node (node (lf 14429642899) (lf 125353251864660) (lf 14429642899) (lf 14429642899)) (node (lf 137451504222362) (lf 98964100251700) (lf 137451504222362) (lf 137451504222362)) (node (lf 17114603743) (lf 1022408385213284378) (lf 17114603743) (lf 17114603743)) (lf 3244301)) (node (node (lf 53328528777241) (lf 1144013269854748700) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047028805) (lf 9371954898024021098554) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 1022425980218163268) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457357))) (node (node (node (lf 598033) (lf 94560953008135) (lf 598033) (lf 598033)) (node (lf 3288702989) (lf 7600896322462261133356) (lf 3288702989) (lf 3288702989)) (node (lf 101553310987325458780586000) (lf 1144037459110920276) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449731119) (lf 990879889018322966) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473613) (lf 95666438078510) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 927837186387722286) (lf 1466515) (lf 1466515)) (node (lf 66526963769429) (lf 1022431474018287628) (lf 66526963769429) (lf 66526963769429)) (node (lf 16443539636) (lf 122060556075056) (lf 16443539636) (lf 16443539636))) (node (node (lf 14563877015) (lf 1080989262411497479) (lf 14563877015) (lf 14563877015)) (node (lf 12416589985) (lf 9371972909123995729972) (lf 12416589985) (lf 12416589985)) (node (lf 193520556703776) (lf 124805307678752) (lf 193520556703776) (lf 193520556703776)) (lf 3293463)) (node (node (lf 12013887651) (lf 1008918473160097820) (lf 12013887651) (lf 12013887651)) (node (lf 6107537483) (lf 981896874993287244) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642281) (lf 124809469624400) (lf 66528037642281) (lf 66528037642281)) (lf 3227993)))) (node (node (node (node (lf 286727) (lf 3309929) (lf 286727) (lf 286727)) (node (lf 11745435815) (lf 131948912214044) (lf 11745435815) (lf 11745435815)) (node (lf 121510062301381) (lf 9372026965513663807564) (lf 121510062301381) (lf 121510062301381)) (node (lf 811083) (lf 990876589812301836) (lf 811083) (lf 811083))) (node (node (lf 1138699) (lf 123151744991239) (lf 1138699) (lf 1138699)) (node (lf 34637770743823) (lf 963864884029325356) (lf 34637770743823) (lf 34637770743823)) (node (lf 8855446076609906966672) (lf 1026938370838528086) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057856721) (lf 122060555894810) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3422740499) (lf 963872583899070522) (lf 3422740499) (lf 3422740499)) (node (lf 12416606375) (lf 9372026949020989390894) (lf 12416606375) (lf 12416606375)) (node (lf 1558295504352788506) (lf 1044959917650018318) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 2089211)) (node (node (lf 981886983751221386) (lf 1035922479140667420) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 918844288368394372) (lf 8412643141396086767674) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 827491) (lf 1044959919126413348) (lf 827491) (lf 827491)) (lf 3457327))) (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 1026943867054456860) (lf 11342766245) (lf 11342766245)) (node (lf 12322785372643846045710) (lf 8412697195586731589710) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1663147) (lf 7674593210272011567118) (lf 1663147) (lf 1663147))) (node (node (lf 42334217805837) (lf 810742499852582956) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695688721) (lf 8412724198492798189612) (lf 62125695688721) (lf 62125695688721)) (node (lf 12544308436063486623764) (lf 9372026973210245202010) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 679987) (lf 990906277968871456) (lf 679987) (lf 679987))) (node (node (lf 810731505810817156) (lf 1080976068271767559) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515701) (lf 7896134304032744914996) (lf 1515701) (lf 1515701)) (node (lf 15034196186) (lf 1022407285433204758) (lf 15034196186) (lf 15034196186)) (lf 17047617760)) (node (node (lf 14966595727) (lf 1144009971319816220) (lf 14966595727) (lf 14966595727)) (node (lf 7896134315035445444742) (lf 8486466146488078221370) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074085041039229092) (lf 1044959919931719728) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309887))) (node (node (node (lf 319495) (lf 3408255) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 783720898799976492) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092566125297806) (lf 1035945568885194836) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906480301) (lf 999887088138846228) (lf 15906480301) (lf 15906480301))) (node (node (lf 11745239183) (lf 810743599364210734) (lf 11745239183) (lf 11745239183)) (node (lf 16174686377) (lf 837765193840148526) (lf 16174686377) (lf 16174686377)) (node (lf 8191327264458147414166) (lf 1022395190134030348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056518695862450) (lf 8560081975002093977638) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797335) (lf 139646433132551) (lf 2214797335) (lf 2214797335)) (node (lf 3959857181) (lf 8486466143189543338036) (lf 3959857181) (lf 3959857181)) (node (lf 140202699612367) (lf 1022425977399590938) (lf 140202699612367) (lf 140202699612367)) (lf 3260687)) (node (node (lf 1297089471455658008) (lf 963872580610506780) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 13490512069) (lf 9371972912422530613306) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 124809469526084) (lf 1908841) (lf 1908841)) (lf 3244369))) (node (node (node (lf 79791760605869320014184452) (lf 98959536390151) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 8486340038001930223660) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 1080990361923141716) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194287) (lf 999895884366217238) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436219409) (lf 927840488210939956) (lf 5436219409) (lf 5436219409)) (node (lf 3825639475) (lf 1008901980485746734) (lf 3825639475) (lf 3825639475)) (node (lf 66526963769369) (lf 1044959917515800588) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147479) (lf 999917876880801848) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458905) (lf 1080990363332509798) (lf 12416458905) (lf 12416458905)) (node (lf 12349472928) (lf 1080962874669400116) (lf 12349472928) (lf 12349472928)) (node (lf 123710025179345) (lf 1022431475360464928) (lf 123710025179345) (lf 123710025179345)) (lf 3277083)) (node (node (lf 88255274414891845003001860) (lf 112158239719452) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980291) (lf 1080976068271833164) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404901) (lf 138003475005528) (lf 132506789404901) (lf 132506789404901)) (lf 3440987)))) (node (node (node (node (lf 548875) (lf 3457387) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 1008923970718318620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121509793800333) (lf 1008919572671791182) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941731) (lf 990882087370522636) (lf 1941731) (lf 1941731))) (node (node (lf 5033385995) (lf 126452897726492) (lf 5033385995) (lf 5033385995)) (node (lf 97318524477583) (lf 94566053740588) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107603027) (lf 1080981566367072342) (lf 6107603027) (lf 6107603027)) (node (lf 132507057660081) (lf 990883188224344096) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013707411) (lf 1035930175722176519) (lf 12013707411) (lf 12013707411)) (node (lf 101167016493206) (lf 7896044232040197341236) (lf 101167016493206) (lf 101167016493206)) (node (lf 121510733439131) (lf 1022407285298987028) (lf 121510733439131) (lf 121510733439131)) (lf 2089087)) (node (node (lf 15944730714125) (lf 810743593928343580) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878649892996) (lf 9371873833230728282170) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859779) (lf 1022425978204897318) (lf 1859779) (lf 1859779)) (lf 3309873))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 1144037459110920220) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300615) (lf 8855446074954330406990) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194637) (lf 990888684574605326) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000834017453136398098436) (lf 918828887084204039) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11216124826914795126800) (lf 8486529189186280128556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 8855473106447699329120) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 122060555943968) (lf 2007267) (lf 2007267))) (node (node (lf 98966248267908) (lf 1008919575154917454) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416622745) (lf 8855364995867386429492) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195735) (lf 1022431474689376278) (lf 123710025195735) (lf 123710025195735)) (lf 3383707)) (node (node (lf 14966513807) (lf 98961684070428) (lf 14966513807) (lf 14966513807)) (node (lf 8486466157489704943750) (lf 8265123232001670463546) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273252903) (lf 1022435875017654328) (lf 57731273252903) (lf 57731273252903)) (lf 3227973))) (node (node (node (lf 1368199) (lf 3539327) (lf 1368199) (lf 1368199)) (node (lf 11745452171) (lf 7527082324569524437036) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434573) (lf 1008926169741606996) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523751535) (lf 7674728321559367811092) (lf 8523751535) (lf 8523751535))) (node (node (lf 13892968591) (lf 918829990421299246) (lf 13892968591) (lf 13892968591)) (node (lf 3959857203) (lf 8412553062806469427246) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 1022405085738827788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131093) (lf 990910676418101286) (lf 8121131093) (lf 8121131093))) (node (node (lf 3825410069) (lf 1080981567373705302) (lf 3825410069) (lf 3825410069)) (node (lf 483357) (lf 8265123228703135580212) (lf 483357) (lf 483357)) (node (lf 14967038159) (lf 124809334964250) (lf 14967038159) (lf 14967038159)) (lf 3195157)) (node (node (lf 1319057) (lf 1035930175722176540) (lf 1319057) (lf 1319057)) (node (lf 14027399365) (lf 1080966173204283450) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498665) (lf 124809335324742) (lf 57731273498665) (lf 57731273498665)) (lf 3424597))) (node (node (node (lf 1646727) (lf 102258473926663) (lf 1646727) (lf 1646727)) (node (lf 792728653582860428) (lf 7896125292435443646508) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178595529) (lf 1144046255204073556) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718415) (lf 999906879482658838) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940559) (lf 981883683739484212) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 1144009971320127534) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 1022405085873045518) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783975) (lf 14899970110) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 1144040757645852679) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 918836584202731578) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 138003474546720) (lf 123710025113761) (lf 123710025113761)) (lf 3277089)) (node (node (lf 99517413531813) (lf 981897974504865820) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698537163) (lf 8855401037858544992332) (lf 14698537163) (lf 14698537163)) (node (lf 1080992019110461640) (lf 16846143708) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 117655797940252) (lf 3825541159) (lf 3825541159)) (node (lf 8707800064226900869260) (lf 1144027563506171982) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 990906276626694156) (lf 1958115) (lf 1958115))) (node (node (lf 13624254603) (lf 131950455947292) (lf 13624254603) (lf 13624254603)) (node (lf 792729753094504590) (lf 8412679162496524402732) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14698602707) (lf 8855446081551400173658) (lf 14698602707) (lf 14698602707)) (node (lf 16174948529) (lf 999895885037305888) (lf 16174948529) (lf 16174948529))) (node (node (lf 14161240211) (lf 102263507845178) (lf 14161240211) (lf 14161240211)) (node (lf 135252279607446) (lf 8855274923874838855732) (lf 135252279607446) (lf 135252279607446)) (node (lf 9224371956933029675210) (lf 1022425976996937748) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 210015244632126)) (node (node (lf 2214830101) (lf 95663149137948) (lf 2214830101) (lf 2214830101)) (node (lf 98531217785703672605851654) (lf 1026922976333430842) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280644) (lf 124809469280294) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227961))) (node (node (node (lf 565253) (lf 3375485) (lf 565253) (lf 565253)) (node (lf 15637815465) (lf 1144039658134208540) (lf 15637815465) (lf 15637815465)) (node (lf 122609573945487) (lf 1026933972792016974) (lf 122609573945487) (lf 122609573945487)) (node (lf 893005) (lf 990906276760911886) (lf 893005) (lf 893005))) (node (node (lf 774698310208405636) (lf 981879285692973100) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030849709) (lf 8855473077860397006892) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104419557713788950) (lf 1035953266674679908) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023651) (lf 8560081973902582349860) (lf 2023651) (lf 2023651))) (node (node (lf 1253527) (lf 113258624122958) (lf 1253527) (lf 1253527)) (node (lf 3959840795) (lf 981883680853753908) (lf 3959840795) (lf 3959840795)) (node (lf 123710025162959) (lf 138003608682518) (lf 123710025162959) (lf 123710025162959)) (lf 3260681)) (node (node (lf 122056529363086) (lf 1026919677798285340) (lf 122056529363086) (lf 122056529363086)) (node (lf 5973286983) (lf 8412724206189379584058) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777063) (lf 114355853721662) (lf 131407277777063) (lf 131407277777063)) (lf 3211591))) (node (node (node (lf 335879) (lf 131950321729543) (lf 335879) (lf 335879)) (node (lf 1417261) (lf 8264952087519248678956) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 1026943867054456916) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449927759) (lf 999917874464882708) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731791) (lf 1026916379263352839) (lf 2214731791) (lf 2214731791)) (node (lf 12148170915) (lf 9371783754641110941742) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 1022418279878557708) (lf 66526963769431) (lf 66526963769431)) (node (lf 958517) (lf 7969930285327948841008) (lf 958517) (lf 958517))) (node (node (lf 5973155865) (lf 123154228772960) (lf 5973155865) (lf 5973155865)) (node (lf 368669) (lf 8855446060660679245876) (lf 368669) (lf 368669)) (node (lf 1843297) (lf 1022407286104293408) (lf 1843297) (lf 1843297)) (lf 3162391)) (node (node (lf 11208532131) (lf 927853678659469340) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 7896134317226884448332) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 1022435876628267088) (lf 66528037642341) (lf 66528037642341)) (lf 3424599))) (node (node (node (lf 1646725) (lf 113258757996572) (lf 1646725) (lf 1646725)) (node (lf 1062944631225090188) (lf 918828890037256236) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556937) (lf 8855419057754612645974) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129454063665) (lf 990910675344359446) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027071633) (lf 98964972961844) (lf 14027071633) (lf 14027071633)) (node (lf 134702591025317) (lf 9371909855430677545006) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159866687640) (lf 1022418280012775438) (lf 123159866687640) (lf 123159866687640)) (node (lf 2023655) (lf 122060556255302) (lf 2023655) (lf 2023655))) (node (node (lf 85232590957988797898440714) (lf 837764092583575580) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1613893) (lf 8412634134196832010298) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 1022413883442593828) (lf 15101305041) (lf 15101305041)) (lf 3195173)) (node (node (lf 8412526037914533249156) (lf 1080977167783411740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 981896877006602316) (lf 1679437) (lf 1679437)) (node (lf 1080992019110232232) (lf 7674485122781442850828) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3514795))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 123151745450012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531337228) (lf 1035940072535146572) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 892971) (lf 990874390789013516) (lf 892971) (lf 892971))) (node (node (lf 1646745) (lf 119852807454727) (lf 1646745) (lf 1646745)) (node (lf 34637904994343) (lf 8855364991469339918380) (lf 34637904994343) (lf 34637904994343)) (node (lf 8855446076609906966728) (lf 8855446079352376918102) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194321) (lf 999907979262738458) (lf 16175194321) (lf 16175194321))) (node (node (lf 3422724115) (lf 927843786745823290) (lf 3422724115) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 9371972905825460846638) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 190221619183690) (lf 1022435872199081998) (lf 190221619183690) (lf 190221619183690)) (node (lf 13872496543863466164280) (lf 1044956074325377112) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698111115) (lf 981879282806915100) (lf 14698111115) (lf 14698111115)) (node (lf 97926681115941660810297348) (lf 927843783457488954) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101272225) (lf 1022435873675477028) (lf 15101272225) (lf 15101272225)) (lf 3227943))) (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 1080983764853276700) (lf 3825606697) (lf 3825606697)) (node (lf 44535523139655) (lf 8855401038958056620110) (lf 44535523139655) (lf 44535523139655)) (node (lf 1859755) (lf 6493974567954688507918) (lf 1859755) (lf 1859755))) (node (node (lf 13624369291) (lf 139646432673799) (lf 13624369291) (lf 13624369291)) (node (lf 1071952929991475342) (lf 8412697176895033917484) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972369477) (lf 1035947769116541018) (lf 48933972369477) (lf 48933972369477)) (node (lf 974947) (lf 999906880153747488) (lf 974947) (lf 974947))) (node (node (lf 83417800140907063963435012) (lf 1026932874152804428) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1405154423310975000) (lf 8855355988668131672116) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123709890977997) (lf 1044959918052671508) (lf 123709890977997) (lf 123709890977997)) (lf 2089201)) (node (node (lf 14966595739) (lf 1035923578652311580) (lf 14966595739) (lf 14966595739)) (node (lf 127007486173379) (lf 8043744288718243676218) (lf 127007486173379) (lf 127007486173379)) (node (lf 134705812644037) (lf 1022435874480783408) (lf 134705812644037) (lf 134705812644037)) (lf 3244349))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 3959808043) (lf 1144046255204073500) (lf 3959808043) (lf 3959808043)) (node (lf 131406606491791) (lf 1144027563506466894) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175177901) (lf 5903651739295679725588) (lf 16175177901) (lf 16175177901))) (node (node (lf 9961448974183116652550) (lf 94566926450732) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879686289) (lf 7896017207143898185774) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 9372026979807314968678) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 6789194543922755797030) (lf 1859795) (lf 1859795))) (node (node (lf 1761431) (lf 8053751815) (lf 1761431) (lf 1761431)) (node (lf 1126002723126591642) (lf 1144013269855010868) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245099727) (lf 1022413882771505178) (lf 122610245099727) (lf 122610245099727)) (lf 3162383)) (node (node (lf 53328528777233) (lf 918836583665713180) (lf 53328528777233) (lf 53328528777233)) (node (lf 5973352521) (lf 8486529196882861523002) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 1022431477776384068) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359055))) (node (node (node (lf 335897) (lf 95666437472284) (lf 335897) (lf 335897)) (node (lf 3020201997) (lf 7896044227642150830124) (lf 3020201997) (lf 3020201997)) (node (lf 101553901283135817486237712) (lf 1035953265466703956) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194343) (lf 999887088273063958) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957261) (lf 837768495663366196) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 8412643134799017001006) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 1022435872064864268) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023543) (lf 972878680487870520) (lf 2023543) (lf 2023543))) (node (node (lf 10805780629) (lf 1080989263955099748) (lf 10805780629) (lf 10805780629)) (node (lf 1515697) (lf 8855473082258443518004) (lf 1515697) (lf 1515697)) (node (lf 123710025212121) (lf 1022424878290599968) (lf 123710025212121) (lf 123710025212121)) (lf 3326231)) (node (node (lf 1351717) (lf 1026932871938015260) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 1008918473160163404) (lf 6107553867) (lf 6107553867)) (node (lf 108807456308923179341512744) (lf 1044959922079203408) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277145)))) (node (node (node (node (lf 548871) (lf 3342697) (lf 548871) (lf 548871)) (node (lf 15503532199) (lf 8053751836) (lf 15503532199) (lf 15503532199)) (node (lf 130306155323589) (lf 1144026463994839116) (lf 130306155323589) (lf 130306155323589)) (node (lf 614443) (lf 7674566187574735667212) (lf 614443) (lf 614443))) (node (node (lf 1006739467) (lf 123154362794012) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 981879282807242796) (lf 34637770711055) (lf 34637770711055)) (node (lf 8855446076609906933904) (lf 8855473100950141190230) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057856689) (lf 1044956070164627482) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3422773267) (lf 981886982274367546) (lf 3422773267) (lf 3422773267)) (node (lf 12416508055) (lf 7527109350565335220276) (lf 12416508055) (lf 12416508055)) (node (lf 1558295504352788506) (lf 1022399588717477908) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 2056411)) (node (node (lf 18143888236565) (lf 1080958476085461020) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412634141899923931268) (lf 8486430117691059191866) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843875) (lf 1022413883576811558) (lf 843875) (lf 843875)) (lf 3178801))) (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 1035951066443415580) (lf 11879653543) (lf 11879653543)) (node (lf 100949364581849158054887438) (lf 8855419053356566134862) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9224444023323630321834) (lf 990883187016384526) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 80999653353768227677749252) (lf 810742499986800684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695672361) (lf 8855446056262632734764) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974708232082422267924) (lf 1144034160576233562) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13651122103079349665842) (lf 999913477223612448) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 83572884127876) (lf 112159112495180) (lf 83572884127876) (lf 83572884127876)) (node (lf 1515689) (lf 8043708256622689763380) (lf 1515689) (lf 1515689)) (node (lf 123160135155916) (lf 1022408384944848918) (lf 123160135155916) (lf 123160135155916)) (lf 3195139)) (node (node (lf 10403111055) (lf 837768490630152220) (lf 10403111055) (lf 10403111055)) (node (lf 8486430125394151096454) (lf 8855401027962940342330) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8707908163813707907236) (lf 1022424879901212728) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3350935))) (node (node (node (lf 581639) (lf 3441023) (lf 581639) (lf 581639)) (node (lf 11611234443) (lf 8264925065921484406828) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092016033906830) (lf 1080981565829988436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994217999302828) (lf 990882087907393556) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 13892722831) (lf 837765192095219717) (lf 13892722831) (lf 13892722831)) (node (lf 16174686353) (lf 7896044228741662457902) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061571222) (lf 1022398488668962828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 8560118003799113007142) (lf 2007157) (lf 2007157))) (node (node (lf 3825410071) (lf 1026938371845161046) (lf 3825410071) (lf 3825410071)) (node (lf 483381) (lf 8855401024664405458996) (lf 483381) (lf 483381)) (node (lf 14967070927) (lf 1022431474957811738) (lf 14967070927) (lf 14967070927)) (lf 3293455)) (node (node (lf 1297089471455625232) (lf 981886979388424220) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027399367) (lf 8855473085556978401338) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 1044959921273897028) (lf 62129454243941) (lf 62129454243941)) (lf 3260753))) (node (node (node (lf 1187975) (lf 98965106622492) (lf 1187975) (lf 1187975)) (node (lf 130304007577765) (lf 8855274919476792344620) (lf 130304007577765) (lf 130304007577765)) (node (lf 132505178595533) (lf 126451891093588) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718439) (lf 990893083158052886) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956877) (lf 927840484519739399) (lf 9731956877) (lf 9731956877)) (node (lf 31339638579221) (lf 1035923578652622894) (lf 31339638579221) (lf 31339638579221)) (node (lf 103971162662587912732344344) (lf 1022398488803180558) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800679) (lf 122060556140600) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563942553) (lf 1080990361923141639) (lf 14563942553) (lf 14563942553)) (node (lf 4765294659) (lf 9372026952319524274228) (lf 4765294659) (lf 4765294659)) (node (lf 15101321433) (lf 972865487086747680) (lf 15101321433) (lf 15101321433)) (lf 3178785)) (node (node (lf 99517413499043) (lf 1144026463994478620) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698520779) (lf 112158239785036) (lf 14698520779) (lf 14698520779)) (node (lf 132506789404873) (lf 124809469689944) (lf 132506789404873) (lf 132506789404873)) (lf 3473755)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 1026938369496236060) (lf 1384489) (lf 1384489)) (node (lf 130306960629901) (lf 1035941170838667342) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056429) (lf 990888684440387596) (lf 2056429) (lf 2056429))) (node (node (lf 9597722763) (lf 131948911755269) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221927) (lf 1144008871808499756) (lf 131403519221927) (lf 131403519221927)) (node (lf 5704933443) (lf 9372026971011221946454) (lf 5704933443) (lf 5704933443)) (node (lf 16175145169) (lf 7674638256163890004000) (lf 16175145169) (lf 16175145169))) (node (node (lf 14161191059) (lf 1080966174076698682) (lf 14161191059) (lf 14161191059)) (node (lf 135252279705766) (lf 8043618184630142189620) (lf 135252279705766) (lf 135252279705766)) (node (lf 121510733373595) (lf 1022408384810631188) (lf 121510733373595) (lf 121510733373595)) (lf 210015244697710)) (node (node (lf 1946378261) (lf 837765192095219740) (lf 1946378261) (lf 1946378261)) (node (lf 1630279) (lf 963872580610719802) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 1022431475763118118) (lf 1859747) (lf 1859747)) (lf 3162419))) (node (node (node (lf 106501) (lf 3506553) (lf 106501) (lf 106501)) (node (lf 12416524453) (lf 1035953265466703900) (lf 12416524453) (lf 12416524453)) (node (lf 122609573945543) (lf 1008919574282502222) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194605) (lf 999895883829346318) (lf 7584194605) (lf 7584194605))) (node (node (lf 95117487743115) (lf 927836090164428844) (lf 95117487743115) (lf 95117487743115)) (node (lf 11216124826914795094032) (lf 8855464070661142249516) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106587207) (lf 9371981940512506298464) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007251) (lf 1044956070567280672) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 1026933973664432206) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 927840487338524724) (lf 1531963) (lf 1531963)) (node (lf 123710025195727) (lf 1022435872735952918) (lf 123710025195727) (lf 123710025195727)) (lf 3178761)) (node (node (lf 87971266216078) (lf 963869282075574300) (lf 87971266216078) (lf 87971266216078)) (node (lf 1646665) (lf 8412697184591615311930) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 124809335210040) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260741))) (node (node (node (lf 1630343) (lf 95666437472263) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 7600869300864496861228) (lf 12550758563) (lf 12550758563)) (node (lf 53331750412361) (lf 1080983764853276756) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211023) (lf 990906277163565076) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 927837189676056622) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11289668610479358230546) (lf 8486340039101441851438) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1777753) (lf 1022407284762116108) (lf 1777753) (lf 1777753)) (node (lf 8121131061) (lf 8560118009296671146032) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893717) (lf 117655797940229) (lf 5972893717) (lf 5972893717)) (node (lf 3557138461) (lf 8855419039062914973748) (lf 3557138461) (lf 3557138461)) (node (lf 17114587351) (lf 138003474497562) (lf 17114587351) (lf 17114587351)) (lf 3227925)) (node (node (lf 1843361) (lf 1080966172666970140) (lf 1843361) (lf 1843361)) (node (lf 14564270277) (lf 9372026955618059157562) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642343) (lf 124809469542470) (lf 66528037642343) (lf 66528037642343)) (lf 3490133))) (node (node (node (lf 1187973) (lf 102263641554972) (lf 1187973) (lf 1187973)) (node (lf 1062946280693907620) (lf 8043699245025388494892) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353743) (lf 139646433427540) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718383) (lf 999907978994302998) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715085) (lf 1008905281503756340) (lf 10805715085) (lf 10805715085)) (node (lf 3557072917) (lf 8043744282121173909550) (lf 3557072917) (lf 3557072917)) (node (lf 123709622509721) (lf 1022407284896333838) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783959) (lf 990910678431367236) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738724379) (lf 1144046255204073479) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 7896125300132025040954) (lf 13624729795) (lf 13624729795)) (node (lf 15101321377) (lf 124809469231136) (lf 15101321377) (lf 15101321377)) (lf 3293473)) (node (node (lf 125906229502117) (lf 1008919572671741980) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893197963) (lf 963882478497087564) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461608) (lf 127558584336488) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 1144031961552699420) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898132620) (lf 8043744299713359953998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056431) (lf 990910674673270796) (lf 2056431) (lf 2056431))) (node (node (lf 10403045515) (lf 8053293063) (lf 10403045515) (lf 10403045515)) (node (lf 1071953480082866342) (lf 8855401020266358947884) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14430134467) (lf 1008926171352268890) (lf 14430134467) (lf 14430134467)) (node (lf 8892402629997261095088) (lf 990893083829141536) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7748434236364146507923) (lf 1144016568860000314) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135251876954262) (lf 837768494790950964) (lf 135251876954262) (lf 135251876954262)) (node (lf 9224371956933029675162) (lf 1022431474555158548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1720444884563640382)) (node (node (lf 2214830093) (lf 963865983540641820) (lf 2214830093) (lf 2214830093)) (node (lf 98531217821732469624815622) (lf 1035930175722389562) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280612) (lf 1044959919260631078) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277113))) (node (node (node (lf 1155205) (lf 3391869) (lf 1155205) (lf 1155205)) (node (lf 15637881001) (lf 1080990361923141660) (lf 15637881001) (lf 15637881001)) (node (lf 113813078204559) (lf 1035941172046774350) (lf 113813078204559) (lf 113813078204559)) (node (lf 892973) (lf 990910674807488526) (lf 892973) (lf 892973))) (node (node (lf 918813498284261508) (lf 1026915279751708679) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702697) (lf 1080958476622889004) (lf 11879702697) (lf 11879702697)) (node (lf 103367511405016791359471638) (lf 9371981942711529554020) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023635) (lf 990893084097576996) (lf 2023635) (lf 2023635))) (node (node (lf 14429659287) (lf 123151745449989) (lf 14429659287) (lf 14429659287)) (node (lf 11584834533905444192282) (lf 1008905279020630068) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101321431) (lf 1044959918186889238) (lf 15101321431) (lf 15101321431)) (lf 3293449)) (node (node (lf 122056529330318) (lf 1035926877187244060) (lf 122056529330318) (lf 122056529330318)) (node (lf 7047028807) (lf 8486511182484352008250) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 124808529051710) (lf 128108608413863) (lf 128108608413863)) (lf 3260743))) (node (node (node (lf 204805) (lf 139646903238663) (lf 204805) (lf 204805)) (node (lf 26941055131661) (lf 8855247897879028072492) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 1035951066443415636) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927727) (lf 122060555845652) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 1035923580733145134) (lf 3288473615) (lf 3288473615)) (node (lf 12148170899) (lf 918829987132964910) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348761) (lf 124803965501452) (lf 53332287348761) (lf 53332287348761)) (node (lf 7852564565) (lf 990906279042613296) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893333) (lf 1035953267547095140) (lf 10268893333) (lf 10268893333)) (node (lf 1423169371576303644) (lf 8486529193584326639668) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 53332287299617) (lf 1022408385615937568) (lf 53332287299617) (lf 53332287299617)) (lf 3211543)) (node (node (lf 11476967587) (lf 112155823800348) (lf 11476967587) (lf 11476967587)) (node (lf 15638143177) (lf 8855365009061525962828) (lf 15638143177) (lf 15638143177)) (node (lf 66527500738633) (lf 120960238510160) (lf 66527500738633) (lf 66527500738633)) (lf 3490135))) (node (node (node (lf 1253521) (lf 9060384796) (lf 1253521) (lf 1253521)) (node (lf 1062946280693858444) (lf 927836086876094508) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178579145) (lf 981902374564741206) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992464) (lf 122060555862038) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027202705) (lf 1144013269854748677) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025301) (lf 8412697177994545545262) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311374549144) (lf 1022424877082640398) (lf 119311374549144) (lf 119311374549144)) (node (lf 2023639) (lf 999917878491414608) (lf 2023639) (lf 2023639))) (node (node (lf 10404369013426299748362) (lf 918828887084204060) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 55531042054213) (lf 8486421110491804434490) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890896033) (lf 1022418281489170468) (lf 123709890896033) (lf 123709890896033)) (lf 3227941)) (node (node (lf 8412526040113556504708) (lf 113257751363612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388872717) (lf 8486529206778466173004) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992018976014504) (lf 5682263784414951669772) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3391845))))) (node (node (node (node (node (lf 90119) (lf 3457383) (lf 90119) (lf 90119)) (node (lf 10847144904496058220550) (lf 125351037141020) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082829) (lf 9371981929517390020684) (lf 114912724082829) (lf 114912724082829)) (node (lf 909411) (lf 999881590043754508) (lf 909411) (lf 909411))) (node (node (lf 1646761) (lf 119855827861532) (lf 1646761) (lf 1646761)) (node (lf 26941189316623) (lf 927836089292013612) (lf 26941189316623) (lf 26941189316623)) (node (lf 8265082710607389065360) (lf 8486529212276024311894) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194289) (lf 990906277566218266) (lf 16175194289) (lf 16175194289))) (node (node (lf 5570207763) (lf 102263507550266) (lf 5570207763) (lf 5570207763)) (node (lf 1098977826827436180) (lf 8855473078959908634670) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 190221619183642) (lf 124809334865934) (lf 190221619183642) (lf 190221619183642)) (node (lf 13872496543863466033208) (lf 127558248792168) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14698373275) (lf 1008900880973791260) (lf 14698373275) (lf 14698373275)) (node (lf 112713432342723) (lf 7896134307331279798330) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101206689) (lf 124809335046180) (lf 15101206689) (lf 15101206689)) (lf 3260711))) (node (node (node (lf 1204363) (lf 3506547) (lf 1204363) (lf 1204363)) (node (lf 7046832169) (lf 119854821228572) (lf 7046832169) (lf 7046832169)) (node (lf 44535523106831) (lf 963883578008715342) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056395) (lf 7674566188674247294990) (lf 2056395) (lf 2056395))) (node (node (lf 7453250302387237781643) (lf 139647037456412) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 981879284820557868) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 9371981937213971415130) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 990900780410650656) (lf 974931) (lf 974931))) (node (node (lf 83418980732527781374738436) (lf 1026932871938015239) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11511308765289616048152) (lf 918833288083767348) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123160135155916) (lf 1022401787874983958) (lf 123160135155916) (lf 123160135155916)) (lf 2089185)) (node (node (lf 10805764239) (lf 1080959575597105180) (lf 10805764239) (lf 10805764239)) (node (lf 127008023044291) (lf 8265105217603160948794) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108474179749) (lf 124809335144496) (lf 128108474179749) (lf 128108474179749)) (lf 3309885))) (node (node (node (lf 122887) (lf 3359103) (lf 122887) (lf 122887)) (node (lf 11745468587) (lf 139646433427484) (lf 11745468587) (lf 11745468587)) (node (lf 8781650092566125297862) (lf 1008923970718318676) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676941) (lf 990876590349172756) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593089371192508422) (lf 1144008872278605868) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686381) (lf 7527109347266800336942) (lf 16174686381) (lf 16174686381)) (node (lf 122609976533143) (lf 1144040757646000230) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 990888686185218086) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 139646433132549) (lf 1253401) (lf 1253401)) (node (lf 1126002723126591642) (lf 8043744285419708792884) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140202699612375) (lf 1022418280818081818) (lf 140202699612375) (lf 140202699612375)) (lf 3211535)) (node (node (lf 1297054836503805968) (lf 927843783054671900) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7047094345) (lf 8855464078357723643962) (lf 7047094345) (lf 7047094345)) (node (lf 9076843046387410583718) (lf 1022435875822960708) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440975))) (node (node (node (lf 598041) (lf 98959536390149) (lf 598041) (lf 598041)) (node (lf 97318390292645) (lf 8264979109117012951084) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298454544) (lf 1080989262411497556) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114734831) (lf 999889287296352278) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288604689) (lf 918833288956182580) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 963865983540953134) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 124809334849548) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523817079) (lf 999913478834225208) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393365) (lf 1144039658134208517) (lf 12416393365) (lf 12416393365)) (node (lf 1515681) (lf 1035926878395613236) (lf 1515681) (lf 1515681)) (node (lf 15101321437) (lf 1022425977802244128) (lf 15101321437) (lf 15101321437)) (lf 3162395)) (node (node (lf 88253503491431971867082756) (lf 1035940071326973980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107521091) (lf 1026932871938080844) (lf 6107521091) (lf 6107521091)) (node (lf 108807751488355205487591464) (lf 120960775381080) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3359083) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 139646433132572) (lf 15503515811) (lf 15503515811)) (node (lf 114912724033677) (lf 963883575726997582) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355938164704931299370) (lf 990879888347234316) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1812045835) (lf 125351036682245) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943849737030778894) (lf 1008900880974118956) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8855446076609772716176) (lf 1035945570093285462) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177937) (lf 990882088712699936) (lf 16175177937) (lf 16175177937))) (node (node (lf 10134659219) (lf 1008908580038639674) (lf 10134659219) (lf 10134659219)) (node (lf 16577405095) (lf 7600896326860307644468) (lf 16577405095) (lf 16577405095)) (node (lf 122610379350227) (lf 1022401787740766228) (lf 122610379350227) (lf 122610379350227)) (lf 2056379)) (node (node (lf 18143888236557) (lf 94566053412892) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026930679425286276) (lf 8855364999165921312826) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876195) (lf 1022418281623388198) (lf 1876195) (lf 1876195)) (lf 3211569))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 1080987063388209180) (lf 12416524455) (lf 12416524455)) (node (lf 12322920481182758551566) (lf 981897976518230094) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584194661) (lf 999890386271125518) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000833945388945089052676) (lf 837764097616855084) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215841098488869093392) (lf 1008900882584829996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308434414017740820) (lf 8486529217773582450784) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023669) (lf 990910676015448096) (lf 2023669) (lf 2023669))) (node (node (lf 810731505810817156) (lf 963883575726948359) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515673) (lf 8265069185507607035956) (lf 1515673) (lf 1515673)) (node (lf 14832845004) (lf 1022424877619511318) (lf 14832845004) (lf 14832845004)) (lf 3416479)) (node (node (lf 14966546583) (lf 918833285130780700) (lf 14966546583) (lf 14966546583)) (node (lf 8486466154191170060422) (lf 963872582892437562) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 1022425979412856888) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567))) (node (node (node (lf 1171591) (lf 3473791) (lf 1171591) (lf 1171591)) (node (lf 11745452195) (lf 8412499018511429255212) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 117655797940308) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 990893083023835156) (lf 1957999) (lf 1957999))) (node (node (lf 113811198713999) (lf 837765197128482862) (lf 113811198713999) (lf 113811198713999)) (node (lf 8855234388183685070992) (lf 8043618181331607306286) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076770979996205891734) (lf 1022399588180606988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 991349) (lf 120957419634726) (lf 991349) (lf 991349))) (node (node (lf 5972893719) (lf 1035945571099918422) (lf 5972893719) (lf 5972893719)) (node (lf 3959791645) (lf 963869284357554228) (lf 3959791645) (lf 3959791645)) (node (lf 17114587355) (lf 972862188551864346) (lf 17114587355) (lf 17114587355)) (lf 3326223)) (node (node (lf 10625756950164750401552) (lf 1008908577555300380) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564270279) (lf 1035930176930496570) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 1022431477910601798) (lf 66527500755045) (lf 66527500755045)) (lf 3342673))) (node (node (node (lf 1253511) (lf 102258473926661) (lf 1253511) (lf 1253511)) (node (lf 130304007577741) (lf 837764096744439852) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858316945) (lf 1144040757645852756) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911055) (lf 999900282412793878) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715087) (lf 98964972666932) (lf 10805715087) (lf 10805715087)) (node (lf 3825639461) (lf 1080959575597416494) (lf 3825639461) (lf 3825639461)) (node (lf 103972048106303450790821912) (lf 1022399588314824718) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523800663) (lf 120960238354494) (lf 8523800663) (lf 8523800663))) (node (node (lf 14564139161) (lf 1080990363466727526) (lf 14564139161) (lf 14564139161)) (node (lf 13356277955) (lf 1144013269855305780) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 1022435873407041568) (lf 123710025179297) (lf 123710025179297)) (lf 3211553)) (node (node (lf 125905692565667) (lf 113255335444508) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980235) (lf 8043744298613848326220) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 1044959922616074328) (lf 132506789388489) (lf 132506789388489)) (lf 3490139)))) (node (node (node (node (lf 548899) (lf 3375473) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 1035945568885194780) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898132676) (lf 1080977167783460942) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941707) (lf 990893082486964236) (lf 1941707) (lf 1941707))) (node (node (lf 10403029131) (lf 131950321729564) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 8043744281021662281772) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704933395) (lf 1144031961552978006) (lf 5704933395) (lf 5704933395)) (node (lf 16175145137) (lf 7969786161343779700768) (lf 16175145137) (lf 16175145137))) (node (node (lf 10403111059) (lf 1080966172666970119) (lf 10403111059) (lf 10403111059)) (node (lf 135252279705750) (lf 8264979113515059462196) (lf 135252279705750) (lf 135252279705750)) (node (lf 122610245066907) (lf 1022418280415428628) (lf 122610245066907) (lf 122610245066907)) (lf 1720444884563640382)) (node (node (lf 1946378253) (lf 918829986595848220) (lf 1946378253) (lf 1946378253)) (node (lf 56630687948871) (lf 981886979388637242) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 1022435873809694758) (lf 1876069) (lf 1876069)) (lf 3178809))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 15637749925) (lf 1080989262411497500) (lf 15637749925) (lf 15637749925)) (node (lf 114912858267791) (lf 8486529207877977800782) (lf 114912858267791) (lf 114912858267791)) (node (lf 893029) (lf 120955809021966) (lf 893029) (lf 893029))) (node (node (lf 112711552835723) (lf 94566926155820) (lf 112711552835723) (lf 112711552835723)) (node (lf 11216124826914660876304) (lf 1026915281094344748) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106488855) (lf 9372026976508780085344) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 7674593222366639472676) (lf 2007219) (lf 2007219))) (node (node (lf 1252013892092182534) (lf 1080977169192976462) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 4228341811) (lf 9371873829932193398836) (lf 4228341811) (lf 4228341811)) (node (lf 140202833862875) (lf 124809334931478) (lf 140202833862875) (lf 140202833862875)) (lf 3211529)) (node (node (lf 999887088542466190) (lf 981883680853491740) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 4899528773) (lf 8486484160886587736122) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 1044959920468590648) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342661))) (node (node (node (lf 139271) (lf 98964972404743) (lf 139271) (lf 139271)) (node (lf 12550758539) (lf 7896017206044386557996) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192783) (lf 119854821228628) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 999913476418306068) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 963865986695086126) (lf 1187857) (lf 1187857)) (node (lf 1482931) (lf 8855274920576303972398) (lf 1482931) (lf 1482931)) (node (lf 53332287348821) (lf 1022408384273760268) (lf 53332287348821) (lf 53332287348821)) (node (lf 958565) (lf 120958090723376) (lf 958565) (lf 958565))) (node (node (lf 3825475609) (lf 117656804851798) (lf 3825475609) (lf 3825475609)) (node (lf 434221) (lf 981883682867068980) (lf 434221) (lf 434221)) (node (lf 17114587343) (lf 124809469181978) (lf 17114587343) (lf 17114587343)) (lf 3277077)) (node (node (lf 2617548835) (lf 102262634922012) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 1144016568390189114) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755017) (lf 1044959921408114758) (lf 66527500755017) (lf 66527500755017)) (lf 3359063))) (node (node (node (lf 1253509) (lf 112159246352412) (lf 1253509) (lf 1253509)) (node (lf 8707655931444491223180) (lf 8412634126500250615852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573265) (lf 8265123247394833252438) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040714415) (lf 990906277297782806) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879456909) (lf 1008905281637974068) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 8412679163596036030510) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159866687688) (lf 1022408384407977998) (lf 123159866687688) (lf 123159866687688)) (node (lf 2089207) (lf 122060556238916) (lf 2089207) (lf 2089207))) (node (node (lf 50031738707979) (lf 783720896249823260) (lf 50031738707979) (lf 50031738707979)) (node (lf 14161600707) (lf 8043699252721969889338) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961617) (lf 1044959918857977888) (lf 123709890961617) (lf 123709890961617)) (lf 3326241)) (node (node (lf 6641602578041397330052) (lf 1026933971449659420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698504387) (lf 8412697194487219961932) (lf 14698504387) (lf 14698504387)) (node (lf 8855486620552901755048) (lf 127558584352872) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 1008926169741606940) (lf 3288670245) (lf 3288670245)) (node (lf 8707854107422429315212) (lf 8265105228598277226574) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 122060555780108) (lf 1958091) (lf 1958091))) (node (node (lf 11476787339) (lf 9060679708) (lf 11476787339) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 963864886311043116) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 8486529214475047567450) (lf 14430134419) (lf 14430134419)) (node (lf 974965) (lf 999900283083882528) (lf 974965) (lf 974965))) (node (node (lf 1220629) (lf 927853682350473292) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 9371783757939645825076) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 1022435872601735188) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17114718431)) (node (node (lf 1946329101) (lf 981880382318559260) (lf 1946329101) (lf 1946329101)) (node (lf 127007486189767) (lf 1080966172667183162) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076771388835266596) (lf 1022418282294476848) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309881))) (node (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034123428) (lf 126451891093532) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609439694991) (lf 9371981930616901648462) (lf 122609439694991) (lf 122609439694991)) (node (lf 7315497005) (lf 122060555796494) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891447050372) (lf 1035922479140667399) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702673) (lf 9372026947921477763116) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713690646) (lf 9372026978707803340900) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2023603) (lf 8560118002699601379364) (lf 2023603) (lf 2023603))) (node (node (lf 1237139) (lf 123154228576340) (lf 1237139) (lf 1237139)) (node (lf 137451504287914) (lf 1026919677798547508) (lf 137451504287914) (lf 137451504287914)) (node (lf 140202833862863) (lf 1022405086678351898) (lf 140202833862863) (lf 140202833862863)) (lf 3326217)) (node (node (lf 122056126677134) (lf 1080962874132037660) (lf 122056126677134) (lf 122056126677134)) (node (lf 5436416069) (lf 8855446063959214129210) (lf 5436416069) (lf 5436416069)) (node (lf 131407143297191) (lf 124809065988158) (lf 131407143297191) (lf 131407143297191)) (lf 3293511))) (node (node (node (lf 204817) (lf 94560953008133) (lf 204817) (lf 204817)) (node (lf 3288703013) (lf 810742498980167724) (lf 3288703013) (lf 3288703013)) (node (lf 53331750395921) (lf 1080987063388209236) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523735119) (lf 1044956069761974292) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957263) (lf 1080959577006932014) (lf 5435957263) (lf 5435957263)) (node (lf 1532083) (lf 8412634127599762243630) (lf 1532083) (lf 1532083)) (node (lf 66526426882121) (lf 1022424876948422668) (lf 66526426882121) (lf 66526426882121)) (node (lf 7852433461) (lf 999913478297354288) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805780631) (lf 1035953267681312868) (lf 10805780631) (lf 10805780631)) (node (lf 69823216705583) (lf 8855464075059188760628) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520556769360) (lf 1022413883174158368) (lf 193520556769360) (lf 193520556769360)) (lf 3227927)) (node (node (lf 12013838499) (lf 963882476215304220) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 927853681478058060) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 124809335406672) (lf 66527500738601) (lf 66527500738601)) (lf 3178841))) (node (node (node (lf 1384593) (lf 117653515763717) (lf 1384593) (lf 1384593)) (node (lf 1433647) (lf 7896134299634698403884) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 9371927891819419615318) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992432) (lf 1044957169407819798) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1204243) (lf 1144013270325116980) (lf 1204243) (lf 1204243)) (node (lf 828761849185206420) (lf 981880384332185646) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1008925627905540248) (lf 1022425976594284558) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 66528440295513) (lf 122060556337232) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12550627475) (lf 927836086473162780) (lf 12550627475) (lf 12550627475)) (node (lf 55531042086981) (lf 8855355991966666555450) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101304993) (lf 1022424878559035428) (lf 15101304993) (lf 15101304993)) (lf 3260709)) (node (node (lf 1368103) (lf 1144027563506122780) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386436) (lf 8855464088253328293964) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909421) (lf 5903624713299868942348) (lf 909421) (lf 909421)) (lf 3424613))))) (node (node (node (node (node (lf 155655) (lf 3211625) (lf 155655) (lf 155655)) (node (lf 11342766243) (lf 126450682986524) (lf 11342766243) (lf 11342766243)) (node (lf 121509793849485) (lf 1080976068808933452) (lf 121509793849485) (lf 121509793849485)) (node (lf 909387) (lf 5903651734897633214476) (lf 909387) (lf 909387))) (node (node (lf 7379454317793767374980) (lf 123151744991237) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 9371873825534146887724) (lf 34637904994319) (lf 34637904994319)) (node (lf 8855378520966094717072) (lf 8855464093750886432854) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175177961) (lf 990910675612794906) (lf 16175177961) (lf 16175177961))) (node (node (lf 1812127763) (lf 963872583764852794) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296204436) (lf 1080959576134516782) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 190221619118106) (lf 124809469083662) (lf 190221619118106) (lf 190221619118106)) (lf 13872496542763149099064)) (node (node (lf 120409073868939) (lf 1026915279751708700) (lf 120409073868939) (lf 120409073868939)) (node (lf 125907840311491) (lf 8265069188806141919290) (lf 125907840311491) (lf 125907840311491)) (node (lf 8302034753247350751392) (lf 124809469263908) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3309863))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 1144034160575987740) (lf 7046897705) (lf 7046897705)) (node (lf 12322920481182758551622) (lf 9371909873022863589454) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056363) (lf 990879888481452046) (lf 2056363) (lf 2056363))) (node (node (lf 1155085) (lf 783720902088310828) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 9371927868729675431980) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308436063486623812) (lf 1080983765390327898) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 811091) (lf 999907979665391648) (lf 811091) (lf 811091))) (node (node (lf 83418980840616371656237060) (lf 1080976069681348684) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11511308765289616048152) (lf 9371864822732938641460) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123160135155916) (lf 1022405086409916438) (lf 123160135155916) (lf 123160135155916)) (lf 1974497)) (node (node (lf 14966595735) (lf 95665565057052) (lf 14966595735) (lf 14966595735)) (node (lf 127008023109831) (lf 8412679170193105797178) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041039229124) (lf 124809469362224) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162431))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 6862972516317008347180) (lf 11611234467) (lf 11611234467)) (node (lf 8781587041621250719886) (lf 1026938369496236116) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15906676909) (lf 990879888884105236) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961593105863934074886) (lf 1144008871808172039) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 132503030833297) (lf 7600896323561772761134) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061571270) (lf 1144046255204139120) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1728691) (lf 999895885439959078) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 139646903238740) (lf 1677910037) (lf 1677910037)) (node (lf 3959857197) (lf 8265105214304626065460) (lf 3959857197) (lf 3959857197)) (node (lf 14967070935) (lf 1022424877887946778) (lf 14967070935) (lf 14967070935)) (lf 3244303)) (node (node (lf 10625756950164750401552) (lf 102260219002908) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047159881) (lf 1026922977675739194) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 124809335308356) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457359))) (node (node (node (lf 598057) (lf 98964972404764) (lf 598057) (lf 598057)) (node (lf 97318390292621) (lf 8412553061706957799468) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461164236816) (lf 125352379449428) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194319) (lf 999890386807996438) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436088337) (lf 927840484519739397) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 981880382318870574) (lf 1482805) (lf 1482805)) (node (lf 66526963769417) (lf 124809469067276) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147495) (lf 990910677626060856) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877013) (lf 1144039658134208519) (lf 14563877013) (lf 14563877013)) (node (lf 1450145) (lf 9371981916323250487348) (lf 1450145) (lf 1450145)) (node (lf 123710025212065) (lf 936836690067718176) (lf 123710025212065) (lf 123710025212065)) (lf 3244315)) (node (node (lf 88255274378863047984037892) (lf 1080976068271767580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893214411) (lf 1035940071327039564) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205353373736) (lf 124809335472216) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3391835)))) (node (node (node (node (lf 286731) (lf 3391851) (lf 286731) (lf 286731)) (node (lf 15503581351) (lf 981902372551442460) (lf 15503581351) (lf 15503581351)) (node (lf 121510062301325) (lf 981897974504915022) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958125) (lf 999887087601975308) (lf 1958125) (lf 1958125))) (node (node (lf 1812062219) (lf 125353386082332) (lf 1812062219) (lf 1812062219)) (node (lf 97318524510351) (lf 1080958476085788716) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 9371981935014948159574) (lf 5839167571) (lf 5839167571)) (node (lf 16175177905) (lf 999889287967440928) (lf 16175177905) (lf 16175177905))) (node (node (lf 10403094675) (lf 1035930175722176517) (lf 10403094675) (lf 10403094675)) (node (lf 16577257623) (lf 837768492375031860) (lf 16577257623) (lf 16577257623)) (node (lf 122610379350171) (lf 1022405086275698708) (lf 122610379350171) (lf 122610379350171)) (lf 25502318700)) (node (node (lf 2214830107) (lf 1144008871808172060) (lf 2214830107) (lf 2214830107)) (node (lf 1026932878448541828) (lf 927843785873408058) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892579) (lf 1022424878693253158) (lf 1892579) (lf 1892579)) (lf 3260721))) (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 123153356161052) (lf 15637749927) (lf 15637749927)) (node (lf 12322920480632667160590) (lf 8486511193479468286030) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 925805) (lf 7674638246268285353998) (lf 925805) (lf 925805))) (node (node (lf 81000834017446539126980612) (lf 918828890909671468) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494582086001678942224) (lf 9371954890327439704108) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544308436063486509076) (lf 8855464099248444571744) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056437) (lf 999917875270189088) (lf 2056437) (lf 2056437))) (node (node (lf 98966046916740) (lf 963883579015348302) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416622761) (lf 8486430114392524308532) (lf 12416622761) (lf 12416622761)) (node (lf 15034196172) (lf 1022425977131155478) (lf 15034196172) (lf 15034196172)) (lf 3514795)) (node (node (lf 14966546575) (lf 927840484519739420) (lf 14966546575) (lf 14966546575)) (node (lf 8486466157489772093574) (lf 9371909862027747311674) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892455) (lf 1022431476971077688) (lf 1892455) (lf 1892455)) (lf 3195205))) (node (node (node (lf 1237127) (lf 3506559) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 6862999537914772619308) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412365) (lf 1144031961552699476) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211047) (lf 972858889278570516) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706443) (lf 837765192095219719) (lf 13892706443) (lf 13892706443)) (node (lf 1466419) (lf 8264979110216524578862) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 1022401787203895308) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131109) (lf 122056931262502) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797333) (lf 1080981565829988359) (lf 2214797333) (lf 2214797333)) (node (lf 483373) (lf 9371909858729212428340) (lf 483373) (lf 483373)) (node (lf 140202699579599) (lf 1022435873004388378) (lf 140202699579599) (lf 140202699579599)) (lf 3178773)) (node (node (lf 1319065) (lf 1026922976333217820) (lf 1319065) (lf 1319065)) (node (lf 15638012103) (lf 9371981919621785370682) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498697) (lf 1022435875957178438) (lf 57731273498697) (lf 57731273498697)) (lf 3375445))) (node (node (node (lf 1384583) (lf 102263507337244) (lf 1384583) (lf 1384583)) (node (lf 130303739076749) (lf 9371783753541599313964) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 131949449314388) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911023) (lf 122055857520662) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456911) (lf 963869285229969460) (lf 11879456911) (lf 11879456911)) (node (lf 3825639445) (lf 95665565368366) (lf 3825639445) (lf 3825639445)) (node (lf 103972048137830297584074776) (lf 1022401787338113038) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986798679) (lf 120960775290942) (lf 7986798679) (lf 7986798679))) (node (node (lf 7969822190145161576596) (lf 1144040757645852677) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13624713411) (lf 7600977394952135344186) (lf 13624713411) (lf 13624713411)) (node (lf 15101321425) (lf 124809335013408) (lf 15101321425) (lf 15101321425)) (lf 3244321)) (node (node (lf 125906229436579) (lf 963883575726948380) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893198019) (lf 8486466156383682871372) (lf 13893198019) (lf 13893198019)) (node (lf 132506789388457) (lf 15235530972) (lf 132506789388457) (lf 132506789388457)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 1080981565829988380) (lf 3288670247) (lf 3288670247)) (node (lf 8117504253868195217548) (lf 113257751412814) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941675) (lf 990899679556829196) (lf 1941675) (lf 1941675))) (node (node (lf 11476770955) (lf 131948911755271) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 8265105209906579554348) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107619411) (lf 8486511200076538052698) (lf 6107619411) (lf 6107619411)) (node (lf 132506789224625) (lf 990888685782564896) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013756563) (lf 1080966174210916410) (lf 12013756563) (lf 12013756563)) (node (lf 1107986675349635222) (lf 8486340042399976734772) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610245001371) (lf 1022424877485293588) (lf 122610245001371) (lf 122610245001371)) (lf 210015244697662)) (node (node (lf 18143888187405) (lf 927837185984806940) (lf 18143888187405) (lf 18143888187405)) (node (lf 98530627489893313900199942) (lf 1008908577555513402) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139018789) (lf 124809335062566) (lf 57731139018789) (lf 57731139018789)) (lf 3211577))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 12416589993) (lf 125352379449372) (lf 12416589993) (lf 12416589993)) (node (lf 131406606508239) (lf 8855464089352839921742) (lf 131406606508239) (lf 131406606508239)) (node (lf 7315693645) (lf 122055320649742) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552868493) (lf 963864887183458348) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702701) (lf 9371972904725949218860) (lf 11879702701) (lf 11879702701)) (node (lf 12618104419557713788998) (lf 8855473108646722584676) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056439) (lf 6789194542823244169252) (lf 2056439) (lf 2056439))) (node (node (lf 10256777027746147745798) (lf 1080977167783411719) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4228341787) (lf 963869282075836468) (lf 4228341787) (lf 4228341787)) (node (lf 15101321435) (lf 124809469149206) (lf 15101321435) (lf 15101321435)) (lf 3227913)) (node (node (lf 122056529363094) (lf 1008905279020367900) (lf 122056529363094) (lf 122056529363094)) (node (lf 5436416071) (lf 8855419042361449857082) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563297027211302) (lf 124807723647038) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162439))) (node (node (node (lf 204807) (lf 102263507337223) (lf 204807) (lf 204807)) (node (lf 6862972516324592599178) (lf 8043591158634331406380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750412305) (lf 1144034160575987796) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735143) (lf 990910675210141716) (lf 8523735143) (lf 8523735143))) (node (node (lf 1140973581) (lf 1026916381478387758) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 837765196256067630) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882133) (lf 1022413881831981068) (lf 66526426882133) (lf 66526426882133)) (node (lf 958549) (lf 122057602351152) (lf 958549) (lf 958549))) (node (node (lf 5972959257) (lf 1035947767908483079) (lf 5972959257) (lf 5972959257)) (node (lf 434205) (lf 9371927873127721943092) (lf 434205) (lf 434205)) (node (lf 9371954918371161194702) (lf 1044959918455324698) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3293461)) (node (node (lf 2885984291) (lf 1144016568389681180) (lf 2885984291) (lf 2885984291)) (node (lf 14564335817) (lf 927853679062138956) (lf 14564335817) (lf 14564335817)) (node (lf 66527500754985) (lf 972891875365814352) (lf 66527500754985) (lf 66527500754985)) (lf 3408215))) (node (node (node (lf 1384581) (lf 113254932381703) (lf 1384581) (lf 1384581)) (node (lf 1062946280693907596) (lf 8855355984270085161004) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178595473) (lf 8412697199984778100822) (lf 132505178595473) (lf 132505178595473)) (node (lf 1974385) (lf 999913476552523798) (lf 1974385) (lf 1974385))) (node (node (lf 14026940557) (lf 1080962875541815348) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 963865985822670894) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008925627905540248) (lf 1022413881966198798) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577781975) (lf 990910678565584966) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404224881745549475850) (lf 810742494416699420) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8338874188302428700867) (lf 8265060181606887161914) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305049) (lf 1022408385884373028) (lf 15101305049) (lf 15101305049)) (lf 3178789)) (node (node (lf 8412490009117514285188) (lf 1035941170838618140) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698504331) (lf 8855419052257054507084) (lf 14698504331) (lf 14698504331)) (node (lf 1049465172316979368) (lf 5903597691702104670220) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 1026940568519524380) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898083468) (lf 8412679181188222074958) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 5903633721598635327502) (lf 1958059) (lf 1958059))) (node (node (lf 13624270987) (lf 139646432673797) (lf 13624270987) (lf 13624270987)) (node (lf 1071953480082866318) (lf 9371909854331165917228) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14698569923) (lf 8855464095949909688410) (lf 14698569923) (lf 14698569923)) (node (lf 958563) (lf 120957016981536) (lf 958563) (lf 958563))) (node (node (lf 46731190509587) (lf 112159112200268) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524279119913) (lf 7600977391653600460852) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224362949183415074970) (lf 124809334915092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1148555360443678942)) (node (node (lf 10805797015) (lf 1008901980485435420) (lf 10805797015) (lf 10805797015)) (node (lf 127008023060679) (lf 102262635135034) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307766132933) (lf 1022424879364341808) (lf 130307766132933) (lf 130307766132933)) (lf 3326265))) (node (node (node (lf 1351813) (lf 3441021) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 1144040757645852700) (lf 1400875) (lf 1400875)) (node (lf 122609439662223) (lf 1080977168320561230) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175177957) (lf 7969669061156398088212) (lf 16175177957) (lf 16175177957))) (node (node (lf 918828891648401540) (lf 1080958477495304236) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16174686383) (lf 1144008871808794668) (lf 16174686383) (lf 16174686383)) (node (lf 122610110881991) (lf 1144039658134372452) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 7674728330355460833316) (lf 2056419) (lf 2056419))) (node (node (lf 14429642899) (lf 123151745449991) (lf 14429642899) (lf 14429642899)) (node (lf 137451504287898) (lf 1080962874132299828) (lf 137451504287898) (lf 137451504287898)) (node (lf 15101321423) (lf 1022407285701640218) (lf 15101321423) (lf 15101321423)) (lf 3195149)) (node (node (lf 1318945) (lf 98964099989532) (lf 1318945) (lf 1318945)) (node (lf 5973286981) (lf 1008908579166224442) (lf 5973286981) (lf 5973286981)) (node (lf 135805189808295) (lf 127558583386174) (lf 135805189808295) (lf 135805189808295)) (lf 3342663))) (node (node (node (lf 335889) (lf 94566925828124) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 9371756731943835041836) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418129) (lf 123153356161108) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523735087) (lf 999883789738131478) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731789) (lf 1080959575597105159) (lf 2214731789) (lf 2214731789)) (node (lf 1466531) (lf 8855355985369596788782) (lf 1466531) (lf 1466531)) (node (lf 66526426882073) (lf 1022425976460066828) (lf 66526426882073) (lf 66526426882073)) (node (lf 16443547829) (lf 990910677089189936) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393367) (lf 1080989262411497477) (lf 12416393367) (lf 12416393367)) (node (lf 174826577149998) (lf 1026919679140855860) (lf 174826577149998) (lf 174826577149998)) (node (lf 193520556769312) (lf 1022418281220735008) (lf 193520556769312) (lf 193520556769312)) (lf 3277079)) (node (node (lf 11476983971) (lf 981896874993221660) (lf 11476983971) (lf 11476983971)) (node (lf 5302231115) (lf 963882476215369804) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642313) (lf 138003474939984) (lf 66528037642313) (lf 66528037642313)) (lf 3211609))) (node (node (node (lf 1646737) (lf 117653515763719) (lf 1646737) (lf 1646737)) (node (lf 26941189349415) (lf 8043708252224643252268) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085556881) (lf 8412724221582542372950) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510795824) (lf 990879889286758426) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1543675923) (lf 1144013269854748679) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319140) (lf 8486529190285791756334) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123159866572952) (lf 936826794463068174) (lf 123159866572952) (lf 123159866572952)) (node (lf 66527500640313) (lf 1044956073788506192) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111123) (lf 94563637493788) (lf 14698111123) (lf 14698111123)) (node (lf 97926090784102505085681668) (lf 918836586618650682) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101272273) (lf 1022425978070679588) (lf 15101272273) (lf 15101272273)) (lf 3162407)) (node (node (lf 56628003282983) (lf 117653516222492) (lf 56628003282983) (lf 56628003282983)) (node (lf 12249124497688531386380) (lf 1026932873280389196) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 893027) (lf 990873291277369356) (lf 893027) (lf 893027)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p28118 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199c1f384489077403441d5053807600fc828903311c60d544565051858a09ea827c3e31e2941360c88d3c82ef1d940bb47c7903a1f1a825c2151b350d161478344a08301a482080b09007198c2e147e58fca211c3f8855c8f8b200c41787c48fff20743ff50498cae16ca232c46503961f2c40987708e6f209c39b8068a08f1f340e387ab0ee94116232902da05a01a2821c7fd105e20fa3acc8350eb1208641e88210d5540de0e390370eb91f7e3ef8751906e1d42537ca5f069629ba820c73f0e6940fe3b781cca07b03fc09b503b809e014418d4823905e208c35550398ed61d0e41a87428fc3071c3f09037904e1dba39fc8370e7d40d60278051062d40ce1a7834b115103e607c8086a0631c2c294502f86f2129a39cc0690e721f8a816c737104e1f22815c2c7010d1dee413877aa05303c4043502782da021a812c2b9204719a414f50219e2a1b5c80fc6010e1d407624c83750751406e10e81e4a033401c28f862b0942127c12582470061405e17282e31f811f6641787d8a0270adc14f4805903a20127cccf9920262c6a80ac7f30abd404e1a889bea023125c282500f892e140a806c83d0fe51f0e41c88470f85402e36a870ea0131bac32b8712a00f1884361851ea00b0e542d94f838fce3e0a801c0a906fa100252ec35914b93c3e23584469e1b0f5404343438e1a3c341a18f0f05c60b947e34765906a1d92800c7711fff1ce40344f0d8e1a18a412982551e191e6641387989ffb061478c479d8fde1e727fdc49709713fe62dd85f690231944389460d902218327e2c70d0d8e0b8c1728fc50a411cb6396883a9fef114433f4ff585ba3e6a7d2c3e10c723e921a0c70d049e0d027c3c24f0c551cc606884488d3b1f9c7c187e50e261cc434e8f869f7b211c3f24f838a0e14143038fbc908b1fcc2b047f7874e3c223f3c84510921cc439688390fce3fd2397c72f0fed0c9e0348f83064d3fd628385050c023fce350870e9fe31b5c38747198e2e1c6434e85fd0e1d3fbe12a81811f713fb626a84b89fd70a941b44f198e1a3c6227cc4f50a523c0227ac4f5010613e27f4c70d06893f9e0a181b69fcb1c342f94fe38e1a1c7a7f0c70d030a3ed2267c6fb02860c6a264c4cf0d7613227efc6670c550fbe1f983ef00613f76387871b1fb71bac32b87148b6f162c2db4fd98b1e19b41d386f70b8d3f5e1f38fa69fab1b5c5a04fd3845e08a42d44fd18b1e164c108480d8e6220343064fcf8c1a20e4423880c8fdb1cbc3f64fcd8c723cc67e6870f10721cc43f288451e613f361f1865d0d3a1a843898fcb8912140a7e4c83d0fcd3f1e1fb8fc587ea00c27e1c2491e493f061f683e90061122624487e69f333c941248f989f7f3e544254fbd8d4a1c4a7ddc5910b2600c27dcc70d05ba0d127dbc70d030a0d027dac4990a8e14827d9c6ed0e253ec642087c1903a1f027d7c63308a20f7c05483fe9f5b19f47d5c83b107a205a7d4cf1310293e9e3248f689f4b212439687e7108a1cc441c870f0d42140a7d1c6510e293e8616e8f238e1a3c8a7cec7311f393e7e127829e9f3b21143894f9b8df6050c18a471b8e3621127ccca5d06b226fa7cbc6c709a13e5641788029f2718343f5881d1021186e30f861b0679182e16282728c07180c305867f050210b27c8c48f096d3e3e317870e9f1b126437d8547028613427c5c7131f1321143988f8790721c3a7c2c3e30a05142e1f1850a8f131f9438dc84710710a36121835d051a1c6c3c4881d10993e0e3cd873990261ce22dcc36d07550a4e02885b905260842183c03f045207640fc42fd85fa1ad418341c9829e040409181c91f031d4441b876c9eff126428d411381be0712088c11302221b227bec2d706793dee16a8314825300f416a82e102513c2637c8f089ef300f40b280869eef163c2de862a9eeb07640fb81f50dbe0c027b9c1d903ed3dc60288245048e08427b7c22b045209ca7b6c1df04ad3dae1e483cb08293da638682490c553d9e1f3862a9ecb014411680869ec7088c1914f61821e05940944f5f8e1602e405d8f55848a1924007c3eb0c55000610e800f000209740f28f5505593d7602983cf010d3d6e08782f702513d6605c80bb0c9209ca7abc3d90d2617e205cc03b01713d563c68779906e1de27a9c011000a000403483970e661ede41a87b688f311e40434f51830a3cfa7a7c10d025d3d3624784d5096d3d2e33a844a9e9305fc0c180309e2f12643858f170a420fd41d5420785be0cac10383129e8f073c09c81ba9e8b1c4c790855c89131cb44244483890601fc2444f43889e0f7c1ff4f0b9e1614827a0c44f0ac13cfe386824906813cf60a184ca9e770b5c1824f3989aa15722d3c58d0b4d3cde3ae88270e8d3cd637d86c89e671c2c1f5851e9e6319741f187130d4a140a797c6ed1e5b19743894f2b85ba1b22790cf130fe12ae655c8f2117953ca61c380309e4f1c2c24c854307e21462788c70b0932150c1f8852095733c941248f1115713c9638682dd06793c8e127833c9e430d4451d4f1f8fca1f9c398872d1072212478ec70f1e3717f43894f1985ba0cfa78bc3f109321482407c60d109220f44074f158922140a789c84710893c461ac8a3a9e1f147c36383429e1b147c785c49f094200c2784c58f0cde083c2e34f0786e60ec22f9c6f50e3d17c62f880850be5) (q (ReplayFast.packedGroup 6 0x1c3a893c31d062944963738822a2470b7c10851218aca14a288fc24504ed4476122829ea23706fc1b45119848a18aa88bc365062929de31c8a76a22b18d431d8ab28a0b1244282459d86fa1672889c3ef0c55444636c906ea0eb1b7c83a5061a0c23fa2887c351148542ce33690b2a21b1914885c6df0b4d44260498030a20f19cc38f51058c761c3a881c4d90e092c1632f8b04a203135c25c50ff89ae129a87ec4d71ff543ee36c8f1f1f0543e636f90f783e616a253bc63b14ed43d616b833e9eb319847ac50f384aa3ee2878d0bb153543be1278f7ca1db17fc38747a38f461d4c09150eb8d9a1b5c63750e98e7620e2800d0010389439e042808109fd12f61c984bca1cb0d2c5a94fed891e3fb2871c6cd20dd43863148276a1bf125c2488c4aa1bb0d5c1a88b18a1b70d5c1ac8a5aa1b301fc1c550d78f12141a86ac3a30061123603d848ca1a70b5c1805091891e4242868c7510e65433e0f986470b59433636b906f0f123c2a865c48f094d4326790855ea18f092419e50c585ae1b22861c83b0abd0bae3e887ef104612a41758704a1830f14113902da05a118a85fc6e50d9a3e2a85ec72d0e1d402e31a900aa17709247be50b9812e02e285bc1eb04e542d624890a6a08b0fac82250b3874e1112858c6d70dda1354857d0ab0abd42b61b883889f173c7c28186010c0e3e2a853c6d720e23c7c2818849214d42ae3f987f121531cb47898f1ca14f181c38950a58ffe1662851c393096d42862e483930b81427e3f685048fa71f4c421509d81e20a7a84dc36d07514266837844f20bb4174421508b8d9a1ba483d84d71e2a0e4c3f4908b0b81425e2e385c1045e17ea84ac6d720dd424e1bf87ab00d1424626b84b6a11f209c380908d8ff220a2845c7ef0b921c02844c805104d421e18e82fe8d571fb4355501b86fa406a842c72d1055420e11d85f4a1031b3c2e68702a0ff135480ad071202941f636684e120e220ac382507b892e135c78a84b70fb21fa283cc7350f220aca83bc5cd1ebf18dc7af501ba0363c2a83ac1f305fd41ce1138219103d41c67e4872d20410af609b87590e550aee15e82bb010d41be31c870ea0db1b34828c63920a241ae3c4870ea0830f8c8208f14a0d313842ae505d8e5e1572828c49720930f8428150458a461462820c7eb0f8e10b281ec2390be90b0616182c1010d406e25387d10fd14066368900589c21c0215ac7350f220ad27bac4990a313d7e1be85989eb71364380433b84860cea7acc2410c193cf61b683ac9e2f135c3804f0b87c23c52428c04b2089211e0199040907b1c2c80c46038cc2180a0e4c18b039120de3858f0a906b00fc7ba482f80763d7a416c03b1eb1209e3779004851b197c146482580a63c5a40fc58b20b9207637d8f3c868b1c341a2481b808e40f2409c58b2091202e3219050901300dc80d480182ca3d6a2ccc5890b31048e01a81228b67162c2d941e7806e079a0f4c03703d1079601b81e4870300e41c0437f80720dfa1c1c039070502be01980ae815700cc05540ad806602b2058c033016104de0238136826b011c09a40c3808a030a062c0450189031e02280c684070124101420580920812100c0490401049e01a8126824b00d4092439980960e621cdc04b07350e5e02583968b6b162c2da47fb907a1fea39dc8470e751fe642388008fab211c3ea47b390261eca3c2c8130f091df6409877c8f1f204c3c7474990261d223e5c8130f951eee40987ba8f63209c3d84783904e1e0a3aec8270eb91d4e41387528fb71fe43ed47d38ff21f4a306c81d0c191ff640e881a8fdf20bc41647d1905e1f423dac82f0ff91eae3d587b48f9b1eac40547bf8f561f323d7c7ab0f7d1ea63f788088f4f1fbc3d447a58fde1e923c8c7ef0f211e1e3f78786802f20dc00b4793906e1eba169c83505a51dfe41a87a68e7b20d43bf46ab904a1aaa39dc81f0d550b4e3c982d280d31cf403447358e7601a2399c73500d11cae3998068802f1cac00b47ad86fa18dc36d8401014e09e40f1859c8f431e843d688510e29166e2c4859a8b3b16242ce505b80a6416a218c053086141562c890549007163c401500d88d6403280ec053203940961229024852708ac1494fd38b1a3f4a2dcc0530b713ed63858fb49eff1c2c7bf4f7d8e1a3df27b9c2291ee53d8601e8f609eaf08ec7ab421180a208421d6c05307590ec602983b08757014c1d543a980a60ea21d7c053075d3c1e0298f068e3f1c2438f45f38e1217ca0fbc03f03ed1476385851c8a371c2c28d45218e16148228cc70b0a31147e385851e817b00ec05e40bb807602ea1bbc59106ed04be01e812e825700f409540d3809a034a2e3c58f0b8d3d3e01e8f4e817f00ec05f412d807a04b2098c03d026116a62c685a88b8b163c2e245c38b1e170a2e0c58f0b8107d601f81f483f300fc0fc41fb807e07ea1c5c04107150e260208388871f01041c7438d80820e321c8c04107210cf6386833c867f1c3419f45ab8b1a16aa2d6c58d0b59401e38590069fa301447e8504581d20edc8225067813e18aa832c06902461d4439a4375875a16441ba86c8a0c71b2408d80a4a0c3188c12a82530d92417e24d849d006102963118621014a3eea82ec6570b6910c6218905b86e60eaa82cc2dd099d3cf629d8f3ca0af3a842cb8e8ca0ab0f341e98376a01b) (ReplayFast.packedGroup 6 0x3f160c390f293531b3c8e4499f8d320da24cec4e10dca46f42af4995809e01340de45358a6a26944ce899f132a26a27cec18513373e747e24995932a48144cd4fe387d6148c28e4fc5830a268c7f44f9d8d8e3f124d1c62904a6095441b499f8cca3f924cac535134a2654393899e93333e744144995932a26441aa91c0932b269c7f189a90a6a26948eb86e513461cb487189950c8226642e4900523c6212a802cfe31352268c39686e523ae3c724ccc9a30e5a26648eb8ff1225218ec4d090f912e9268e37291d71056212438990090cba268c4cb912b133217248024fe3933a14d44d286650de63f8a8e1d05d1fe126764cc91c31352480c4cd89a70dca42d44ce8543132e197438988490e5a3fc431d91c0a02b138480a52038a6a26949018723135148168eb9207133a061490252078dda3e2a902cfb9049225d41aa90f51321480e37692030e26212c424872d0dda475c90286ed23ae061438785ff0c7625d44cc8249091e3fa41678822a407475c2fe920313521bb432e89970a9648164ce8f8b892e3e2a901d1d70a9a15544ce899723e3125c29e48278b16209a25ec3150b8204cc25e51c38a6a1c8c4d2461b8e4a26a229ec70f0f123e1229ad1d70a6a267430d899b092e18bc8f891c313521bd429e52018dd213648ffc70f23f74214380453da38626a429a899d07c6265c33889a70c36266c374862f092e475c29e899f09b21c3c41f87d90fde45bc38083930b92174c2e089a28a7b0f8c4cb86710a7a3f8a8f8c70f0f12140a30dd1c31352154c8e189a90de60b7430d871e8dc716cc380839309a6131a29ad1c3135214d437189a70dce1ba44d191f1133520ce2a2871e8a6b47ec29a8833133e470c4d48549132e11544cd91ff1e7226628ffc7f30e5a475c7c74833934e14d44cf91fb1336470c4d491d709b247fc4cb867107e2423c4d1864f0ba61c044188833100a1cbc2d9855d0726113422251ff8a6a267c8fd899b09b2470c4d491d72112268c847c6f1233d4226329858b0ba6423a29ad1c3135214d48ff9089134d47fe326864f0e3e1bc44d15089a3f6266c8e189a90a6a42244cb86710be5422629a85f30c5e475c33589a30b16174c844870e8ff31fe441c5089a11221028fdd1c313521c948fd51fd90821ff433d51fba38626a43798545133e47ec22a89970ce23f8a8fdc99f23ae2664317870f10861cbc2ae84e1134d3f1629083f71f8947e624c84c6a3ef0e9c37b84c6a07f1cdc81f4fe19fc206143148fe8a3eb176438051f38c5e3e228e1d1c30dca269a8e1c6510e26212439691c2a3c71fbc8f18700a3e315148cf51ef830a0cfa8f6c20d00613cae3868f2aa3d70fac7da51e98a623dfa8f3c18522ed471e8e3859aa3cb14c482251e389c226623c6c0e1055a02ac39f878ca11b1c0484685b2a3c31bfc25351dfa2b21c528eec3951e5e21343e38426a3b71fd42ae51d98e121bd48c351d78dae26628eac2a50cf9474e32886e50bb246e438a5087909a212c3ff87ef0b361c0c0f19086949318bc524870f06a21b5c56451d18a62131a8e7c2d71e760bfc0b2812a949318bc38783590dae3f0c52451cd83e6191c13947fb8ff6205a8b8d1711095472e2ec859b238e1c0a8e4c5d90b31471e3fd882aa14b429441851c59e261c528e1c62f1fe22bbc366870ea3833f0c4ba51bf82663dea8decf210e2546ee0b384f6a1ef191c87b51b99f5219ea8dbc28b040146d61f38675223146ce337829aa363469c395441f8c1e187420c4417883e185420b51af8826101c315504781ce411c23051ad82460c8c3ce8756a357058c09542038b62080a8d4c0e7207d3d9e1c683890c8a3d9a8d3c7590269469630b86290835468e080818b024946861ed85f70b5a17e431f85f68ec71ebc3b14b3d823a0bc42528303167939ce02580471ce5467e335871e855f1cd43c882aea33b01ec27e519b826a004c10051998c1e187420d51198c9244628cbc16b09f94656042807d09153eb63178faca3270eec39b4f978df6050c7cb84cea3231be4337820f0b851af630a862904e50c66197836886230c6435e8310a31f054c07f918d896a04da3a9c0c50ea61d1a8c5c1170d91462607f8124a30f0b5436441dd83ba07e28c2c123001a02aa8c1c10f0255460604a80ba8e8b022c06280ad0e7e1d128bfc2e1006145f6349848aa2f71b1435c8316a2f3025c07b80baa2ef0fc42a58520a2eb08c40fc4fad9f5a1c3a8b9c23303ed3c360208f0ca2e31fbc381516f8dd2136425b516d8bfa1c528b5c73b10513a4e06d80d91d2545a604780c49c47039c06e8e22a2cf1be42e351658786378a3d4c1d50409179e39a87a90bcd458e74b91619dbe156c76d46dda2c22db436e8c72a2c31b443698b42a2bf417c265515d8dd63f6c7df8812a2b71b1c2654f3d87923cf28acc7ef1095455e0ea81e4a2ab09a40fb51539a4645461798d88a29f1c3416e8f34a29b059c098514ba242143c78c5149891e12a28a3c0f3017d4516336820d0b8d450e09191418ea21d6a89fc0eb017d44f632f8714a26313548988feca277262c1aa89bca27313542af51378c6e1672127c24f1fd144d61f0840089db3ffc3f184eca267083c18d51318abe1f543f84719909e210c38c512f971a113c5be512d80f604aa895c66d0dee0e9c2e050a789221b9485351298c6a))) (q (q (ReplayFast.packedGroup 6 0x284315534f85b200c29a6c43901e212121fec66707ce1904315415d8c720f841fe40f982ba03e2862c70d21894d2e1ef83fca693138438286a5094d4d1e7d5867ea68b0b5417f534387960eaa8cec7430eb203140068134854301fc8ce42998542187c14c53418a82154c60e532fa65e10521c6c5910b1a020c1c6533f8932151428c533d86523dea99dc6770e514ce61b3869aa66f03cc99ac09501714cce37784d721114cc63888728a65f192405c8416a65b198c2e0532b8a3e068c28c518b9e263cba7bac5471ee92d7e07f8b5ea313051c8c447e39ffe1f8c2774f67a1360db47b341198232462a994c08b01ae02b2993c1d504014c961e68086a5d3023c97453238066039c0a4804723614c86025903e8a4f143c293527981ee49e2970c18b038d4b1617892c484f70f6c970427184e2185c13d4137826e49163b1839aa31f12941b5918f248a0e0a970c16b25c1478e8f181cca63f143c294531d83224c2a98dc3d507194c661e783aca62f07d490481f8a62b104405d401b8046006c1e880f8a62703cc05d4f8182463e040e2531181e602e2987c36d07920e22986c40d09094c2e04680aca6131bcc2a792dca60f0edc1cb5037829240dc09b53058476021a8a0c79d0ec12d7e0a3914116bd4c0e04580d701894c063b681cca5ff024c07580baa5fb0f5c2c084fca5f7025441652c3821e4b0a8c9c04b23254be600d8023010d4bde00c8021010d0446088812a85eb0be417a86c8a30b1cfc8c252f580f601fc27f52f3808e4002978c36f0715424e025836b21254bbe11d85f6a34719b42e14099829e468a04bc097013218aa976c3d702c2130427b51c984524722975c76f03894ba621280c4a53b00d494e52e7939e0d2c4dc52e586d616c41cc52e381d602e2970c03b01e6021a96fc3b506d60e5c1bf87930f714b76338871ea5b7152c28c52d98876110431552d782020bc409140af84be02ba96ac02f07460842969c081010616ec2fc52d184320c8a967c3cf0b76416a966c73525971e7419142058f0e0812964c02f00560e34041812ca58f01fc03e838d005e07e23efc149020e40dc09a4125824a1f7c27552c5843e0c8a961c16702554b0610a81d503d145068a0812480071eec7ff8003072d475e07291d6851f027414780d2a57f0a44108802701a54af604780c2a5770bec9124dfb8332063c6fd52b98336063c66752b78c4616342c992a9017601f407a81f904e536f625a8d3a9b7736f42ad8dbaa56b063c95852b381363eea958cd4f0ab6352a957c18f1aad4aa631192a8a55b156c6d8527fa4fe35ec1798d14a557036468052a984f245d413b52a78cf235a2952cd0f02a635b2631c5d318c549de17781510245300e0a38b5f81fe04d25aec5cb18052d6e2c6858f16b62d7c2e98b5ca09749dc6e583bd1bc535de6bb904b1b114a8e1799156a5431a542f8529f82ae053c68e529d9ffe1d54092524da49a071294dc19b19b14a6601f803b04f14a2631186c50b1a164c358827704e6485c9445297804a04aa93ecfff0dfe49f294ac18f1a894a4e04680aaa523063c6a451758b1a164c8ba528f82ce13fa946c12b06014a2e9428300a5130c040fc52878d721b14942c3152507056c086812aa50306a415152518b1a163c37f925096d32da45b2527f85de0bb4688527d8f360c9293dc2b50096359293cc40f017535de110821b1aed49de1e283c11b8549d60cc818f1a19049e0938732a4e7037c0738ce0a30b1d448c241278ea2049a4f2c9e50b9a278a938c411071d311e6238c4ca4cb0664932526f804201ac05d526da452355a17bc2f7243549ae6f1855b1bd949a6194921aa4cf024c06952658336332a157c679055d362e6c58da9042e366a6c5c2250436362a25fc3cd097d498e6f0855b1bd5498668e855b1a35497e0b683cd09fd49766b1818b1a8d2f6e5ed837d1829496e1428d08a3a718b48e952298b1a163c9145259833e0c5292bc1630261495663385cb18d52f965f58be70b9a2f9291dc10f025d48a6914923b24a7174c2ec8a32a4a32d945af8b698b962da2927c743018549368d3876aa43716342c9921a995f36cc37f8de6995b32bc65685d9196132be2e685d3195d492e01280baa493165c6b15247829204da922c7b30ebd490e07282b4a483012c0238d2ea47f281c2e68a04988f16342c78c490b9a311a91ec6b90d86163c2c884cd099610cc1d5523b8b1a163c91cca3b0b9a28d291bc0cb089148d66b792339bba156c6f352318b1a164c11a81f8a45f16342c8838c897f163c2c884bf07590abe14282ae90d7219c4358086881310241e8838aa06b1ae43629034a42f00f490b522d8d721b1418a522b9b12348c1788db4a45316342c79227946e29042e58a3ca44b0594098423d841208f2911c58d0b1e26f44dd85cb1371488667281971a3d475e39b91d6a43f03dc242521d830605fc7dd521b846607e290ccdd31bd612d469b5217821e02547dd521581f6122a909c6710aaa17ca908c6510dca1c5287bc6df21ed3fe61e78ff88e731ce4275520f8e6a1e747b1520d8c1e185c14f520b860e4724904c6470b4d3fe61178ff8a40b0db41c6520387e211228f1c76d0ea2048a8ebc76f039547260ec81f4a38303d405c516f892e45ba8dec2dd0df20c52894c2e304a60cf287cc5ad046a169a802c64904f1) (ReplayFast.packedGroup 6 0x6ec0db809b01a53e1e3348f86a89f2ec48538bc0a6ef19a49bb544d87a613fa24dc4cb0992126c1d5544b8e1219cc7aa506ba0d6413aa24c54d0be54e162359384a88f17a434d544589ae1ba47fd54439762413c5c3534198ea413c9a051bf8fde1f6426b91bea7db127c25093ed0c5546fe8df93a4a777190423593baa37f0c748df84b8a68315549a0544188d650fe1f38418a86f04cca1b543d8aa617caa1dd00b177150e60fe93fea86f0c747bd514381fe051c8a154358aaa4b72a14c4d72851381e0ce8e06a867484c61a54318cd617028b5c6e922d63c5aa17c6f30ce650b62a9871ea05f1b443e887ef0e0e1c142e486a5205e169a80dc491203550ae0a1855303754f0e24793c2a8530e5425b5427891e4402a12c3eb083512760a0849d023547867af837d23c1508e37c8312a24b162c892542189ae3c5ca0fd411094d1bf63e886d70b123d7c1be88230dfa129aa0ec6b905ba3ee40c0903b02fa3eeaa0dc09701794f1e41c8fbd2762124441f87d110821f049e39134a21718fc88554198f12402a9f0c6210d914f4e0c293e085b7148c9e942d985b20b6a234c53f08d1505e33685c0a82b11342c3541386fa4d2aa08c5c906f2169a9d6c3c508c111a623493aca81f0f7c306540d8cc21832a05c1730a15128e38084a3135150260c584a8a80f17248c845c780a2014c2e348d78c5209d23c2d3fd11ad080610087850ebd4ed632793b4a80b02141084fe5830a3f92a01c1fd0b6d50060ec8210a7ff193c2e986e70b694ff632385aa9d574ff42be85791d554ff677e85851d614fee81c81c6a21b2f0c8868b16a7f304040915143a28604d29fbcbc321ee2c5a9fac035007212b23d8c7c90f620e029f9c5d30dce1c0a9f8c6450b554fbe5638acb22562b4a7f2c2dd1fc94fb6128824d00614fae228934aa7d30fc439853e78dce16ca9f2c58b0cb2183241ac83505f94f8e24c86c8a7c314dc7f14fe78a763f9a9c3c02f070e4e1a78bc6d11e2d4e9636893a4a1ff123c87f53df8ca64f429eec37d13514f6e04a8188a7b3083c18945fba32217ec7844f178dd23c5a9ebc0e7206d4f5629b83f4a7a714dc7f183f51e914f46228867aa79f194c2ec862d06fa11444d487fb8ff619ea9e6c57f0b0a3ab29e5d23b27934a0c0db53c7832212b29e2c1fd063a0c4a9e1c4d709514f0630a862904f14ece1f393b287130dc41c453bf807e00ec13853bd8ce617ca880c6e922010e2686790f707aa0e229ddc3e70835003e320800e8c7b18f430653b982ca460a9dbc24905ae3fa2285c4910a153fde3298ff6a76b174c33e53b388d211222d4c6df0b513f967f4861f1fc94ec624893b0a39718b48e553b187c214229d7c09701754eb61f38730a75703d405f53a986de0e3a794c6550cf916a632285a71e5216a29d3c09723814e9637484d70e094e8e02983a500614e8616e8f9b20b24e7e1168210a73b19cc7f2539b81ee4cd28d9c20f236544ce37c9132a733174c65d53978146025420d5395892214229c9c27725fe44729c8c04f009a06ea87cd0f90bf2169a7e9cfd304214e3e1088310a71b3c9430f85f2a6671b44999538b830a14dc4cd53898a7e03440dc4f2983de3ca29c3c5ad21f207d2398c6750e614e161f38641201a4b8c20d4fcb9f66125c7e5528d812a02f28e7c2d7239e043c79d91730601473e16b91cf03ee0204119928c8bf708ec1e785faa16f091c85b538394162fac0548a909f8f18d436a859a85b71b1c16d8fc70a414e0628d851d09424dfe1fb803087eb127c1fa8518a1af0fac7d3447f87c2435c805447988fe11e29bec6670a6611229bdcb9d141205cc6295379893220729bbc2450c8618aa9aecf0923220f3c1d451e589324792631c5d918c54bce0a492f2a0c31c348304f6787923d9a849c3b521254a2630892888007012c00151ad82a246b2844c6ef211141ee374907a86eb014c1ba5345878e4d72865c6d7219540de0839036a31f0ee48c75323820e4c8a970c14925c14ade30892b6a3bb19748ee51a18476468280dc6db2035072601a81c8906b08a441a40f9809e03e297ec32926894b5e0a892d6a5d3037497440af81c202ba972c3c125c946360a6918ca547085495152bf81de4afa3a2c0d70e89080e10d8202a1031b9c840519f8de2467a976c16b25f94b6e2b492eca5530fc496d5157842a455a4d4c62d1351493e30892a8904f196441351458df245128aac23122a93a4e06e8e929c4703a471150738dd641ca53bc62f14ed44563179114903f1bac40f481b828e206a409c6eb1025200601e88008f17493c3c549938a6a264a971c09325c54dd60b19182a40b0f24902526781d6499a9b9c3d3245d433e36f90cea1370f2484d4431879610c22dcc3c90b713dce01f8f72a6e319d406882a2901f162c4078fdaa69f0b6c9a7412582a604929b7c1fd0625447e15c911e967718d462c863b151a3f0c5cb936d06962cea9b6c2d5065241d28cfc553233d4dae1ed84fea04f08dc8135369846207d295dc16525754d9e1e180e90e554d9607b80bea5774aec0885363808e053439b536183ea442c0fb50678436165c0ea81e6851f03bc069828f20cd4d7e2a884c8a3db01448f6535d844e056439b535b8c861a6a9acc0f526694d5e39f9328a6ab03dc2079180a6a7183c30f8272a6a303c406940a18146)) (q (ReplayFast.packedGroup 6 0xdb41c554938cce111aa48c52f28dd523e22a867ea91b194433d463d8cba18f27aac70b0b1e19bc7aa54478cc6511aa45c6390c6a278aa44d0ab0ab9521e226855ca90b2beca3e8c28a227199c88954838b924d6aa07c639281d52062a891f6a3eb1b3c8fa547f81ca40024cec65d13394e4e12293928c6f1b3c31b859a94b751fc52d8349131551fe1a3834d137951f606882b70cea4472a3dc4d90ab951e62e98826a8bf025c417544f874e1342a21c26504d618aa9b3c67d0cf64d9c38045eb8bd61bdc331839f0b815056380867b09a65052a10c6451f825084018543b872612ea409c5d3102550861c38414a57f1b4495f43398672140aa0bc4910c09504608e82fca38b1de40f250e983e6433c208827090471c6c8054605904617fc30291c50e1d17162e485c4894718bc368870f21d2210441f87ff0fde128a9e1c6d12785404e3399012a81b01ec166438588f60e1420a50e98b1243a4805540b809e01340d951cd856e4732983c7b7260d42861ef867b2142109a09dc13b26d542f685e882aa72b090c40651cd848a4732251c6d10bb2128a8b6d23b025e0b9419f463d87be18f283bc6d120ed208e4108823109220fc8b6538d8a9a3e729bfd05f274613349b585c0962b050c37d86b30d6a2c52244d01109123eca9a0c6511f6545ae368848f22d54cfe37c9416a57f123ca10520f812a4c4a893c7ef0fa21b4425794110e01442e3288ef38dca1c4a658c35d242131d682f84cc97730df47794b478cc61be464144ab89ae123c36887d10fde12aca088f16965b12648a74b1597623e6a532c7cb0f35268e314829e930b3dcc18848f585aa0ca4189481f9066187499f480d8cc20f7c406439987c65032170c61f04ed0b4665886d105a20b841cc91bf103e123c26b89851f6e06141248c75107e20e43e88f1309523cbc0908b2d11e623d42a589a2930b26dc7e183551309207e5a38a1087330e64304c60916290e6690782d1224e273453282e709ae123c37286d1108220fc41c88050fa21f643f78f13094e12a49d28f171e5e0de41e081510b92089c19187950f6e1d6460184bb06d64b941cc93ff103e2ef48858bb8a24f483c168912705ce135c24786e50da220fc3e887d90fde4e9478b82270952054419187950eb2300c25c45a78c7e169a532c35914c9449e1a7900b06a2449c514520f85c22e941a88a10a2db45b438751bfa1760b7441a832921de3df435686f922520cfc8e7861706023f4c941831094cb2994a1d5127a6da2612532d36d14c9440632f8712a1fb1b4427283210e090b861708cb0a1a70fd49bf851885c33e342a394730286517c029925f079a0c4416f82e109fe020403a8f47039e06dc0c1917f27460e8495f836898eb1c3c31d8a5906ae261240fc5cd103d28c641a86ad21a50b461688c7514622f0263ac2d118e9379632182769903123c3ec87ef220232049d24cb199620b446f28491217e28c280fc6570b6d28c65188aaf9f860d645574de5943a3f0c1ac8aa099630b44a278cb10dca42d4a054cb185a2513c63ac3511461140e7e4872d203e4e52168c2d1271a15342814b4786ae2d1a5accfa1225208425a8c98506aa26da41acfc305ba0ca499e8313250620d2281c2d118ea14a49c68c971f861c8c27a86d124262d64317870f107e20e47de93410a06123c26b86e916a237941754c978dea4cf478c81ad27193206099912698eb0b442a9938c96b32d641aa8aaa85a30b4463a8b15962a0d5c4e64c7585a218225d8c4cb24be1342304c351069626da168c6f505a21b443048bb1174a123c3748723196246fc41f4bb18e460d445d84c318446483a5d8c6f528c628b44f98a11266628ac335944885a31c8c3688cb1107e20e43e88fbd21fa0b445d88b15139a124409084a909ae2e94984944285a343f436886f50e4632c441c8fbd107e325c168866b190631d45088c2f82e61412168c6f50e4643f464b86d1196220e47de8841100a20fca3c921309221fbc36882d1186230bc0fe8c81224a0c741678312a8170d4450e4c97a6121b44658947b10710b463688c97092230bc9ff912505a22d62617ca2b281630baa3dd47b28f143f636886f50e4632c416a8329267a1824189813303fa43f2658c70f196218bc5de50fd907e20e47de90fd0cd6423c6419340a1fb20fc3ec8841100a43f464b4cb18e1e18bc1a88a2c99071ba426b848f0fb21fbc25b90a11e2d140e24886d10a0530c66188c8319620f8c1ca907aa367091415b91b2a8f751ec1a58b2ca8f73ef48275445907e402a304c6f502864cf2281d341209e140c26b86e9165a18241754c818da24e949f98c80a1fb43f49ff9445190143f66588c830dce43f2a3ccbb106962d42a3bc22b257d51d611582cc993344543874c9799324ffc64b54738df612640a18547099545fe16f917e8b3b18dc2ce54718de61b22a37c3f10a9614727bfc5471efd51b63e8883f20dd51ae2978f26a8d34a0c2665467807e00f418254658ce620caa31c54925b920ce3798832a8c319942f9459d863a0df436887b50fa216747af81e30dfe0bf408e84aea8bf12642a386fb02863e6c7c6925f0995418637b9060a78f0df49e3545d848a190c15c9392a8b7199c235869aa8b31d0c06353eda00e4fb428f54579e264842a2ac229042147168e28838a8a71c2c3348f54a8a3) (ReplayFast.packedGroup 6 0x3d8c407879b0846000a1f2d1bf0dbe0f945718bb287cb1b2c36f8473012246fc30283e512ce1c9c4b282d087cb196c373858b092218bc2e987f9179e1c3c7d690bd009207fc2728841107e09fc40287fd073218343e887ef0b6619ec1f293f5260e4d9a4b3ccbd12ce2f12581c035007212ba57fc62f0ff2174c7ee82831f59192e3258bc295c70d4450f496786ba2bfa302c49119762f0c372865f06ba181419cc3390e29259617386e7216a259c4b28ae2896f0d4437389e323ca41145098533091e135c25b839513e92bfe37394171fb60ce619c88488123024439282d095c71b9c270907d20e21fcc41590190bae1754409c55f0aba055407392cc8123204c04886df0e4632da409c47309c21b7c365862f0caa2f3c7f8884110860ca43fe872f0abe06fc7f5867f08aa50ca048c4e10d9602444098bcf15c6181a409c4e10dbe204c571c6df0d961c8c85d90c31931024627086df0d9602445718bcf10261b7c35a8723067e061464f4ae392ba256c303938d1939257e7be861f0e3d204e3918bc48123138417386cb20e21fcc83480e701211ec6248883f10721f447de84a71f0a3c541de846307ca1ec2048c491102620fc41c87d11f7a12a4282814f03160242409c491220a40843f487d1095206640a781c506b61e943b94177a10a4252048c491107e20e43e88fbd0952141478a8101024602440bb874e88e7257c168872508e6257c16886df0d961ab465d88f503fa1c9c3fc8cbc8e6319047c3447395c611cc39890ef0c0d1cc636f864b86a228ca239c95f05a2192c23946758e4e2f12325c6e50dbe1b2c35a86ad11ea0ca47cd81fd0ff21c9c643848f09ae3cbc5da884a88e7257c16886df0d961ab423988f503fa1fe43938c3688e7257c1688ae30a7e11a436586df15c6257c16890a715fe192c12284730dbe1b2c35680d11e964df41c98c991082201480f81fd11e911ce5fa90950e623d2c4208473072620144098c9e8c971b2c36f90a715fe19d435886af0c561b7c58193e928fa192a581d4850e62192e239864a95ff19d431483f101a24dc414f81fd057e1fe464f4ae392be0b4436f86b315fe1b9485a900915f6212c42487d90e5a425456e904523ca14cc57a8ae3091e50a24afc6df12be30d457f8b030dbe1b2c80488490e5a44145268fc318cb2b441a889a0986b257c36f8c3518ca43bc5e4cbc906a228e2632c6cb09c22f3c36f90ef18ca2f1465bc351146931961948ad3057e446a631c669057e1a6a61ac6df19762b4c0df86e5065230d455c82bf06d130d63658c318c5e1c3c408c8391e2620424afc4e10dbe1b2c356895f15fe4ef4391933d196e04cc317870f107e210c3ec872f284e157464284550a9e30d25e7c6e70c5e174c8ff495f8dbe1b2c35a86ad06521c8c18981fd0ff22c0436f87230d961ad43568329062607f43fc895f12c21b9c27082e7179e1fcc415855f0aba4064382815501ce17542eb92cc979f1b2c358872d20e2425464c8c9f28962ff23fcc62f27fe1fe43874bcd878a4b325e5c3291f352eee906869a976b1b2c35687d90fde12e4a1b870492230f8c4884ba98dca45c48854b9b81d230c25c5cc6518de17346344b7b98c64952569c6d709c21b94857451987e2152428c4a69858a37924e8c3d92609244632e8fca921f113c79c460793a22eec8cd8ba90c0e13545cd460793a22eec5bd8bcf23362ea43768911121e2f2c2ae855f089a039c30388291072402c5e686cd220a1c043828a690b920f14113815527ee0d5c800460796f62f3c8cd8ba90dda3ef47898f2f0e262e2c303865f201e2b4c9f48bb4979742ac3668bcc96f72f3436689d11776466c5d484d924261c8c5c58bcb162f1154317855d10761c3a4e8c9d10e4a2f3a4e8c9d1221a2dec5cd9095107e1f448cd8ba9162e2f0c1be90cb09ae2f3258bd19b1752536c58b812127862f32a6dd36d06b229a2a6cc139065a0c52886c9d11736466c5d486ed179a44343938bcaa21b135c36b848f0c5e1c3c41f87d10fde12a42538f1723ea04841bc85c92219535e29b9044a9ab1cb480554d38aee51caa68c6652879533e2948414a99b1c6c84a519b8df6050c99e8b1706ae2742015c0270056062285ec6d10c5e42f478b47838eba1e0c8cd54cb8116030aa64c6c9023214440c454c787a6010402680ef204d4b8606c92e120724af2852d0810b9a4292a62c3e708d61052a61c0e72059530603d812ca97f1a1404b54bd89b24262a5dc84120dd52e607a8416a96f125c7c254479f8e0fa6821900a870b0fa41c24f878e1a3e1a9e6c57927994e1e3229386801f1c2c007537d88e64df289bc63f288d1b6e36d9136a03f1bac80f54418c825102a0ec62328393d7e36d8f5ea7d3152c9f451b1809246c259ec31d1679421e367908685d71b4c17554b58b9217342e08cc2a967514407781baa8631bc4a1854b188d61112a57c58f0cc61a6c04b82c5238152b67e4900e8977012c02384baa57f1f443f792bea933526480554ab8bb25272a54c37d293d529e1be88410f82527aa52c2c50d36487c13b448580f61212a4cc5cd2931528e298849907e23c9c8fb85752165528694680bd07ee3ed27a5c0d11e95527e227934aa93b194c22a867aa937176451c5499a10a4062a4bc70f20de18bc604541fa83e40627fbc6311fed513e37b944ea92b)))) (q (q (q (ReplayFast.packedGroup 6 0x75a5e4c3a7289e42cc8a2814107dd2f162a691069767090c1cc4b998e46075a256c49106fa12b24b3c6b30d5a14ec26841d78d5a075c4b38835173d259e0eb896695f71564394471f8a5e4aa20ebc1d7173117961ae8af683af2bec2f2871f03ae19440018a7918f61bb4583c8230e2529e635a8bca8bcb1c7c0eb80030bca1ec45838bc506a20d645d990bb14f2479454e4bc5943247944f447b18c5a0df43d8909497672eb48f28b7e960f179400188231e5d179632885e5100f212439685fa8bcb000c36587130d4a1bb42f28c2523ca2f741be9095107e1f4425384d328e517962f294a314320d445bc45e5a0121ad45e58c8c83af075c2f28c3e83af2e6457d8ca70e3e000c17386b303ad17965cc85fb10723c4c38f900919822bec65394a319221bb4583871283af197431a858929ae301c520837d07be425442088390ffe1f04a078f130db63d7c9a584012012075c11083c50bca02a48e2880697334cc438f4afb8e3e2bec9984b018dda42d257dcb0716022bec38f8bb3173246fc5cf85e30c0d2ece5bc86ed216a46fc5cf4b998cda1b7c35986ad0a7247dc1d384f1212d2de68df8bac960f1c7c32b86510cbe330425b8b069603259c001871f201620e47898fb30006402c41c8fbd0d6a30bc5e58a1895f71c7c00186351e621c7c00186b5187e194480588391e263ecc5e58c2495eb3e4c8274a4d8d5a518a4b3c351141525961a88a40907711547f8883b1e711ec67d893ea8a331acc29785188bf7402c00143e58dbe17ec1f247898b120e64420900a8e3f000c36f86cb0d5a18d43c487b1286a1c944b3871f18de305c62f900b0a7a210424b87fd189a52748cf8b7a8e3f000c35694350e4a259c4b286350d96124438f853d187d1c7e24886ad0e4a50d4001863505ce1b2c8058841107e20e442187ff0ffa1f447de872f149a30cc38f85530a0a309426a907f1e7212a4a0480e715c7040456ec14f1f011c7e00186cb0d5a1c7c847860f0c3a193461d85cb0b3229d633d8379089a533a526c003092218d4365853c92cf18d462a8c9b194e30b47f884550ca6210442187fd0e5e19ec2e58ca3233e3ce463d49658d5a1c94a1a80030c6a14944b28c5519362fe461694a71fe1259635694350e4a120c365896518de2fac60b84511dfa41442a98c4c92cb000ca0c8f0b209e2f723d8c789195631cc001900b237e2f5441c8fbd0f612366336820d0892111406790d48f6330bc522479f86a229123c4c78918e6331c00186350d961acc35687290a6e4114605949706fa21043ff87c11ebe4fac2e58c43198a4aa48bb866d0af2480c0d5933c8f131acc35694350a9a423c38f87250c3e18743268f7d0a421e24520835117a11e26001900b10821ff431a86ad0f121ec43cf880f86a228ba3d8c35113f51e7e22a867f054a0ca499e819f06d11e263038b8f177e172ca4e400380061b7c3568835178e0d4451b45e38dd642d2001c0030dbe178c4078b988bc7000c36f85e28b6b20fc3f78841100a1b9c36586b50d5a16d49e287028bc70d4450242a98cd2003a001c2a90dca000c19cc62f10223fc2001c5e305521b9419c82d1216a000c36f86cb0d621e7c33187b1212a44143c48afb15ba293486b8c648f631b2c15486e506720b44270883f0fde1c1480c87d11606210c39785e30dbe0b9c3d888d90f9b089c270855d078a204a3d8c2a90dca0ce4168883f0fde40642e4919100051e7e37290b51602327c3cf883f0fde501c80c479fa12a32647aa8bfc8bc70aa432f833905a2138437280030b5e0b9c3658ad30e2642ac42588490aba1fbc39690190e0a3fc411383c502aa18bc2f183230f9a1e7a19cc7b1067220fc3ec87890dbe1ad43568329267a3e6c099942715e91ec619c88391e260aa437291008ceb0fc429043398672425436f867514ea0d644f146758dbe0aa437290b50cea1acca6b467595460d6450f43398f120aa437286df0d961ec485d833906a21c3c31786748673273c4d08a1f0cbe0d7419c94168f6346fc3d8480f8d5a20d23d8d0950dbe1acca6b8b7906a2278a3c4c003096f0ca41f242a9896e0b4439282a88e2b1b2c356908b19061804302c83f0e1d12de00182a90cd61b7c35684b70c0a1c542a4854f18ee320c41f87231fe218bc64f47158c0a12dc2708003055219ac36f86ad0a9a30a42a98c7719061fd42ae84550e46327a325c62f1fe11816154908f0005155620c852e827744aca40813b289d12de1548003211e1b7c00182a90cd61ab42aa8553096e3fc4300862f21161c8c64344b7a02a138483887f30aba039c86686cb0d5a20fc3d88c8308aa307a239d3b10f1242521f2c6b50d5a4f62154c6df237e2f22048cbb5107d000e36f91bf0c9646fc04886df00061c9c1688bc92012138437382e70d962134425884f100a1f443f7872f20321c142eb85d503fe2c0c40941ff8096012480f400381221ca41f291bf08e61b7c36586ad03fe000c1548cbc80071b7c36586ad00060d745e282a991ea07f43fc41ff812211cc32d86e7237e1b7c36586ad106220ac41488050e5a3c4c0ff871506ba1c3c3178bc483ff32f4a1c88f48007196c37386df05ce1b2c3598715109621243ec872d212a000c25b8bc48007196c3738715109a1ff4402862f0ba64ffc9f9870122ba19f433d8f1703fe138c272827f0552) (ReplayFast.packedGroup 6 0x1c7a24ac47d089a000c31a801503ae12546308c4f09b2417480546db800618d40eb849585a20be48e14401a95e10621c8c64108d652bca2040a78ab20f7c001837d07f218d40eb82e70d96402c9e784e9108220fc3ff87c10fa23d7c36d90770802504c2e481e301c60e4405384d30aee160c25384af20ae12540cb814f23c5029e1ef8015103a14c4001837d0802029c3e69003100d20763938c92900f005435986ad0e4e324c55e84cb04e24a0c1b182fc8723005436f86b3240a4ea41c7839120aa1ab45178c93265a323a007cf6d001d1f4e0eb80918006123c37484d70122402a3e6c72714851eb6941933c8e2f005438a91bf17020d444f5471580061b2c31a87150cd650f4909944917be2f5c8f88be08e2b000c31a866b03ae1b2c38b943d242641ac38a8bd88e2f1ab400181d70e4a0b4417c8bf9107e1f64421872f0cd64cf48478133284e157438b943d17d91dfe2708bf9107e1f4458188430e5e1fbc42087ff0c6a40642cc8fc70e0e1a941bd821f0952204c00391ac8e2f15142a48bd908aa1c8c5f845358bb219541538fac8a4b2e6c33e44e989ae139e1be90950fa6432a25bc5cd211911a6273832288074f74821909485eb04cca1d40658bb24f4202dc6670889005635982f5002a535c23481d70dca000c365900b1e3e20e4789910b0e261c9c629853521de4dec7c1401583ae1b9400180150cba2c1a00ac7112676000c80581d70dca20e478987130cbe1c5c421872f107e1fbc42087ff08d20bd41fc800305ce1b2c359805b0962005462e8ae91822100c2924015802a440a02dc1d70dca1c4c32f900908d21ad45e584b6802b139c00a806500ae016c274881289cf177410f8fc6802b18d419187950f2e1e6c3bf87790f261f2c1af87ad0e023f1c2cc84e706fe00541a781e48f5b176c37f855d0abe039c231446983ae000c31a82f507f21b9417386cb100e442c389865d08d20b4417c8ff115a620fc855855d0fde039c382870102aa176c2ee832314ca118a234c2f503ae1b9440387130cbe197485a8003288a1acca6b81d70fde1eb42328c1b08d22bca3cfd2cb0ec11c7e1f58f491f69119636586b50d663e6c18e870505f7134c40e82f885eb0bd439386b517960bec17a81d70dca000c3658465201620fc41c87ef1e264024389864d0cba197c292871f096f312425b8ae48e3f1b94855920709b22b9c607855d0e020afc068844d0b922eea292cc511f163112232c00305f61acc38f882308c912ee8718bd688cb075c37290090e26197432f8c13096e2b8217dc2f50cee075c37280030dbe0b9c36586b30d5a0b4417c8bf916f22b4c420883f107242ac3ff87d10fb21fbc789855d16064064382871301ce176c2ee81550cba29e427a82fb0e3e119424784bb23c240b2232c6e50e26197449687cc85f71b941688bf910723c4c389864d107e1fbc80c85c9216a0be429282fb190617045f6920517710bee3729019216a255c3e642f58e220bd439442f989c20b4217ac1d305ea0be40eb879f00050be60eb86e500060be45f48c531f4a3f3423f8713182a05c49c4853485f3075c00186350dca1b2c3568b79216a32845fb900b06fa210441f88390ffe3c4c2cc87130b92193432e8c83185644ac63c42f58a6e1acc0eb86e500061b7c31a82f5089a15e495493d5071e2e6488586510bb246e217ac6b30dbe000c0eb82f90c6a14dc0e985590dca1b2c8058841107e20e43ff87ef1e26442c389865d0cbe2ed417a859917b64fa429a8f5f15bd0bd62ac81d70006176c2ee86ff05ea3aac772815705f60d8c72a8edd006a066444b91d685eb075c37f80030bba176c36f86b30d621abc35684651d3a0bec17a83631c923a3c74c803502a6165c4288ea3240a3a9a232c15701ce11925daceaf1df61c1438080e702aa176c23242f98a6e1b94269857705f24aa49ea838f1733402c77a883915da2f6a5bcc82320112bb67898f2c945f1acc35691d089cb138c2728b9a8f5b075c26b848f17691e7e411910a8a6b194432f8aec880b43bc29a42f98dca442c8ac91f483af075c1a882f88807034438f854b20190be68df8403173d04ee2a8813a83af282c0eb8403145e000c31a82f91fe220e4789883f0fb21ad43568bcb267a10142f2c6ed1431101609987171fda1792201ca2f000618d417c8ff1107e1f6435a86ad17964cf45bc81330dda3fb20ebd1bf13aa0d3c0eb8669000618d45058ff110821f043ff86b10d5e0afc4c6864326ee09141ee86bd04ee1eb40f189e91f8e1014a4142f98f3e2e640018635145e31cc60388410f82100c62194a918162f7455f88391f7a413c65581d70c860b1485b86b128a6198c9a982f903e2084435a86ad06251e7e5cc80030c6a28bc6398c0710821f042018c432952302c5ee8abf10723ef48278cab148a1ac486b835117a9100e0eb8b9917ba2afc358866708063f5c3cf8bd48807075c3338c0710821f043ff8b9917ba2afc63980030c6a302c1be86db1ebe078c2e482c526b6202c22680a70805301e5cc8c7300062fe631a8ff097eb13548a44bdd97320d6452248358d5a1b7c32086b10d5e0ff423583e717ba199c47a8835240a3fe4a2093a70d3520d635688f503be111c04e883504ad2f7633382bf0d3623d47fc8295088d28be5ee8a2f06a246fc5df4aad955a0d645174bdd8e4e)) (q (ReplayFast.packedGroup 6 0x314a09dc7230029029e00a86ad286a075c09d80030bb218d480588410ffa52743659201002a029ca178c0c8277139c8df8b970276090e1a78a8c8277000c0eb85d9201621043ff8fc703c604ec2738015014e19cc36586b10d5e46d488c8c110ca63eb415286bc8277139c5f181d7000618d400a86ad201621043fe8065286a3042053c1d709ce000c31a91bf0b121b2c25d850b014e31445cb8c1115d2090c32a813b17c6402c1f08fce82770f9c32a85d90c6a402c29a8841151a1ffc3fe864914ea26a2053c6cb0006075c8df84e70a16176431a8015014e2e0c90093091725029e365800303ae46fc273850b0bb218d400a86b3014e402c420883f0ffe20143fe87ef135212b409d867b08b62b6c38a8be725be1002053c0a70d96000c0eb91bf09ce12ec28585d90c6a162435986490a52402c420883f0ffe1ff43f789a9095a0de409d867b089a10541ee83e70c1a090c57040a78006402c365800303ae46fc273850b0bb20054356883f0fde12b42cc8ae1014e4b722ccc53514f64c24544413b8c9e19545758ae102762b92285c5d90c6a142c2a4c519172d12ee0eb80030bb2139c31a8599097617ec42087fd293a14661a88a028a17142ca4e44bb83ae000c2ec84e70c6a15241fc851918222b8425d845b0caa47f228cc4e70a3200522ced00b03c621043ff8fc68a93139c2ce85491821167652680148a93166400a859d0a920d444f6459d83ae000c2ec80150d961ab48058841107e1ffc40287ef135212b496f92dd211e2b842008c128b33075c00185d909ce18d48df80150d5a2e5c285949d28c62e0a285d4d5102d13a61a88a0089cf1c9400a44b78dd20e5432c84b6814f2b942a78ae0802b029c00a8a0d06a20d645d08fc3152512b63748f5a80cb194c032447f8e5a41ba234c3cf07551006373865b0b650fa6321911e87cb1b9ca4c439183b6095a11fc63520d5057637386e2821718d41f48598814f000c053863503ae042c7f888410ffe3f1c0f186cb05f220fc3f78707063a1f4438086a5282212a2085c727000618d408580a7002a075c3658a79192617ec420883f0ffe1ff43f7859b03c6057417c823f15f20f9464782fd8c9e16d211fc6350caa19f4152832903a60da20aec0151926029c0eb86cb0d5a1c1c380831d0dce323c1f28af90caa19f4152933d027a0da48d582fc8217075c0538f1710521f54356933d0266509a053c1d70006176400a810b072230242e68cc318e2433465486350b924254274884119261f048958c412952029c168410b802a1b2c00181d7047e0e44085871708fe1b2c00181d7002a08fc1c8810b0e2e43342c4863507c2402c420815d0d6a05c438f8ba102e628320aec00307221b2c0eb8015047e042c38b900b10723ef486683e10b923064895900f189d042e2ee85cd0bb60b9c602897112de31b41be84910c6a42542398841107e4f1c3ff87c10fa21bf40ae9135095a129c08580e302a6419211fc391000618d40eb85cd002a08fc6028ca518da1c9c65982f91fe2139c4208c8f0f8252a4a358c3c847f1c9c35685c907221c5c40180030c6a00540eb86df0802318487188410f8211a460c844f293e165c11f86430d1a3dcc2978ec088d3075c1c88717002a318487188430e5e20fc3f78949128a000c2ee85db0b920b9c365912b189e1ba426c88130e0908fe0eb83910e2e005487188430e5e20e436f86ad0cc617242e092051006000c31a85890a5e283411f8a931ee602a42348e170b2e3842234c6b10d5e506a11fcc610cc60b149ad844d0796157426c8c4f22563064a52823f048a2034578440187221c5c0eb80030c6a0b447f8883f0d961fbc1be87d10b3a4d221c8c401000618d40eb85cd0bb2172400a85890d5a11a41c88ab918e232a465a8bf9108220fc41c87d91f7a413c2858c41296a44ac1c9916f19250e4632084690802000c31a81d70b9a172400a86cb0d621abc1c88ca518da0be42488ff1107e20e43e88fbd094e413c1bc8c3d0cce11ac1fe94410d36099c41a439188d2100400a86b50722315c3e98bcb18f90e4636f86ad0b92198c2e092050726000c31a801503ae1ad435786db05a23fc441f88390fb23ef48b7904f07222f2c61346db98c2402c41f87d922de2f2c62744698e4e11a40eb80030bb200543c48abd03ae005400185d90b9246445848fc317a6090c36d4789802a075c00185d90b9211a48c88b0904821b6e00a81d7000617642e48c7123222c242008ca90c6a1f4c3c486db1925142e336866f18822c241f1850b17663d640b88bd3276e2af238fd3b7049e2a4c7ac8af088d3000c0eb85cd002a176438f440183ae000c2e685d9002a1004234871f8e4e330a234c71f0006075c2e68015080231b44b789710c6a17742ed82e70d6a32cc7f88841107e1ffc3f78a3f0386070439a879d08d22f2c9d28c8e8e3f075c00180150b9a100463686350f9a1c7c65947cd83ae000c2ec80150b9a1004661864118da0fac36591e508fa148c647841509ae123c1bc84a70fa25112200c6ad0b9210042e086630f991c7e17c90c31fe110060eb80030bb20054200871e8f9b075c00a80030bb21c7e63886b50fa62f2c64946dba256310224ac6e92121100636f920507d61724357864108021ab42e4880307d61abc3208f7703be014c00a844d08fa12541d286db128e) (ReplayFast.packedGroup 6 0x7dc85d84c519f6036c06b8bd0898b013c2c78591095e351c19b86070b62370421f84c5076125c64b88db702be013c024878117ae35f40ea8bd9a36e06c467d4bd7847616342c9803f010e24f41d98dc30e66038c0748bd199ba45546cf4bcb842e086c6cf8b671b9525c60af804f0b1a163c03f8bcb042a085c10d8d7d1b3e372c4b890829797035403f80490b1a163c39983ad25de372a5dfc6b90d8a0c6a5ddc30b180634b25dcc04904361cca5dac049008e363c1858d2c973317346e543ad87660eb41dd84c3898637025c1c6c50d620c048ba4b678b1a163c9504b61812647025accaad04b2066c0554b439b6a0bb46c44b1581b2039467b4b098b9a172c2ed4b0783164002581c58d0b1e1c9c2f84af99b763582579c03d0b26164404d810f00612bc63b581c495d72ba458e835113812ba61ab8ae78696275a570cd2b1a7616c46974adf9abe066494d92171a292ae655c898e957b2af46b24adb95b60f1c1e28dd895b745946f644098b1a16442044abd9ab616c46ba43ad87820f1c6e242c78b1e16441d68543075507c630886232532186404382c726b607c413944a3894635d255dc17d03023eea55cc34f06b2275a53aca75032e063468642398472142a556c58d0b2625ba36ec25d1ab9047e36e8623023e0ca47928a6e823f1b7408f86230c220ca4162921b04e529be5568a6e8c17188c308860a955b0d541a78b1c952701fc23d80ba951342148404a7b99a2357412f8d5894f309dc0fb4a75a09a343a532c3db0a1529061158fd08dbb047c36e8a410d72188c36286110d620c5417f82731e9e49fc52f83591381290635c86c50b1a29ec53c41f1807e188c308827703e203dc043438b881a0e2a4b8c58d0b2600fc118902b03ed130e2c7859109860eb236ec6b90d8a0b2415f8fd10625128e9248d588927148429642d385e2360a08fc11f092616342c785f112e21ca46f689710aee37ca08fc4930b1a163c53a8a4106f2047c18e83290be20b4c9128d2306ca06646ba42d38c5e16342c78a45147e28e436690a4823f29ec5208a75092616342c785930b224c6c9178db50106021436e8159026207e49158d231b1229945b38b6113822db410f811f0dce1fe419184a303aa0d44169879494f71b143588a7a94831b143588a41065229ee1809283065248b2520ca7514821ae4362858d243629e6183831294eb25c42494a418c461634308858f0be2362452083631e4a36a4139825d14dd29066e58a4114cb1ae43628b4324563d3c18a4a418d721b142528d231e9e489418a44698b1e164423449a98c9e1b547d649718b1e25c42ec85cb198925c62c6858f273232fa4b7c23103ed259e6ba92a71ab925967b9917a92af36142cb8dc6929318842c686110b220f444a3c41b071d12be08a92b28927188c792910f17a50e0692d8d9a863f1fbc3e884a9095e1a9424983810e0a1e4c18f8732928b0f5c245493d87b2142a45cca451472173451f4835947e29142e98a4288db037c0a781970389093e7f782dd067e22e40be8823283a416410686fb05ba40ec82f914f02864e8c4b38031106a093c899846d09fe187482a424f90461bec16e903b1fea41640a1816d049e06040be8834925b0f5c81448b9a0b23fd41168b58893b40247df901e849f3fd40b2816d1046416411686fb05ba40ec0a18fe9049e127412a883490a30b4425b48358df608349d18c74849f093c1298210805f00bc10683aa90473e84403481d86aa229a409c2d11279203e29d81d328a1201e09d8ff51f86007482c822d0422467c78c817105ba3f8440388b9118a22a446186e521f5201e09d8ff520b208b403a8073100701e43e9c35506b221aa3e6c2f90e091f2e8bf8f348f8b125c85f47a18c721b342e991fd20dd1e263668bce8eff4024303471f9f921cb482486a120dd13de038806d09ed1c5e3338053009a0f9c787471587be4772383c65d1de51bf633586f10b8d1b8e1fa8f4927011b7e16b91ee8db7013c02984d08d7b02ec05f8643012d1abe02993248d53088c92143998d4e0e6232dc5b90991176e4b28bd114820d642ed45fb8d761b1ca6c45dda99a3cba2edcfc3157517061e583ac8a431c2c9f0852087e70fcc067844a8b330a9c7fb45358a9e4ef2285c58f0b1a17da282c70b28bd12de25b880f177d139e11a81f684a70b8c1298fe889770b74001832905fd12de7e18aac88db0b740a186fb274253649bf442f812a00c2200c70b27c50cee35486a506ba1e8419d43e1a03e1f14217437b836e026c0dd423f88da48da0ebc00305fe4aec182413b85aa2f2a053c2d50123000c194928a8007075c0018091014d00561f394b08007075c053800309ce0b42001c23f03ae029c2708559002a000c909813b0c6a2fe41f2884110861ff4397837b0a9a157460d84550e4631e21bdc5f3211e199461094ab191504ee09d8014847f029c00186cb047e0f8405381d700060b9c36584e109221f44253837b0952406c805901520e220e40a787f31f7a41a428280e72812040409187550f96118c2ec877e87c3029c001883f17f104ee2a98b14814f04ec05386cb000600541f086350d6a484c5e58c1521be14f21f0c1d708020f84053801500061b2c35a8723182a314c2a68bcb211e312c63484d9096d100600a84e7014e1c8c62e43e1814e0054356813b28c6))) (q (q (ReplayFast.packedGroup 6 0x1e0038dc683d34d5c3b6400783d2001a217c6b90d86013c02984cc858f0134884417b8c4218442aa4007800e1d8408f858d0b1e371c0bd8a3d16f228da0bdcdc9085e143c6a3817b031e358a003c17b1ac60b1c6e0842f1b92151c27a8dc505f2371c6e4842f0a1e351c0038d17250634b425a89ff188a06342ad8cdd1b861da6207852e858f05ec6b1842f1b92186430882c7097e0f3c1e58dc51b96370c2ad875b0dfe1a6c1b18daa8ecf0f5c947417b885e14046e4858f0b22152c0d481a3034e151c1d88cfb1a8e36dc6968dc1011e041c19b817b0ece1da43ae8749231a4ba46e292ed1b851d866e4854d085d1d6e2c6858f1959173e0868fba8b8316342c789e489df4a5c05c44c585ce3d3a217c5291b8d0ece34985f0875b1ae43629116864b103c9b242f18102460a157c04d15e508562c785910b8106461948f4e81f313ac17c84ee800f372410a8191000e03e492e931f1b8d08566e381e98aca372207ccdb7075a07a46cf80f91b56054435c86c5062a3d8c0fd81a50f2a351c67d874301b60a1c95e41fb8d721b1492c41e986ce064400381991ac5064607c8dab023a088c10f8d9f170635f2003c0f9245a06446e180f91b56054408e80350d8a163c358804f076608543cd8755098a001c67d80450e661de40fd8d7d06060bc496b81231a8e03f400981e503d20a7466e825f1b3e26ec1928b6717310a762c98591007610ba0fdc1911b86131401a83b301f236ac0a8800719f60114399873f042a1d54027811d0c32188c2c686110b26164401f8b831b3e07ec173812301fa003408080311a8e025466e80ab04b2139c7b98dcb0d36363c14e8679050a26920fdc0f9023a2e0c6cf80451b56054401a858d0b260c1c91881fb1b1e372c12c82ae800f08543aa804f01f236ac0a880071afa00fc2578d4702020bbc0914007842a1d542e78d9f0322370c26283b3009e03e46d58151006a0bc496b81231a8e001c00984af0e6600ec3bc8cdd04be07922e7c0f91b5604745c18d7d25ae06ac6a344c581d2039c6cf83671ac508560c88dc30efa085407480dd0ec2367c67d8d8f098708ac1dbc2911fa1085601a81911b860ecc07c8dab02a23ffc0248d8f000e03e46d5858d042a0c1c6be82f110d10ece1d983c3076e130c6e2421585ce46b20c8c1911a8e040407c8dab02a20eb409187570f3a08541914469811a038405543ad81f20bbc6d5419181f236ac17780f9023a1b1435883ad19ba06446be8303249e098c4bb41918322358c1d68cdd08d203e46d5821502a200d42c6858f0b26131491881fb060e372c12c8d8f230a012439989bb0b9e26e2262c0f90d8a0474358830088d303841b38d9e8323064406c84c4842b16342c78213044e088c6e58d9f0d2e0f642fa419181f236ac0a881c501f236ac3b787710f1e06446be846905ce0852234c0f91b5604745c18d9f0446054401a858d0b1e164c2c8923103f60c1c0fc8dcb04b2363c0429193055a370414283ab086a33ea10ac0f91b5604740c88d7d1706367c111876f0f32054419141918ede1e640a892c481f3163c10a81911b3e0d946b1814f01f21d6c3b784691eae372a3adc0e5038913166e481af19f511a60c88d9f044a0d946b180e5029e2ed401a893d0e6d06460c88bbb01f303e410a819719ba0eb69aa8dc6832303e41d687510b1a164c0c88cdd007602548aa8d7d05e60d846b1814f024603f407f8fbb009e34b20c8c3ad0e7e06442348cfb011602ac12c8aad04c635f2234c19108d20eb45b08d7d06c2358c0a782632309064606f8bba81f313146b183ad0e7e351c07c8cdd03221d6c1b08d9e8eb703844b89292898b351c0a784c481f3351c3ad83611b3e03e4262c101075a1d440c984c481f305a410a80f700760eb43bc8153028e371469683d71eca03e46c782331afa0974951475b9a8e04041d687511ac649740a784c5824611a6173921b05e635f210ac3ad0ef200d46e1875b08d2363c3b082151b3e0d946b1814f1b6e085c0248283098a41e24b8c58d0b26096412f91731af908565dd897119f62f2c66e808b075a1de42348d8f0ec201243ad8dc30e7e00d40a78b59032e35f499482150e6e1dbc3a380c5089e071a5e5c5930b1a45546be84691b1e0eb43bc875105e64a8c12c91c1012a351c08081930246053c5ddc3611ac525c61d6877908d2363c3b08751009a2d846be83611ac6053c4b8803b01263eec07e82f30332048a4b8c4691b1e0eb43bc876116c235f44b88cdc96c3013411b83ad0e7e16342c9803f243607dc8aa82e704b233740ce91852526051c6a384af1a5925c613192a28ec3370c2c6859301d203740718d9f19f633748aa8b611afa096495144698eb6370c1168fd108d203a406e8d9f052233ea3adc3b312e111a6234830b1a5a051c5da80351ffe1d7c6014469845a3f4413e858d0b262eec3b0875f0f221d243ad8d9f052233eca6580c719ba108421291551b8235f423482211b951d6e1168fd104fa16342c78593043a08946be8dcb03ee17c412c867705610eb63ad8bbb075924f62c78591076625c449e8dcb077637041d584331b9124f611d893c92e316342c792ef209513162c6858f0cee19e42f88dca875b363c5df8dc9075a053c0d38d62875b36dc3c080350b1a164c5e589711b960eb45dc8bd903aa35f401f921b0466) (ReplayFast.packedGroup 6 0xe366a8818b1a3d0e062e885cd0fc5071e0cc8d1e821b0e348c1809b179618441c082f7000e0e2c0578adb013648cc30c810d0d362e640e3928316b5071e30c8611000e0e2c34d82f70136071c3ef8d770e6a4bfc97183f90572499c21090471bb91cd6679873519e91f7e261830b0fbe33b25cccd571a9e34fc0ab803704421cd46a084c319de011481f4735806e1cd2086c0af021a49b239ac049207d04361c082f7000e0e2c057809b246648a408645cf809e173a086c00707162b6c04d80410b2616446f68b9902ae013c08681c70062024c6844381800e0e2c0578adb013648cc020858d0b1e164c2c88949177e2f445eb8bbb2452013c0868d570062024c6848735038e09f48aa8da928aa0e025ebc00707161864362858d0c22164c358869b22aa0bfa5e8c09b1797063c6a84bbf871a04c25ddd26d24522e6604d80070b1e34ec1db903709623cf21c6c38d000d2da607280df19ad2d6e0ab81491a6529d602580491b21259e3c78dd09293055c2dcc1551b61071e022809b000e163c39a81c704fa1dac3b8874322d210842dc87991ffe00dc6c092e91afd1e661098fd11aed1cd69fd92bc8adb039c95544c598b6173462c43b79aae378c69d93d7014b37b46de8dd48137026c05281a5075905462c78b5b0ada2c242ec8b62814b02bc04d80a5000e054468293730812340c6758d090c321b1430886b106ce0d94180869b19f20bbc92841519a0a34242c68591081249c49ba8cc919de06544a440af8f32001a04dc0a5000e16342c88cf126361e6c6ba83b71ab2088401b804d008235a41e2809b26e635b40a88d5d16d203a4057877b26c6349c0868fbb012629ec1858d5b098a455a057c2af1a7a1d046b7858d0b2249c41c78cd107f202340574151813635a402680410b2616440a880e319a2024c018810d04eb0d8c9164151876e130c04d8d5b009235d46b483c51ab2088401b81510e6a1e1c6ad8d75044216349028abd0f5105469b98d6d029a4a0c693409b9aea35a41e28d0f173233440718275013605440a98d5f298e35b204dc3b71ab2130c6ad80491aea088401b80410b1a1644399873f013634f45dc931c8137130c6ad804d0b26164404d84af0062349c07e91b084eb35a45cc8cd101c6343c6ba83c5076e35641108037009a010430c86230c2235744b3869b14f609d44608a75095e349c0a382b497730fe41c74a7599a229d44c54bb589862efa5ccd2ff082235ba5b4cd5f1aea1bfc5b443b79aea0edc6af82270f3635a41e2858d0b2616449b98d6d02b21bfc5b48b8322aa2ab41578cd104b20e3c9028d3d01c60fe46b281950096211a5b4c6190c22259c34d85da876f35d43cd8d690b1a164c119921b05ee07dc1738d0f26e635b40a98d6f076e104497f43b7806a09641e286230c22334413b80e3033a46145dc83b71ab51d6e2c98591009a024c01886c30d8a06940d0811a8adb163c5b48b5a82171d6c25b40a5800e042c052856d000e48bc1e8858f084216e42c8858d2636172c4a4c9712451172e6f184251ba915b62c784210b7235942128948814b042c05280070f36001c2c685912636030430c862116c2111c6ea858d0b1e27dc2b689f4814b042c06080070c3218842c6858f072602944a487990f36111c6f189f713ea172c4b889f896b316342c8838f1bba0fe4208932919c11a5e2c6858f0d2d25263cd8d688d2f1a5c81e40a58726042c06086190c42113422380a5000e16342c8931b0b1e27dc2c689f51aea15b62e689fa814b18841c9861901821134223810b000e02944a48def16b227bc2b6838d034e15043c783d309f915b64f78def0c421b0c99581a70aae15b43c74b598d721b0c0d3937309992526208879913b215f422689f312e2116c4fc40a5800e042c31083930c3203042268447014a4dcc0d186b90d86131c0cf921913dd029600383930c421864060844d088e21e402080a516b21ae406086c30d6221e436280410d7e418c917937313da25240d384c713de37ac26a857d13e52d661c986b90d8616342c89373021a13344f792190f1e159c1c789ed13e60fe426a874519c51e3e6f384b51a69042e003810b0f1e1e546b789e58b1a164493847959a7a0654668478f8216030400386190c4216342c8879516b24dcc2048b61088e2e643c7931b25062ed42ac856724322bcc4f24bb5a50603044b881bd16f31ca42a685288f1f001c5b08b790f1d2e665b093730d721b0c26381a709992de60c9819519952d862c692048f1f333c06b8033000e2d642048d4b008a030430c8621088e3524212878f245e001c02086b90d861b1435f86b100e2418c0d38d548f1f35242048d4b26e6353c1e186b90d8616342c78591071e4c6c94183f91aae1334692814d096a307c3c78c2092e3186430893388f2b1e540d383ac8f2b001c2c6859124e237ba1c5c58d0b220f441c5410b8f2a25c40858007127a37ba085c00702162d664a4922e8217030400386190c42163c20484490b72042c579cde1084a374a085c00726e6163c2dc86c30d72131c0cf92190b1e30842c68c1f184a1b3c2e6810a93cb15f460e49718f2a35ca49ec58d0b22025420890d926290a76027811505391e6e1e8922e8f2b068c3ca47998b1a164498d47959ade143c890478f8b9617448164761821e48bc041812a8aab1644003858d071d)) (q (ReplayFast.packedGroup 6 0x5c7f481751785026e1ec8696811b00dc049804d00763eec2c9858d22aa03f493c80370986017402f80d51b0a365c0ea808d01a609f41008134811b10e46f7403781ca039c58a8b691b42024c93c8da4801b16342c783b2800f001c9b980070b1a164498d809b0b1a163c2c98037042602c40068ded011a089410d8da31b2a455493281970421003600380af0b1a1644938800c821b16342c98d8b22aa35da006c037021a086c058800d000e02bc204809b039a364c2ad818c839b026c0588037021a08840068213044a0b4c932805f06160732169c6230b1a18442c98a791af107362c78593042209f426181971a22334c6948cf329963cdc60141978b1a164c0fb83e924510636031805f042616342c98d1319aa35dc90d81f705ce09640cb818c821b02c401b806300be084c0068007015e102404d858d0b2649ac691810d243607dc173825903320b4c674818da30a4c02086c05f0136001c6bb87991b1209f410e830b1b5234ec2618c031a121d7c97087491aae532c49e8ce8816300dc0068007015e102404d858d0b2249c417b8165240a35dc8c1830b011a02c49358ce90ec20eda058c2f71aee0c2c02f8221021a334c39a8d291a7e156c0c69036811b37b41108d82806f003400380af08122b6c04d858d0b2202346ec803724e2059467191831a9e4c8c9418d32806f02345ad8dcf006e026c00380af081237640738ded0b1a164494f8d1d006a464c3b7838f082207346714037800e1634902800d063a0b4c01b808d19c6026c00380af081237640738adb113615541fc922f0162353c991838b1a661d0439b9283253d02c600380af08122b6c04682d319c6003418e8037113615541fc809b1bb2039c2c68593010602148c1929f24c21ccc0cb873f016209640fb82631b05023600380af0812026c3f1809b08c2003400380af08122b6c5ad889b0f36055c2c6859108ce00d4399873f071e001c05784090136156c931815707f210446708197011a4ca40d78d0088cf026c230855b001a001c057840915b62d6c44d8157063a16342c8926124e205941c78847006e33841fc87330e7e0e2a230c0070b1a16445dc8007015e102404d87e3015e001c2048adb001a1e6c5ad84611136026c0ab831d12a6279401b89490e6601a439f87bf0716119c68c93b91a91119e2048b5902ca211c8c184670cf20d8c6a14b599a3634342128ceb035e34824a4c89b0136055c18e803700d21efc4a449e593ca001a4a9c0af000e102456d800d0f362d6c44d809b02ae16342c8803500d21cdc3df876f039a49c44a4c00708123384233867906c6335a0e6c09b032e0732230c89b0136055c18e8007081201042c68591245e0e3c0388083082249cc01b873300d21cfc3df84611b9a33841c588471a96065c05693291ea6340425a84af1a610e2e0c6930a806f00d401b80330716332a44dca75061649023efc18b0fbd1f8e06a856d24e6024c98a479b800e1634902809b000e02bc2048de301ce49ac0ab8adb1baa012c1698ce900661d8481f42d3800e2794057400d800e02bc2c6859105a600343cd927119d11f7e080929c8f37001c05782d3001a026c4a4840915b616342c8838f240a10446718ce119b21bfc2ad80e70fbe4a0c665803524ca1e6a3efccdf0096338c35c86c3099a333425a89530fc50b4e35c86c505a6089411382211b3a35ec9428b8285a736d4111821f1b5236249438b82801b0b4c04d8949000e02bc2048adb001a1d8404d80df0066001c2c69205264237523b0c09b000e065c0c68d230ec2355a006c09b000e00343ef8197031a34543b08d448fbf001c0578409001a0b4c04d80df0066252456d8b61264236b2006c2d30136037c0198949000e02bc2048adb0b1a1644006889b1a3a48bc1c7920501060fe46e791832326353c3a0818d0fbd226e04d80df0066066c3cd48479a36460c6a5479b8dfe1e6c04d400d85a6026c06f80331292001c057840915b6065c5b0800d0dfe1e6e44d903e801b00346e742d38136252400380af08122b6c2c6926b0f3649845ac8db1001a48146e7400d844e026c0cb80df0066001c02591930e8200cc39987510b1a164c2c8922f071e02141fc80ad108e003412c812303ee0b4a5acc09b000e02bc204926b0f3649840cb80df00662524020855b1b5e089c0468b5b1b9a464c3a08b59245e340403884af24592d6e5b08006811b026c0cb8007015e102406f92b1011a2d846e6408d811a00cc2c6859123261d045dc80ac8f37026c06f80331292001c05784090b1a1644917838f240a020c1fc9183256202340c680ad0e821e6c8c98dcf0ab637323cdc10d044e4ab2057c0070f3602ba4a3c23b1e191f7e0569329011a340c1578d4e8f1f1864311858f0b2608b41088f6501f6427239ac2f71aee35fc25a830b1a510e2e66982f719b102be003858d0b2218440578621128d043611382211b5e0bdc6c040af8136001c1c580af01ce3772057c0af021a37ca1c0c9ff140e0e544f641c7858a1a6a086c1c70b1a001c361810d240a026c94f838b015e2b6c91986b91bce347c6e8803500961cd46a8829d099a1e3c1c047358b1a001c08692051ba2012c68f80351bce0e2c6ee81c701364a7c91987352352464c9a2821b1b660c2c6cb43818b1a163c50a838114251cd669a878f206d071e08681c70135) (ReplayFast.packedGroup 6 0x270c837809b95da20e2046c4d7091e0234372800313561b2c35a86b30d5a2c044e59045138641bc41f88390fb21fbc1758f13274a3c5c2c58f2f063a172430389c5267e0bd418a408d8dca1ad4356808d139242d44e58533138a3cb4640884a811b1b94298805fa16a272a009c01700260eb46934013a45a0d94009405d9b4a036c68240138026005c36186c50b1a164c0468d3d020e017400b808d0026017c00980370365023600b8013013602346b4409b802e03740748cf1176a3572046d3551add0186219817480bf009493c8d6e80bb35a406e80e919e2357401b92e322aa046c12c805f002e35642618d5b00ba0b9c8ab91a70eed017e912922c806f00ec2c98591058d004e01b801301c2035c67b80171aba06a46d34013a45a00dc06b80170026130c1b08cf0802748b40c5809b011a048c10a801700ba018402f8007031a0d846b68d5b157a35941b584b5073604dc3de801304090636916801706c2349a091c6b90d86048c266418b806e038407180171ad202bc6d0408d806e023407180171ad203841b38da0811b062c01b80e101ae0f5c0c6819719ee023435c86c3232e06a42684197815e06361eb818b006e038406b801701aa33c46ae818d08721a64245418d802e35ca0c5c037002e062c0c685810aea35ba0c6c0e3002e160c6b4418b806e038c00b86b90d86062c26684cb0a7205d42b98d68831700dc00b818b031a07240e681971a4e15ec69a41cd9ada15ec6f341c9800e0de431086110af210720cbc55901c2035c00b805d00c2001c2c6858f0b0a33c46ae8d650136130c1b584b5157a0e6c5f78c850f6e0df43ee84ea831b00dc07180171ad237742b38de0831700dc06b80e30b1e164410a83b11a0210fc6f04123879648f201bc01719a200dc66480db19ae02be1b0922c806f005c66881a919cd005e030800701be036401b801724e6332404d84c319d233540468cdf06d616c40c58ccd032e333c08380af02460e6c3b192468247023466f84b1096a339c671856907ae46ea057c01701be062c666806124e6036466480370986335404d8ce9011a337c2d88123000e0dac02680d51996063425a8ce307ae02ba0cbc1af19cd0636922881a8317037c00b803724e6026c67480d91992130c66a808d19be16c4091804d095e062a091c0070b1a163c01f812312b5062e00b80df006e036466484c319aa49cc04d8ce9011a337c2d886230d8a163c6678fe90c0e0cdc66d41238b2e334a00bc03701ce017400383790b1a163c2c986b10076455400b856d1b02013404984c31f76364c07e818b0b2e378c0c681cd1a96065c2e781231a361d5c179879d03924b440d88daf2342498a0e6c5930b1a45546c092171a364a8c12c9358832f005c01b8bb50ad9063607380170b2600dc2c691551b0215b4026803b01263eec07e805d0eee1df43aa8123234e34c2091c03b0245062e0738593006e16348aa80171b0215b42618d93009a00ec0498fbb01fa01740c587770efa1d540c68d3102470a742e792751a360bcc091418d80ba469a0c5c1d500be079c12c91c081631de43cb8322802f164c01b858d22aa0364003809b002e34246798597016233f40c6818b1a0607340288201061633e40cb86ff18720e540a18c888403340c67e81bf000e33b48c78ceb242e06ca0e6c0d9002e062c0588cfd000e00dc04d8d090b2616348aa8cf30b2e33d42d88363032f340c684858d0b1e33e437f8cb88317036400b80b119fa001c01b809b1a12164c2c6915519e6165c01d80d50b1e0f5c0cb818b19ea16c44ae80ae832f036400b92db1a0d063606c8017016200dc2c9858d22aa33cc01d86190c42112c0c692db0076005c2c980370b1a455406c8cf301620634027842119fa001c04d8d090b2e018406a86c50d62340c0cb81cd19ea08ac185808719f2056c59e8cea839b001c1b5859725ca1ee43bc879325820e0c17384a51e9e33aa0cbc03b002e164c01b858d22aa036467980b1031a0a742108cfd000e026c68485970c461b142c7846f08e2065c1858cf51fd24b942d887b90c0e1de4960834720cd065e06c80171a06001c01b809b1a12164c2c6915519e6165c67c810b0dfe070c51b418d8842036467e8007006e026c68485970d721b0c2c68ced031a0f5c2378d03099a12d463f81c31425063606c8ced000e0dac01b809b1a12165c03080d50b1a163c0c68d03247a12d41cb8c8512961ee42d8879319ea0e0c11584a5245a021c0b28cea831b0364003803700be03540c58cf525ca16c43de87870f51062e02880ae8163036400b81750866341a057d0272459023621a8174802f005c9aa81af1bdd005e026803b01263eec01b84c30136164c2c6915500aa0354362808d015e034c13e8345016205d409e80fd000e1884361858f1a4a34a46958d2f15c249e40ea836b0406181c28f80170f0105d62c78591268502c601b809301aa02bc069827d011a013401d8fbb01fa130c04d85930b1a455402e805f1a76366c6ab8d890b9e348c0c580b102461d3c39e9326815f013401d80931f7603f401b809b0b2616348aa8421087210d405740b19a46164c2c6915522a1005e00380390b1a163c0ea8597002e05d464e40af8d8a1ac435c86c30a4200dc2618055000e00e4311858d0b1e36646c38d551ba637d40ea836b0b2e16c49728c9d0f72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c0548e770092399c04f802f00aa18fc7b98e6500ae38141fd88b1124a097c2cb8e690d1639f2054c0491cce027c01780550c7e3dcc73280571c0a39cc1e586910d1252547348e7d1ce2097c2cb88ba80ab01147108e7300aa39dc07881cc80ab015473e80090151015602a809f00ae3814002802f008a38840248e67045e167c2d08e711cca0fec458825f1cd203bc16640a9813e015c70288c1125202a444b4055813e015c70280491cce39cc7b980591cca39f400489611252165c02a94951ce1027e02b8e05005e01247338e730c92190c32380591cfa027c1e580551cee0024494409f805e191c3218649008a388473994951ce2027c73b80f10155027e73980491cce00bc321864700b239f432480571c0a00241fd892880af001401780451c4201247338e7324ce10d473b80570c9209bc32186471cca016473e8009013e258202cc22f079e16ec2fa4057808a4b8c710405587960f2473b83fb1ce100160248e67008a38841488e6904fa001402c805700aa398c0668e050f1a06540d08e5e819b012473380451c420a44734805725fe0124733820f277a00bc0258649118e127445e40558092399c0228e21052239a402b80cd00a9015e01780451c420124733825904ba09847328e051ee6191489f4055808a38840248e67052239a413e805500ae016415687910ee60712066c02f008a38840cd8e051cf6104c97f409f8b2e010e73883c9292900be0228e210092399c7398d391a6e010c03f802f052a0a5c06681c90c5500be021807d0092399c739802f03be027c2df8210805f39bc0228e21008603c473b80ef00fa01fc0248e671ce634e469b92d9005e08442de85bb1eee423c73e869b06e6002446f83a912e60d741278914813f0114710804301de39a473780f11cee03ac702807d0092399c7398d370c3e18a40ef85f3042216ec73e869b0012237c4b9835d267a24547b488c12392097c7324043808a38840248e671ce6010c69c8d37032e027c21a843b25b239dc0ef81e503ce16ec1d38e7d04020024101820511be21644a788d9010e1bb41468915237a05f40b481b6840b080c0248e671ce634e40228e211a6e065c04f92d903ce0e8c2dd8441086a1a6c73780491cce39cc2df80451c4202741b18043062a46f48bf885306ba215a101ce73008a388469c80491cce065c04f81e71a6e4b640ef820124260e8c2df81e5013a010c42d808722fe5362004c0090cf239a2100c0491cce082c0f3ce730092399c0cb8d39008a388404f8d3725b2077c22084351cee012c108822b045e484c734869b1cfa19e44b5849d12e50796042839d0421027e0698029004e027404f8f77280a0eaa0cbc0451c4201247338e731a7234dc14a8291052e4b64734862b259e39f40cb81e50d36464421841e59ce60dcc1ee8937039207949ae8f0683cb0114024804b073e50bc4b589730cb20f820e4d2cf2322416a0cbc0451c4239cc33b86791cee0f2c21a848b0af239ea004c677008a38840248e671ce634e469b80ef04560a441668009032e3dc433b80491cce08ac0228e2101de0a441668d371a7239cc0048197013a072473280430b7a16fc147933d25aa0d8c736831505da21548bf40098cee012473380451c420a4411580ef059a00241b18e6c839b0f2c055c435090d00261368e05008a388412c800500aa0164004877b0e8202ac0cd83671cc50726132826b032d00260248e671ce6002469c8d3704b207340cb82650391073612c826b0393399417681e4832f0a4496c94770b7a0a3a0c5c679078a41e20bac149249903864288a02811b05d44e281c913a6199c00189ab0d960384424808d0e5a17241aa906f12f2270c321846b038d038607089d713aa1b940c589c902ea271438990090cbe181c3fb8992811b02344e680e113ae27543728196839302344e680e113ae27543728651039a181c2e981c8839b062c4e48175138a44ac2e480e113ae194404689cd13aa1b940e4c713032f212c3f79019138d062e04689cd031613544e3418b81c2275c3768175138a1b2c0cb89d32682212c3f789d50e02174c303866d0315065e4ea867701c2275c376808d139a05d400189ab10da21c436581970c0e40244258849109e1fbc396872f0e021c142eb85d50642271c8378f3929862b4a0cbc175138a199c0c5c0e113ae1bb435689c7190620fc4258f1b1fe105d604689cd02ea27244ea84d90392062c4e981970c0d072604689cd01c2275c4ea8707109e1cbc0ba89c908aa3ce44e341978d96275407089d702ea2724376808d139a1364383884b0fde1c042e48705063a1f6435a86ad0cc612f20bac17513a9063613390b882eb05d407089d70d961ad4372870710961fbc382831d1f35062e04689cd01c2275c00189ab10da21c436586eb13aa1c1c425884f0fde1cbc3828701064217342ea89c715a642642ae80e705de0c7a0bac9d5011a0be44e34137a256181a070c08d139a1c8c4e980e11396271c09b89c508aa413c7de87f120d2275209bc9d5011a271c39189d30d961ab417c862f179e3fc4303883f25ba19c42a78c83139103864e38a4d138a02344ea82f90e46274c4e686cb162d0236046872513ad02364ea89c70dca017c07089c5011a272436591e52946270c303906f0cae1c9c4e985d30b69038604689c90dca1b2c85a89cb23ca) (ReplayFast.packedGroup 6 0xd444be438f8e1251c2171c0090d820b94171824922250e2e32e86ed0e263c8448743858ce619ac1084135829604d20bac10702e90196316806486e71b5c835433b8cbe0cea1a9c6d121fd08fe1f3823e86931b343fc43478dae140a100c10104010d1637a933c864719041c243218006431218fc00325f90bfe00182fe860b000c182430380061b82002c04700090c06001908685f7000c8e742f580060c02169c6cf23950b1e01c9092857b18c49f54297848a404a146c22323ad0a061aa89c084ff47cc804426fa3e64d02136ce0d1d520fec750426b82ae0554382425f86ca0c42115d0451fc60fac8f2909b203a0f2c1e68f6b082e161c3249336840b192c38d93408407110c21e862a8403064c93b41e78506085c3c141df80060c0a0bbc03501ca2c1a07cc7e101f10336004917f099d01e6130819508d101de00489d080231d243dd80c500220e5a03ac39522dd01ce03f807d0bf101061889123062900fe37286eb194500f636686d91fa900ee32987fd0f8e1144850402f850e0a14766402d9c6238ac1418e34803f00a40168188803b05340a58ee68033116c2288b86801300240398079040a097c0bb87250916010401d8019003a249c20f841704d617cc1a5914b1225007600e807300f2081412f81770e4a122c00c826b007600fc0208653003e12dc49586d90c5e115438788410ffa19fc1aa82a50456230a00fc01d00e601e4102825f02ee1c942458019005e01d401f804100ee18bc01e85c90bb2007c4688921124611542d584ff123e191c17c82cd115e0a9c76c401f82ee18bc01e85c900f2081412f801f03ce0334a18919f075100f613586d3003a05dc392870f10821ff4a4e81de803b081412f801904d600bc4698935123a24e436c8655003a3eb415388b31f860d2c481401d8b9217640f38932803305dc102826b04be00bc01f80410032234c49a86d90c72195439289311272116c8378203108222cc3fe867b0b9217649fe893280330064017826b103a00bc12f801911ba1144329863907be01cc03c820507f2121c0bb826b003a00fc03b803d222221043e387fd084e19ec1c985c9040250c410888db0b623ad201ec04104d600fc75f803d05e63942100c02f007e01042e485970f09006600c825f04010066318826b0db21c3c22886310cc20f7c039807904be08141fc848702ee006401780d3003a01dc42088390f8e1ff433f867b0b9209b42158cff07262034a18827f042238a2136c4510c620a1c1408db9101908ae324822a82ef05dc13583571141099e36c8f8e840b05dc9098267040a246a133d2131f8605dc133826b82ee23f4909817711fa00bc00e801f00ee01e4474826b11de154c8cf821107563e5a135c17711fa1c94479825f11ee18bc41d88ec84bf00ec01f880b04be1c8c0bb826786aa231212fc1770e4623f20efc81312b103360ef80cc83cb000c8ec41df8bb217344b441c987c62bd20cbc513031105de017819702ee07240ef88a703ca0d5446441df82ee07940ef41e7807e01049f841df84be0d540f3862f0ca2097c153819703be05dc7c788410ffa19fc226803b0082099c47883eb0832185c7db426791da05dc0178b01100e23ba12fc1e7032e077c8f981e7032e05dc0e4825f268222da12fc82302ef05dc004825f206622b212fc19703be079c32886490c5e00ec01f804104e24f041528419089a4d1c7c7422b91ae10620efc6cb0dae1b540ef8940839300ec01f82492009065e0cb807500e601dc03c822b03923f0c3e988ae845707940cb41c9832e01d4039807700f207247e187d310bd07260cb807500e601dc03c81c91f861f4c45441c9832e07240908353032e072484a883f0fa2208c7e188b72786230a0e4c03f09763f0c0e441978012065c102c34b06a2219a0cbc009032e08ac48688e3040a241c4829095107e1f4448c886f02424f0a102c1d3120a425441f87ef0dae3f9c0b88473121608143728918832f24041a58196845715640f38677266107260e488ec840701d403980771005079e0f38203001222d4476834b1f862412101c00903ce0d5447641e783ce002411582030dca23e41a589191f860d54461422b90921cb484a822b001223941a5835512023f0c457422b909e1cbc424872d00121b5c01d803f008219048298f25101618a420c844d08fa441442890691185080e1019101005e00ec02088e111a2510438388d2840744041014205805e01d4039801d00ee01e44038143093251cc48c82fb09fe1c1440794a3063a4e3a101d095107e1f44004802f11c2232443181212786235440383491199080647b834b12263f0c1aa88be83cf08040f388be840300fc1a78355122612ec47b41e79f86244c1a8889483cb00f401f80031e75077e01f80410c8a16b20e6c6510cf907261aa88b4805f00bc7d08177801205da017c1c921de00bc454835710bd072601788ad001240ca0cbc00911c905de1aa834f11c505a602382bc81df1c1c38d90e2819b174c4ad40ab8c5e20ea054c3951f21027e3788c8280b31b34900405782ee3c5a02ac2f9179d010e37d800305aa1002017c2b7277d002600182d528cd001602480451ce6399c710802f000a015c702809f008619043228f7300b2399473e80551cd2097c46088bb0012165c73b840b1ce101560779474808700bc73980550c7e)) (q (ReplayFast.packedGroup 6 0x354a2e7c5cf031e3a122e7c18f1d0219e474543e78b9e0f9a3dbd3590f0115b672682ed1c9504a6094831487cf0f9c8cc856d082d1ece5ae8bfe8f3f492c8d54757800e40fc3ab83b51b991e3e0cc8e528f1b1ac436286c307c119be324827681b719bc06d402f8f1e1e32016c02f005a1e7c76a478f831e1e3a3d4c6110c42105220ec6110c421072357d12905ca1aba3d2cea9033638623cfc28b1d891e7616a82f48f37091c25743ad8d8a1b0c1d64799848e0ea23cbc1931cfd102e20582f48ec71c9427a475b80fe01ec27d438583b20e1210ec75b043a3adc1108ed28d5b1d8c75445cb8b963422353c6ad0d4e381c721479386a22c6a323c64721f11e3e0cd8e088f1b38340ca8e7e8f1727541a589be805f00bc0164787897e179a193c155064d09e6308862304f11e16308862304ed02ee99780ba8f073acc0cc8e5c8c1f185487042e18c1e0b823c0c7830f02391a3c1c19b033237fa3c0c19d1c191df62ec85d317f51dce33b87728b2f19dc2cb85bd08aa27623b9d253244d08f618891c904791c6e31686cf238e47d211ec1bd047a021a223c3b7088d1b269de877286134c5c0ee871a853f0c243648623053d1dee1db84448eb708743ad4779894629ec2594777800e09c466b8da904c635e214fc29f1fa11dce37a80408edf023c06243ad82360eb2360c6f5242603ac04986c08ec73a5c33c8eb28ec3039c1e2903e8eaf00e407387568cdf039433740db8cde03a406d421d844a087411182131d791d6e109875a8e37164c36442138426482c38d475b843e089c75c4757877a40fa3aac25d09651d2602380451c3d049e01a8126826b089c09a40e380a2021a06bc74901ae038c06e8df681af382c06b8e248e93037c07380d91bf11d0602680eb010d19be7498e231c5d184e30986250835171e33785c681b7036c712473d9dfe156c78141e78292079a39bd4590ed51b0688380d2800b0f1c0028ffe818b03143a18af086ff05240ab8e3e826b0f1c93e4107820e04d204cc6412989002e0a780990fbe1d5400587b306fd13f60b084fc8d6f1b0435b83148e6b156438585291be11cce3ac8c0286c30d8417f915504d2009c988472b8c22188420c40ad81c61cac39b87430e824c0c22780ac8e371c6c3998225042e3b2a399c71b1d86086c769471b8432089c1118ec88e333a4410c8e9a8187071481c80c28dff21841a7887081734eac05c8645012d1b8e5888b4f06ba2b0a370c19327f20cdc3ab87a506b5051e0a3879f18051abe87980308d5b066c6fd46a7832606546fe46a189b21f94a5b460d8c7609041f186610d4e18343f588411f0a1a8488246a78d4e1a7c29e46978d9a136458b469188aa194c1f184270f863e3a345c6cd162d1a26344914482bb174c0ae4689873a083404385c304760c4a32cc0030b1e1be48c345f587663e9a2f3c6210c32111a2d2c0f707a24c321ecc3d922f90a4e0ec829300a20f542d28f7328860ecc97845d7892215d636885748bab0204a0645cf87ce19b422341bd809e014418840ed932a06f40db80ed010d16fe028822f010d0a360aa828c88eb06740cd8e4888df11d423780868b7b116c22789f88b2f28b44f0845113e5098e13185970965006600c912f1779006600c8b7708aa2dba236c3371d0507a60f4846c8b6b127430345b3a5ee4be40c445ad8b2e0f042f345a98cce480a259c4b314ce0d444c344b3956a16a42598ab68b5316a43928aa88b531c8c55a86cd193221043fe9115156616a454c9309150252742e9919f156116a63918ab50d9a326441f87ef0fb22acc26c84ad0f12172455894310de20e4c8b78b171546518c54044b39ffa2a8c366824f240e2a6219fc6e91f2a1fbc89285b309661c020fbc1f705fd0b96172817d067d168636887cc8b3f1b3c3da87ef0b361c0c0f1831d05fd1236041848c83bf08d411d81de81a3083c06842ad8cae1944582400184ba036c10e8287055a00043c54237846e08cc13841e783ce4baa24ec4990a8612722c1c0e70e0a1c0413590c0880f185430e8407012e4c4a151d09f0e31094616a82fe831708940c540d18cda459c1d180d1054609441268467006204f4899458182b24b322bdc11d063a0bd22bac4e1283d07be0f78fd28a2753647a380cf08cd131e1bd846687e73cdc98143a78df219b42e38fd9074e08341f9449da2563f64117820d074e1be433685c7093a131ca27814102c20edc289844a87e7050c1f983e909a115ce0e881cf010d15b679e8446817f0a9c79440bd817a02fc012912c8ad34e1c0184555904e3efc797414b86520da209ac14b026a45047b1453381ca05d20a6c14d02a63902004c0090f1d147e00485ce8a270024496450380122aea275c0090eb512f600486ae897700243e544af80121b8a24ec0091791121e00488d888fb0024889447980125082239c0091f3911a6004899a88cf00248bf446180123d22220c00921a510ee0049060886700249f642db80120b6a218c009271510ae00493a2883f00242d44413801211e216cc00905b1104600491ec881700249a74409801248721f7c00922bd0fa6004905e8577002415d43e18012418a160c00905810f7600490168793002441e434380120d0a1dbc00907dd0ece0048fc0875b00247dd43a9801220da1cfc0091eb900c60048030810f0024043439794c2) (ReplayFast.packedGroup 6 0x1fc0b7831d04ae0b0c8b180d510a6155ca3e81af0e52065c016830d267a146a0b7c36902de0b02219ce5b1dea3c0473d84a516bd0dfe23587288527087c38c818b05263a320f3cead1c760dfc0e282870e6d04be00e80d7038a1dac3a1812f0ab639d48ce8e38825f386c9818e3a805b00b40978ead1cf2079c7684237858a190c4058277046e091c0fc442584d20da21e8c5970b790f2636b88a087233ac40cc8e5a871727241c3c34f13010db6574835116390c6686e89bd0696274a12bc0f7230102d605a8728849b29ac1aa8b1883db174c30341d7a2c6075c13088271c19075e70d826122c23a520c5c73d1d6504d60ac8134825f04bc27084d515ed04be57784d915c902d61a180b4817b204c0cd8eac816f136482e90e2816b0f4405e83eb0c8250940c58f330d76128405a812f0e16034c21980b681a752fc8e040b7a5c60e4205ac0bd03163ccc24f84a10d761b1c1f5864108660f4420a94250e160b1442f83c9016e02d40699353006207b40eb92c90f2e095a0c5c0bd07d60f443208415284a4e5c0c582bf0cd20934417869b08c201fc03e836d070e3c242fb418b87a202f43209425104606bc28a83eb082a0c649ac92a921360da40c5835906a20d5c1948a4e83170da4194818a86330f4405e8641284a208c0d783eb082a0b1405b82a921360da49dc831903160d441ab8b1d161e2c6c56984e10663066472b418b90a6062c4564319858a0da432090b706320cc42308323010d062e3c5889511522b4c27091611dee38ec2128287132d02f60c5838b0a2e147405e87968a3b0f440c5838b0a2e0afca3783690fbe214c194878b114e138428e83371d0d145e334945c8717062c1c587970a2e02f605e802e8a2f1e5c94188b325fe06ca1c5c18b07a2145c55c946f071614741a7897b089e0e5a28ec9c3089e271228bc2c511664bfc1c8c14b04af1e2c456889515a613848b08e871c76214c19b82871325062e1e888230e16145c12b82bf26ee4a340c5878127720da20c5c8230a2e1c2c9bb82bf04fa062c15f814a83172ae437f817124761e2c3ef88a715a613848b08e57102600d40a78261031625ec02b898084af0f4441185170e161474946868d10761e049dc818306d21a3c342862b03c30e4412b81e105fd1a3641185150e161a340d6832904a219641b4831105925002346cab9104648ec3c587df11522b4c27080e71cae053c0d681c51cf21ccc3b5451d87a2208c162851d0a960da4194835106ae2c743cd8b108a3b0b141e88823035a06bc1b4885301b60c749dc83290a371e2c456803d0dca22542d084e115a620ac72b8e791dbe38ec39680ff15ba0a1c837834b158910ce3348432825f1e5c941933d025d0f461e8847b0902219a242c331065e16b21e8c44d0e16200c437848507a20fd428e851b07ee1acc35d88b1022222cc3cb88ae87a3200c226870b116a0afc334868d0d26267c9c984330f664d94314934d05360f440178329007a29bc8e491910b56215245ac86f090a200c45a9283025600949a881b2916b21bc401844d0e161e5c45a88b315720e2e3ef86d7114227a450c838b13f522d607b86830d7922ce32182c50c1e0b841e448af8fbe22cc453c6d7114e29ba401c86f090a460c226870b10060fd43468683014222c43c088af11670ca420548b19526487a401c86f090a460c3858517133e113440191790f020ca4457c8a9115b2ba44e048a9807a2254453c78b11431b942709488912b26c41a589c686ef0f441e5837690df11dc23888678d32218e42d836890bf199c1f886430791216e196832b010d21661ac8a4e90af0d3c1aa89aa90ab522c387883910863c4c39790090aba28f426c8a1490a73bbc776855b1d3d211e37289990e0520f695b8095249d20ee91d928d0f010d0e0c28342906f398475284b51d591ee632884888f372c3c586838b16150aa638583f10a961e6c406424d849a0aa200ec7b9003a3982411c8231d6116b6240847b010d12160418484844308842d648278ab63862411cefd0ab63c020ebc1eb03ad065e0cb8556903b055c2ad8e850ede38e2409ce1b251a3a1a407c7a5251a3a120cbc643032e431a401c683100520363218fde8a07188c36285031fd1201e86487068d93154ca1e81430cd61b22069c64901a6499c12583ed100d16f62de89e6900f106c341862a90071a3431547fb87b60f5c34d47f99c8e2d7c73047e58cce112a1dac00707820ed46ea42098286082418847e3841a00c2263c4c706291f8633480c922390e86320945a802b0e8400a47df938e0d3c4bf42818502263a3cfc143296518ce319852e8ebf12dc1688be28023206c008875e8c6747ac29442e388ce0c520cbc6c505c5028e0518196817f18cc05f422b8a4608aa14ac62f2939027604e82948f0f03cc3cf46258f0e08721bfc14f06fd101e3128406802b199c00a438584520e123eec54d1fc901563688054831703a40c547a18c9e1e82219c70b08651f4e07280e71db51f36856930f09a10fce7138e471cc238341f9881a889303c44a2421d8c4218642244213842608723e5c14303751d1671387451c191ece4d184328b371fec2cd4295852a3db22e7c5cf0d591df63be87b2839b3e8c7d481cc8f7b119ca1147bb9d12063c75847978f2e391c0c78e448f2f06643cb47b982aa05247354679831e))) (q (q (ReplayFast.packedGroup 6 0x43740f5862f1f123cba101c497240e42fc36c8b1a84030d4458741eb86ae0d4458641d786ae0d44589407780ee484c0eb820100ee1c8c516862f13e61f740f58a1c840301dc39181d704022844516862f145627cc32989cd1112221c25b86cd28f2174c8448f95100a137c26e881910620d2c33e867b17364fca100c1d713e601dc847854d143a28b431781eb86e6280a0ebc4b705a201dc0eb87dd188a2cec62886cd23e2484c60841e78f42181a03bc07701c1064632182491ea23cfc162820104ed01de0c881e700ee075c87790bb1e3205c41ac8a971496197c0f542018a5649bc907800083cf075c36f807783ce01da0f5c35909122a820f4c185132a11ca0f3cfc303ad00ee318803a83b7114438a41d786a221445cb41c58df2083c47a41b1a3464cfc10683a308c106ae0d98439036d065e1c68d6e83230d445578bc082df1b0c35c816e831711d470781991c0105e69c884c682ef0f4c38583eb265e5324288905508cd05be36284090a41057e143828b1d8d051e1138146825f06f41714035806a43441004115879e4b4c2df4113800e0de439540e584660c4206ecb5509b22d12048c09101b9037e041807b091503765ef84e117e5036e06d84e109aa2d3206dcb3709b22d0206bc10104020cdc3a7876502f103562f785ed010d031e0ed896e818b3f4c18340bd8c2a187434d40bb87aa16fa05ac735235d02b630b861f0d35024626c84d517d5004638583f10f322032000c0010d8a1ae4008850301221822008c001015a379c6b78157002e48cc6f785570872108468280111aa22f2c3b74011800202b46f38d6f1bde155c91984391a0a108410a8dd1000e0efc00b8379035a34d425a80111a3e485c20e8256815b00042c9859108c2401a000c0ad000246fc7e1807780ee2d42056c001096e0b442a4409d8bb20c02045c6cf0bb219448858ba9109a0c743fe91d506d101e616a928305e901de1ab835914b100ce25b82d10065019e19481eb04a1018e194898504a100ce1218b96803b135450c4005941613644ff4001803a208c28d801d1046001400080b500661eec7708e891d623c040728157038a1db43b8873f00f2387407b85a507b23bd47828039077e08947ff887f1146220c48888768067208c1b4815f032206e4078843500ee3be47708e891d623c0472d8f0500960ee40ab822502ed00760028001016a155c0d88421003a03541b1928300661e5c0318e7f1d523a6c723808f01ba1d4c100406381b2018c40e808f1d0d018e06c80c5103a0554773401d816a155c2108005036200041b481910f2e022c429916301b600cc14380c70e961d343a187910f7e1dac3948677003a0acc1fc806300ce118c0e28ea8803b00748b186770cce0acc158822504b2075c0c586872835022e05a82c28067065c71d4005800200140db401d9ae200746ef4005800a02d400081b31e32155c39483630d1e0b1418886b7013a080a002c001000a1eec7708e891d6214cc73d4005800202d42ab8369036610e406580cf087e10f4429808b0f2e00bc01981651e324bfc05d8e7f106e251c00283370b9e2eaa045c0b500020da42ab81b30872032c221832d10b60ca4394800525fe075c186935b0bda08da019c18f1d0e156c742402d81ce05d200ec55b1bd1001604c89470741000605a8001035a208c00281ab003a0fe40168191055500b63c08e1d1d62396c0f48e3c803b06ac0d68ef11c3a00749418780803b208c7588f011c7a055c06f808b018a030c210828709061a647704005822a02549cd8fc3031100060168001104600141558f61090a1ca2002c0b5005a0004411801d1c3a00cc12b84831cf63ac478086930d3205240cd80df02263c147708771044a001200ec10f012a4e6c05e8188800300b405a8557035e05bc0f380012332469420b86131ece0f9a000c0b5005a05bc08781af03ce155c210817100020d8c00e87a5015a1ca205ed0bb247502b61b180d7058a1a5405e818b0ab6065c70687491d364c0c01993450e8d007600e812f1ae23aa470687451d5a389c3a48e9b078600cc045826d015a089c149400190a605c48b1836903ae20047b0827105ce0c3440780bd0ab6065c0008e8c861b26044c1898d20da25ea0f3c0b5005a155c0f382ab933e1ca212bc1e7133e12348c141e79ec21ca4197847108ee3de20b7c557021e02540c49129076e05bc0f38479247642ec17d41e7821e4a348c090bb298105be21b939b1f4e095a016c02d02de1e0470e8e7b1d623c0472d814902261dac3b687590ea2206c26a918882df00b44118257081a0e44219414d8902216a016c0b50aae00b40a693bb0e5105360a6851526b1053605a8557005a0dfc42983f9084206bc8b180db061a05340b7834d032e0a1c063874b0f4e0d7a0a6c1e7029a065c14380c70e8e1d343a187bf0ed607147548e471cc20f0c231803505564d8a186c0db22c6214c19880db22c60c34429402d816a155c21081af005a1e0406a885301ae0fcc1b1916303ae0c3618681e687e704bc1f98ead09aa1fe206ac0b50aae035428dc6990e51035639480d506d11456162872885870da42ab872901ab11c423b885a805b155c21081af251a095c8c0825910a603541619163005a0cc60b7830d832e0a1c063874b0f224cec15841979c72156c713416f86623ab2016d28d2302) (ReplayFast.packedGroup 6 0x52b2129c1b104a62cbc0b98b3284a7423c391854d16662cc459586e90d9a136431784971f1e016441f85c90fb2428ca1842378b920e4ca18860683230d5c0c882ad03223f0c103419186ae00440d88191052608dc4888f2f109621243e8872d0542094c1a88b1b0d9a1364403819b161d0a862ac855701ba13e2129d00b1ea20614129835905ca47bc7e284b311561ad42b44237802206c41ab819105260db45b686cd0dd20a8411b870f1ea2431c2ff8b57059e125c35594b685431b3426c86e911f623fc41f88430fde1cbc25687050aba157c1e2822708ae0704966429387f22cd447388eb0dda0a4c59986cd09b242ac2ae855f0b0620ac854882885274d04424835903d63f245298f3f1ea205c47c18b2a833706645fa4191802206c41ab855905260a84797884d109e1f04397819b164a1b34137835906a22c8c528819116150a865938b6d0d9a52f2149cb3511ce23ac58f8b330dda438c36684d9107e42ac2ae855f0fde117422c81c1095a1c14100c2272599066e31c8f4303363d020c8c4f50321075e2e4829482e713643c44011a426004206dcf132215004606d8011040d03b637286cd1861036e06d801106020d5c52e87c503ad036e14580118562080433380ed058a51f41498717054200440b940cf86a22eb2008c46b0a9616a4067855909ea1c5c1ab80db1bd6004491d81a11cb2066475742a18a063f5a149d47d058a199c076855905260a840b9c2a306ae05ca151c3570f260d4415442a19e7e20f4150429381da15641f8854b29220a4c20482a285531bb456086cd0cbe1c4c26c884b109e1fbc39782a88563047c10080ed0ab20a841b642a9895a1724a43935a854714bc15442a18cce1c341248fd7032229a415086bc82e72d145888ac30dc605cc19d82a285571b4c12ac6e51861080610082071f860c32100c2db05560cbc86d80ed04020d5c0eb87b902e20d041584201a1b608042ac852903ae1ee40b88195032645b47dc879704aa37fa197c2ab28fa3f0c10042db85b6081c16d8f51061b0d5c15642db85b60c062a581e905650b6e1558f5128fa080610082c386ae0d4456042018dda197c38988490e5a0d5c86e864b04010ace1ab82b186a22162156c35116210aae1458fc306d909de316859a827b007c0de8189027a0b8a05ac649016a09da149c04d00a61f92076c03d242606c201ec0cb237e032c03b80ed0e4e3e8414982ad05560d5c01e8b4b02fa2b0c5a68aff16910aae03b80cb04063f0c0eb429381963f0c145c357046d03b603b80cb01da1c9c143cfc321b505f636686d9169903b60658fc3040e01dc31781b101960a1c36686e90e1e20fc3f7853f03a64e4433682dd0df2536407685c90e060c741898315041608342dd813d08de1dea076c6f91fde4cfc8d1828b073a082c0be813d01d90a2e37c933f23460e8c3f14287850e0a2c01ec03d240d0a2e1ab8b6c850f080c1ab8b54836301dc39281b084ab095498842578d9a3e3a11bc35914bd081e1ab835914a9080e29b81e88363032c8df8077019606c49e98fc30e4e075c86d835906ae18bc52f8f3114a5075e1ac835714ad06c603b80cb1f861c9c0eb8f190dbe05c411b82030362081c12b8359153d095e3f38706846f08dc24b825707c614243f6884f1e5e29dc1ac91f10d9a2afa12bc35915061ee45434237846e095c7978359154d095e424872d06b22a948718a72846f0d6453f41d781963c6403b81d70195081e1ac8a7c84070d6454a41d79f864a340e981d70aca45b43c041d7a2da062a0d8cc95184a3f345f940d181a2181a0bbc7ed109e1c1a0a3c5d90e3504e623083a88197081c90980ca82431b3438040cb846e081c03b83510272032c5e98baf17aa2e8431784d70e1e1e2441f86070fa24f0c09082871639032e1a8807701960aac5ce89171756176c09c817716fa41bc02b883f0fa21f643f793c3284e4e94090814681970d4431781390196181c149870e82731b5c3668b9e819701dc0e9862f040e14fc14383571622080c12b81d710821ff433686f927220fc409c81b10b925234226844524060e7414580cb10b5034637c80d08557176c5d587c5176d0a4e3758810827306dc09c9177093e19b437c939122ee06e436384a1019e032c34480308517032c06786f907460e7428987bd0416021a143c6f90a7e074c9c882d511ea4cf4a6c820d041611bc09e83b7090d03462e380d0846f1c9c03b420780ee1c9c103422b8dca44f2107cf6b075d081e03b87250456083c143417785b6009ca6b86c30d761acc29b8fe30a46074c2fd82070826161c3ad817709f5083e115820f06a22eac3038bad0d9a09fa115c20f045608dc136c35117a508de1a88b910c0e2f549998ba08457083c1a8860704562e342ed8f2f072a212c3ec8495173908ae303822b0aaa174c11b422b8c0e2e3c2e9835903d60e5c9b6831f0b3a2e22107c077041e08ac143826d0c5e0d445d18f31170908ae115828786a22eba115c22b04db0d445d5422b86a22eb43668b931f1e20e47899211107e1fbc42087fd0df21b944848b850ca218bc29b81d304da2dcc29182db0456505410685c484db1f043d88faf174e298c9b691b306ae1b8a12bc3570c962c3a121c8490e5a292211bc5db171e18bc79788490e5a3fc45cf42158fa24f0a107c20f0df2029a107c36d007a)) (q (ReplayFast.packedGroup 6 0x4a920c7cd43031e357211dd2ff0c4908b66ac8cd104c635d2108cf4f245905ee003837902f508360ac81571abd08265798d0683df01240238d2a839f49d469e81931a1d06de95c879482ef073c0d681ef041206dc0e781ad250605dc3cb4209839e06b494186a682ef1a140bb41fb896e0b4426241ef8e1614a40f7417781ea05dc35e41ef8cf235c20f5cf7b04a20c4437c945483af16c44a641cf801e06dc16282bf0377018c194863f0006018c128933d06221be40f741b78296003a0d8c06f034606a41f041ab83560a74941819682331864308811883574a0c07b419180e201bc285418d8cb217e20c0c6f51ef505f6366817c82f30b242d6413fa5060d1208cc4c1023104f6286852882331fec27e40fda4ca33440ce8d0e81ef48846b74027804e0084012824b08f903ce207921e800313d400040f19ed60eaa075d2b90ef100c635781810061037e37291df0e0903160a186fb049e51cc01580ea817b3d3c91d914d0262020c05d40ad8df60b8a04bc2492171004655282a715f9003e00880df001e0b1412782b2807f151c294400f8022003c37d803f0932151ca398f8d1e4e3dd41fa86db079a0eac1fb84af08ce0834267403f8022037c01f809702861c9c0c84097807e004412786fb0286003c04b9391036e06ec1bd801f00560aa47b080cd07d205b411684d1079a1d040784097807e004412786fb028606dc00f8178807f03dc0d4803f06ca037c0088f9b0d6a050c16f8311037a093c1598643204a0314138403f8022093c15980df0c8603dc00886fb0a7603cc1b28f9b0d6a050c35b86c505be0c440de81a9017a06fc2a8824f001e06340e780c526a609cc04b93af025e0c8c2b985bf041602b4226860903d60db40eb85610d4a00fc3f98fc91f09031606282290bd615ca07bc00f027e03dc07e878081ef04fc0d780df0022093c37d8143001e4f6c04a8117027a03dc899920d2046409405e86270c4618a49cd928d00fe046420a8c630b464bba07bc011049e0acc008824f027e00ac37d8095027a0cac00f93db0046033410880df0bd6218c07b913703f2198c7e8831d0aa20634321935b04e6172431381190d9607ac1b6865d108e0d5c3c9413f801e0a4c3cb40f186ca1e0205ed0252172408a05dc4990992132c37b8824801f037c393852f0022050c06f80f1039e07440d58641002204fc0d1800f0d0208bc2df839f0ff61322007c0f101be1c9c0d58365039e07440d880bb027e07ec0d18051002202f434185ad0452082406f880b0022093c06f8641002208ec0c1800e84771bec35b80a1027902f6320869b017a198c11d40bb8c8211aca1f80bb074108eea26865a83af18241b681eb0ac22bb43f841b181e20d940e880df002204fc0d181a123024cd404a93550c8240940d58051036208bc13d82a2836302b49ad882d1ede198ca0041ab81e204fc0cf825e80831bec020413f81be1c9c3198010822b47aca5040f1827e004406f8727022a03c409fc0df0e4e14a205ec641017a106208ac36924be3e3206fc0df027d03c6a39801081bf004406f81d301e23dfc91d878103a6004406f854723ca0b6c97f81ba81e3037ca69801081d7132402983ee81bf04fc0e9801101d6075c11d81151e9e037c0d981ab0891037e7a782ad01e206c49af80de855b3d3c0d9411583ae04543cb423b83ae0454008853b0f2e3d3c0db41d7a47600440c6811501d61e04394853b0afe4e4415641cb896e0b4449d893f03ad03ae075813f831a1ca207ecf6106d103ae07580110a7604542c3914d0f0103ae008853b022a161c8a680eb0f2e14ec2c384f109e64d649c882c081d700447f380110a7604542c384f309e245342ac84b106d20b3412793db056203f409f80eb25fe1d041fc823304764bec3c1824524ce108418087d303964eb43c741cb8f921efc3ae8775248e072c0a78e4086031ab486e42cda5c6093c15842a9a722050c37d82a8856306ec0dc813f27b5094e86382cc822b0ac41294073822a16ec03942a986f60aa2129c01102860634394857704a60044264805306020dec0db86fb05510a8e37d82a2860300440a1801104a615f40c8c1cf03a20d940c841b1886a06c20c8c6fb1f360a8c363819085b7050c00842ad8df60ab2158c24f00210ab604a824f055300ac1f7813f03110a8e0a182a1a2b63e6a149d22506d1037e06f813084a7004429d852883af0f0c39c41b18796122a0c8c4d121ce12f20c6c0110e4a154c9098143285e1bcc0c89451031a01f424c8bb10d9106462a992130e4a467c0a186f306ca1b2404290e7093506362a9939102860dec0db919f049e50bc379802b003e04f49cf80cc82ef03d40c691ae81bb05dc82740a98dde02a2008c011036206441ab825301ba2ca20bec5d31f1e3eac14a40dd81ba2d242ac872316962d3402a8b3681bb423c391854d02fa2d2c06e86911f1e0e4c42094310ffa075a129c357032200440d8825305260a84a5b87eb0fd21f1c3ec82a30e46176c03a8b6285470f8c32984550d42109c1ca8b6485430a84151872301b90a8e3ee872321b90a86055869716810a4e33586f10dfa423c391854d01ba0f8c14985db21162cfa149d4b70fd6163c22a803b06a21a8452e8b25163644a417285f481bb2d5406e868b16a5094e00883570322094c3918b3080b312b402c882b0c02) (ReplayFast.packedGroup 6 0x5cc44540858af21864004804d0c42014c2b2844b0d861ae436d8191009e16342c78577243225544a5894d125e00962e685ca801710bc0c88053009e16342c7895112c625b458480a48013002400586b102de14a2004c009004a069c057402581e6002406b8085001600940498095155a1d9c030825f012a45d4173820d076a001c01c869924520adc6ba8db51482005c10d92cc812b0a9434c809481e7009406b8061076a002412f808500161d9c00380390d8a16342c9800f05ce024c17f820d22aa2ab40db8adf056e290410d81ad00264b3206bc0850012002c2c685930126035c075d15502f5035e3628210812b1b1417f922916860b32049c36300110216042800900660a94362869906c60bd45c1927f059902160058009004a01f41b18b8280fb001c1bc904b00661b142c6858f060a0d8c93f8869136e26fc4dc89bb094617341f280170546348c6c481271b6900ce362858d0b26003c07e9155060900965b38009801200941b281630d72069c09440258012002c30c8611004a13d494785290a8a1fec394402586d201f4004800b0c461634308858f063a0bdc1398093004a0c943bb8261096600cc4c689891512402a019c6230c2209cc2c6800706f24c7c07540258012002c30c86230d8a184434d833d004a0214914926b0065009600592170049024e311861104e6001c1bc858d04f5021695792b5021501f600486c50b1a164c006824b04c601f410680850126139c1084093841a098c2c7858d0be2172400587850c16485c0f1823502ea056c2c6858f0bee0f3c12c8263049617c433b80070072024c93d8d5c810b163c2c685f10cee001c01c86c50b26003c17f84e7046a09642fb9289079e063c042804b056a088c94a8d5e810b4a446b2407d801a002c03e817a80ff181c1a7898880fb16342c792ef0c4601fc308800905ee09cc0b284ee804b044c2934009804a002400586190c2202143fd8119232e01f434d8551034603cc16d407d8d72186436186230d8a1afc2c686110b1e1ac428592ef00fa077c11a822f036249fc00792fb04e64a0408a855112ee26444d7860d136902160058b7880130da40058025010a12fc1da86190c2205b444d80890ff61a6c08c80091b160254138921b046607c204ac0130c22186434d80070072188c362830504e6003c192822d029e4002044d2690c461b14308830504e6003c9148da91b12454c12e8976810b00941ed850b045e002c2c7858d0be20464977917a804b0214012800b0c321b143088529263e14041b281a705ea0eb40078089012a1a6c3b482da812b48a46918dbf1b6a035c6ab408586d2002c012852f0c3218445bc869b08f60532012c00b004a1b142c6858f06ca0bd4007923101c249fc4d889bf010a26e2012c00d0016188c362858d0b1e14bc98f81131fd2073c070802505ea48c4973878b24fe26c4042c3e51375009600681cf01c2021431186c51fd209242c7858d0be217242c9831d25de01fc1e78723023e2be401284e72436096417386e1052634f2012c6190c461b142c686110b1e164c1828273105a4b9c3c592e3004a1b5442384470cae19744fb4085a4c2343a005c5790aee002a01bc58d0b1e2dec08d400b8afa00dc9418565001603f45818df50e4e48a201bc00b0d721b0c2c785910aca132c01b8095055e08741d89219010a08244f740858aca00dc0058085012a16442c786c30d72132c157821d076248642c693b912ca1b1417f8206812b15940898300810b021413c40378aca002c581827501fa1864308869b245237d2005c00b250609d400592170aca00dc311861104e6021617b922c806f4b8c0da400b8d721b0c362858d0b261ac401b829d039e1594290852d07f2002c1529155060a0d8c93f87270599002e14e81cf0496001c1bc86190d8a18443588263010a0bd4581869b0426002a042c263053a092c00386190c220c2c042869b021a002e9148ded1aea348c0058d56810b0c2c14e86190c42188c2c6858f25de0f3c222829b24ce06e201bc6b90d8a00dc1b18314806f1b0c35c80370aca132c04a801304921564003803906f21b1435f858d0b1e164c3588b03053e0bd4109815103f20c1c04281ef06ea35cc0cc8d2082a3001c1bc86c505ea1ac410986110c321a6c00980390d72188c35f858f105a49fc03f815106ea35d46919241033306643ab429f806e025419486b90c321b0c31186c50d7e1844358921b04e620b4971807d053e0c6a08dc58d0b1e2e2a01bc6c30d8a046c01b856503690c0636186b90d8a1ac424942e38446160216dc6b90d7e06a40d3878c84370b6c113821b1b190b6e6da82191b350b362c6858f137226ec91189a913790b062bb821f8ad637ba093c21f024d0ac6311861104e6001c1bc858d1b4a37cc6c289570ea90ab600380391ade0c9c6d9426184ba0984669414f829e052468542a3829e055468a425f84be130c53a421185fe08420bad4471451056e0ad8d5f044635720add2b1250605d415140b38432085c6ce40938496001c01c92f30546147c0ad809301660e7c12f9000854734c42ad8d328527005c9308ae32561002e252800a84f7356425186dd096508b613c80070b1a08b2138c00706f218442c9823326c1098e00b8d6901d23572106c20d0b7235b212fc04b008a33f2125c007077a0efc6ec4249a53e)))) (q (q (q (ReplayFast.packedGroup 6 0x14b42ac843126f2032a034cfc306563c9489481f50c2e16aa02ec5d9288d015e0a09129085501161d28410806f14b401b8565010e021439285c9009a1594296870b00720174040800700061724941852d0e160b6402b83f1008a19d202bc04d0096015c0348f2c810f4a0c24c84cb09921bdc1e785f905e202ea042c7250107156401e40818a22460c04080830319011635d81112576020c04085f90cda011422240378a5a51cc29684310ab2032c39285c9009a00e4328804b008e00da03ec9d506ba269a02bc9ef13f627b402b89d880e73eac9ef406990921cb4030cf8f0dae1b34505405d8ca2012c01bc0370e2501362ed89e71412015c50b404b8dca1792023c3290f39011603983168073291450d89eb00ae283201bc8490e5a3e3c13386d7136100d6328865d13f100ce0de80ac804b3c1c107401785721f82009c265018d003606c80c2801701b428940098f6e1e5a003c007004a005c0b586b90c3213fc9b584f507ae50b44b88728800f00246f38017000e00e41bc86c50b1a003420e80331be6002c92b928305ce004c69a8047026a0d8415882f71b65002e0048df3000e0de420e87a907f2379c00b86210c22163c2c88d1f001612940a9809901e2374434c809109d60172019c00706f2002404a400d8012379c00b8007007200346f9803524ae4a0c17380131a6a011c09a8032806b00246f980071bce005c68f800b094a01f401a8ce507f6377434c8365195e1e149c14035801237cc6f380071a3e054c00583bf002e483c97f8d511a0a011401b869906ca369402e8db3044a00d201bc017228e186430881c6801b002400b86b9001a347c3d69256801b002401b8ce5000e012c1fd800d1bb9012e0048de7000e129401b8ce5033a276a01bc58f0b1a17c433b80070012379c1df80170072451c97f878704b20b14682805d1a3e36940228153056a088c019c3651b65009600b8009000e0de45818df3058200943d4857100650096003801700120094672804b006e002400b93751aa20654042404b8012379c00b80071a3e129403e803787f616146ee4025802e1e1c00580070012379c1df8559002e1e1c9078d1f200e35442528101032604945008a0b0f8a1c8408f4017802e01b4038802509fe022200bc0091ade005c0258025000e0de427a92f521ce12c401b8069010e0f5c3d480250b1e163400490e714ca37cc0fd8ddd000e018402685c106fa113c1fd89f504763392034c007001229946f983c1007205140b3816d02c2347c6d98d3501fe089c0b44061809a001c2c6806913d1013601292f5001201346b740378012012c01290e714ca37cc6b78017000e0de42c78591006e01841fc87a90b5a11ec04c814502da0eac6d98dd1044e0b1a030c04b0126009400490e714ca37cc97a8d6f00c2013602692c3015d024e004804b004a439c5328df30b1e163400383c125ea0de435c86c30d7e1ac46358c6712ae174418482e7128600246b780171416029402640618b1a163c91f404b800e0de4004804b083a0fe4012858f0b1a024c0fd92351ade379c00b81571bde01846e8809109aa129417c8d1f242e02bc9418123143102be0048bca812300240038037058e1a641128da4810b17044f4404b8126012c042406986fa28da025c009004a163c2c6809303f648d46f38def00c2001c35c86c30096135425282f906fa347ca348c888097001c00480250b1e163404981fb246a35bc6f38def00c237441b5804b02ae005c1e08039006e1a646d2822500d21ebc3d58383012212c427685cd073502460498009004a163c2c681fb246a379c6f78061188e259c26c81ab1415021600480250b1e16340fd92351ade379c6f780611ba2012c0ab8017000e0f0401c86b90d86021403e877d01221a6425282f9099a369468f8221044a3d3c6c282e7014b0bdc1564093812600246f940938012001c1bc8093012b00343d44093801a009400492350ebe092c2c7858d0b2235bc6f38ddd002e055c0499319079e3fe4258823925de365c05981ca8127002401284b705a235bc6f38157002e1ae43618093188a13340d580f88127009425b82d10012001c2c68c5907f633943678967053a401c8288c50811310bc0c8805300a2013c004858f1be6365c6e8896703ad02162c7858d0efa2ff45848c00804b002410f802480fb16342c78be4804b1c9c012404d8012065c8c080f6804b00942b78033801237ba012c0090b1e16342f88df30b0e1c942ac92290a7600f2005c58f0b1a17c400480071bce37cc68f84a5006d0026005800906ca40d2005c009010a002c0c88053009e1ae4361858d0b1e1b6c27b921912aa252c4a685cd1be9002e01280090042002c93c8032804b00242c6858f113a223c44880250d9a402c37385cd09a647ea019c00900da01ac03780710c461b140db833d01290096217819100a6013c2c6858f1102227444788910b9a0292005c0850012064403886190d8a1844005928f004a003c17a80330d360222012c04d00a6179c0c8858d0b1e22744478891004a21e2005c009032201b4011806f0c321844005869b00fa04b4362858d0b260b141b181f680fb002404286110c320644005869b0b1a164c075807c80170024217808500da01ac026804f00de01c4311800b0126003c7be81b3012b143c2d940938012163c440889d1122) (ReplayFast.packedGroup 6 0x176c4ea89fb0c5e0d2c7cc80431e62289200fc1390dae1c9c03680c9029e00d40a091b30116134c37280cd0a76074c7f3814306f605c400f8033063a037c382835d10560d1c4e540cd80da011629881d31fce050c7c6837b02fe0e9402280cc829f01b43938725019204e44eb8a430c5e0534021834b138105364fe8373144d05161a7898e828304ec02b40c98a720e9a036c72700da28f43c581390e4a010c52285e3144901b609c84f309e2134c36881411476274c37386fb0e4a290c0a2808501e63f7438785c916120d7441f8a3501f21fbc036853b03a604ec0a187cb0e0a11943e680c9063a191c11e41458e4a290c8f290b51445050626981410f12181a0a0c13902821c9451f86e5028a42d4510414580860d2c4dd414189a61e2209fca050b9243dc4d8834b1f86271a09cc6fb049e050c99e889481ff15942bc857d0aee03fa09bc5d90c6d01663668058804300841a140ff804203fa078c02101e1002e010800a806300840184135804205e2000c021000104b6010813881ab008406a41298042102a066c021019902ee01080ba824f008423c409780421102038c021087501be010841e80db008415d406b80420f72029c0210765014604b91a4809f1364374802c8047167c40c40218042003c19481bc8043013c452802111321944317802302e2014443981850d3a2212028c06d00d601bc03881bd065204a2011c1bd06ca502a010c02106ca06f2010d39100a6014444280210a8e2202010c021037e013c4528023111642c443d4051809e229437590b510f5008601080238a7614fc29b888110f222140288891113a0e541f1907b10f5008609388790042008a093c04f114a0144448900910921c5c2a588750e3e2212011c8811116013c45280511122402442587d90dd60e547a6887a8043008c0108547049e0624a0540539122014602980510cc6459a027c06f00e2049c439806d00d6013c1a28129869621aa093c2dd0dea40ea092c653291d048e1c490ce823f17249f7401d85f2007208dc65307be114421641198fa22fd208ac00f01f1001e321800682273ba41778e588223010c00740578566015a086c4b705a20432078c56701e104365018519172e3f0c1ac8a8c81b30364073842c81ff002c2c340fd93ba03fc538835101f9042e09f804681ff0d644ee40fd9f862dca016c7ed0e5e1f6c808855f0aba00b47fd40f993260d3c1a589751322019e0338047250603e2045c61b03a6264c39389a50c5e269c1a7834b011625d44c8936d134103e619481ea81ef09440ec81ea8097012c50d86e9148903ce36691fe81e3158c00540eda3222882075c5c90ba604da005c5790015038ea2b8814804f28644f48a0b0bba27ea003c007004d036e0038176816b001c05a40d3800e034a05cc0070171035e0038406818f001c39840c3800e0e3a021c007008502f600385048177001c25d40b3800e1002057c00728a5028600380a0815b001c9bb40a5800e0a3a04cc00707f9024e00383208113001c0f24083800e453a030c0070c5500de317948c801700dc034800b0e4a148c5138727144a0224511400b8e4a026403480370a46024c2b2800b010602b2005c72701262914030883f10721fbc7de808314363c5c82785c9106a27f4336933f0df208fc2e183a3073a082c00580e280c301845214093941a282c393809281331c9c2b28069006e0264052824f015b012c85a40a5813202941278a1a814b001c36b8a431f1e20e47de883f0fde1f4452286e909ae413c78b835323ea27f441a8379147219b43228fd727664b8ca1f4099941a282c049c0ed141101a6392806880931fbc31786d70c9e4ed41a4878927e6174c10b804909c619ec074858081070aa47f340698106013609d800e806f1c9401b852d261e01a401b804d0a5a024c98783790aca1c9c0258085012a20e4789809900960fc4222864d0e25026601a8713109a21243e0872d013202147f8409993b6282415e89ec81274c3c0498a1b00d314c40344093941a1b5c4f583790126291204ac70f00c243aa049d46d06a50216317863913cd020651185db0f8a285a026c7250a5a1564026407d86a20d6453640698df647e202bc85712f20d2c4bb403993920d2c4d94031a25200c201bc7270a5a00dc08e80570072176c4f38a09212a20fc3e893c328e6285a01cc057006e047429680390e4a2914506806128e620fc10a8a1a8073001c02b80370a5a14dc01c81e9250604749e5933d06521be418881fd0096018441f88390fa23c4c7d18069069228549e18a0680d31c4404293e900f9015e003852d0ab2003c218804301950136a39803c8073010c05e4037808e020429687250ab200dc2ed8a43137a1b949bc8a090bb643ac4f3906f107e1fbc87e88971126013450b848f09ae4e94175822700d100de040852d0e4a15642b280371382018401c84990df6132c8fc8ae7000e29142348b2d030e015c41a82fd147d00e6030883f0fde283444f88a3148a00e450d85e10dd2123c26b90fd05d601a66eb87611ad500de296803701021594044806881230bbc727408980c2021e06d883880d3018441c8f13108220144df86512682286424c86fb099647e4034834b13a901a600383930df6126423482dd1e56061c181805700d228f418986eb280502164f48a45143227ec0ed8a3c8103)) (q (ReplayFast.packedGroup 6 0x3844d88455013e27041e48f98813f26c406c89b30e4a1c8c07089bd1f3202ac32589af00aa20fc338809f1375036698489af0e4a1c8c07089bd1f321b344d882f9162d0076424872d1fe2180436b884b0fde21343e385590cba219443486e505f22b4c1e49019003a09ac06c84530401034e09c80f881733b3c76b82851c6d02c634780d2810f03c409e407381ea02e2032d49b148900de01b92e300ca06fc022800e80cb019473f81a91d11019601b92e300ca003c173831f065209a41b481a91dd63b840838e7a80cb00dc971800f034a011618f8329084900de01781a91d120114017928324ae0b9c0398065006e0a4407b407386ca00ba032c02f06ca00bc0d28310806f065401b4045808a064c0ca8dfe808b39140ce8e08807708640ea82ed0162202201bce031c2638240838e14804f00ec0138631006e05345064037823e021c0138fcd144a011407c8065006e17242e980ec808b009c043811f1f9a28940228065902e1cb484a8034808b3f3403280370b32287c2e4898321ee3f0c4da834b1395009e043811f008a009c039811b109a21243fe872d00ca00dc84a813e82371b94329871280e71c1c42688490ffa1cb484a897f06aa1f7c2cc84051361009e02286770076021c1ef8653023e18c41fc8a0b004e42543d880730e52210441c8a370b921f043e387fd1e264d2c1ff867f06f2007c08d898d04b618f43518f2c8237194c904811b145d011601d8a0d007619dc3948631010e194c33b803b023e425442087fd0cfe20fc3f78073148a177c022883882370e4c21340458ab220d4451889f148a080c0e989d7008a046c50d80f909ae4e949ca828d279a359a01dc03b07f203fc29740738c6201cc84a403b8e4a00ec0438a0b212a20e47de84b70156413c512881f143100ee043811f00761b4439280e105f2426201dc6cd0f4241bc50388410de219ac01d4139a32226ea043c9fb023e04e44f990e310861cbc04389fd028251ec2a989ee828327ec08f87a113ee021c84789fc810f27ec04390e2827327ec39289fd0dca1b3408f8631027227140a780f90282523440c87ef0e060d2c18e89af069e094416a859f12fa07cc4fa414f93f6047c1a7835d069625f48e989af26da27d20a0c5c90ba646444fb41399f8625f48df8355135d047e228811f13fa0fe43928596823f114408f8451010e27ea08fd09513d9046e2e491911069040608d811f0201046e5068559096213d4451889f09b21ba4300863b0c5e046c4c78a43144e14a4162805920fe41ec83e8edf02aa0eec354411f82e2283424786cd09b21ba4387883f10721f443ec8fbd09524044513818513ae0d2c8a18fec823718ec31a898f14723d449b688ac820328342478559096213d436684d90dd21c3c079883f10721f443f784a90e0a089c08d91ad020604046a6873a8237283424784d90d9a1c3c41f86e90fb20bac2c4858b147228fc26c86e9023617242f48a430c5e03ca08dc6f902360e4c996933f148627f40558a0c8237125450640af8236285c0118723143500e632f80f880470e2c0118a170072272450c80af01f20d7411588490e5a0d2c4d9936d2016284a057c0af023d00e64e483870046285c07e80390a2e03e201cca1913920d7401c8a130daa08ac23f8848807327241a7834b13024db44d94023807227240118386823f1b9450790b513fd046e4e4811b14360d2c08589b282370d3c1a58981004626ca018c2e50061008e50c871100960b549b68a130c5a046c2ec8022823718bc17386510e2221f443f8a190096176418f80370cfa078c074814705a60f0c17140e581be03947e18ae881cb003c4e040df85160a02060c551270902de39280b701822e9437986730a6a1c8c25b8b87177a1b3406f94ba81831c8c05b80c1285e2eaa060c45b0182519405b8bc5175a1bc40f340c1816e50bc5d19213175a2e1438f8817029d02de05b87230bb627549098b8f001e01f48e68297178e030480587c3023502de391872509620fe49098019016e01da06fc6310ffa00ec0f693de819b03e407280df159e2b5c366811f05ce033456584d90dd2233c465855f0aba07040e18139107e1fbc38284ad044e2f3209cc0df037e2b5c366811f019a438c7c7900b06b22b1456a8ad1148e036c162946121d20002072c0df159e2b5c366811f019a2b2c3fa87f30fde1cb4256900b06b217240728ad0823f2b041ab80f881bf037c3938ad481bf033407c8acb01be04e2066c4b115ae033456a862f02822b3c5648ff100aa20fc41c87ef1e26054c56c86e50e0e047c80c415395ae033456a8ac902822b3c02a860709c21b340a88b17158d05462a783a6829f1b34348817d046e0a520a0cac9019a2b5409c865115ae1b9436690b5159a47942988499158a4254420883f107220143f78f131e5a1bec563815d0b6904e63928ad8819b03343938ace81cb43dc52340cd819a1c8c56c40cd95ae1b940668acd216a2b22066cad70dca039442588490fde1cb45648ad70d9a2fe480c910515a2172452390f70199039656b8707158e12743bf40df84864d02066c2c301f100762d087050da626c2002c10d003a0012045c22901c901b604591bf00d9022e590835713b501b65b8835113b500d601a84e9172900d68df8b391f860d5454540338dea23d200fc24f029e01b439380c9003e) (ReplayFast.packedGroup 6 0xb54317802700060d3c04b897f1096027485a84b31306191425580d8804f008c00e803b004e00641a7897b063e4db40f1805d13c500ee3178023003a19dc01d834f009202bc04a8841107e1ffc3e887ef015625fc036831f26da078c09b8a0481570b5403f4049807618bc011801d0cee025441c8f130092484c5068097802632c40e280f8809300ec3178677012a21043fe883f0046025c05b80130156227c02440b781921ca2059d36d147102ae0098a3e812f042c00e403b8c5e008c00e800305aa270c4e390950806210441f89cf0ffa1f443f7807f015e03ac01d80c3016e048c05f897880ff4f0c2bd93a48077275c37286510fde21c443686cd01d603cc7d6948d09ca1c0a011c34b0046181c01d8ae900eb1b9419c89c6807700ec8cf89c5015e017c037c72501c1017e05589c68077054405786f10cd6099c41f8c83138d008e1a580230e4a00ea011c34b05ce2ba401189c680ab14ec0a1801f00dd00ee02a89c6804719dc00e834b011a1b9c2e9858b0da61c44394800b00760ba48b58023012e017a01dc5d31751004e37286770c5e00ec03a8333069601fc00e936d05aa004c2cf8a3280eb0ccc01d87110cee212c1a58cb1003a01fc07c8329056e01d201dc62f0d9a18142e9862f0ca21b9436687b51f2a1fbc9ff93e703fe04849f982190772056418e80cf019a0d3c059834b007603a400e8fc70b020b5442e90751119033636687ef27e60c747ca93ff03fa174c19986510199033e36687ef27e60c747ca93ff03fa174c31783330dca19440e680cd866a0c4419f8143004501d61b481d30e51013e7e18010809b0ca41a2807906d100460278a91009e2634007804d00221b7c1a88a6c809b18bc7f888391f7a1b5c8278a8524262afc903804d00e901f6392804d0079013e12c80ed237e01f4027407580ea2862065c6f512bd01d6067807506b22a7203ad0bb01a50196032813b0095019652180cb01f216540328a4505ce18d436a88a3113e071418f82d5147e078c2cf864f00e9032e2ca8065148a0b9c31a86d51146227c32a831f05aa078c2cf8075828e0b4c13b881902b20f0c29240198032034407e4019819a00645c0807516fa2dfc372871310961fbc36684b101961364382831d1386002488d90ae81a301344e140cd80322e0432e865f0cae2dbc06880cc80eb01b400c8b8100ea081407e407580ea2dbc36b8019170215441d3827f0c0d01d636b8f8f10723ef48278b750086003c4e14019938601d45ba8111023e484c07e8b7f00ea2dd42a68b7709b2518400c84830ec63bea03ac13901fa484c5b781170a822ddc5bf8059892e3e143f487d900b245bc03a82368273154c08bd461022d047e2ac80cb8196270a08bcb7f0d9a2df4909862f16de045c8f880fc822f1b34a1780cd022e1c945bb41018202291208dd00b1f1e321a030c0610ad900de0d08036822f3e3c42087fd0f8e18bc22a853d0c060e62089c9d9004e27e2083c6e70b4103fe11881dc81ef03dc2ed40e39412009c03640b38ca2038c33d4097a3d214c404b80b281ef009c4f440f58c5e1c3c421872f10821ff422a8125293a2c5c2b08225078e136ca3f40ed86aa3e6204bc6c705be045c04b40b38df602ca05bc0b7019903763398f9e81b3010c05740b987a20382048c9df004e288a03cd283012206941b38299034e01e406c80f9008e003a048c1a703a6050c185830f014e003c0518f4f09ea001408940798122003c194809100f2003a048c1d306ca02e40a1830f014e028c7a78090817306940d38367053202e407c4091800a13d40488ee281b743bc06d90bb21ea067c0dd40db8652267a06cc15f1c5a0a0c71940d386ae3e62058c83f10963c72054c7cf0fa23c4c41f8f1c8147003c00e406f8df60a82030c2ef05e63aea009c7732472176a005c0ff0e510026393810d06ce1c9c06d82c50016002434c8735104602c4961802e8017004c00583670152062a009c2c525c64d641b380a90371002e005836701524f22005c3672586002c81883672586002c08782bf058a0d8c34286950d1e0284007806105ae3df417f801300de14ba030c0a103c2028c03040a981e2036a04fc34b0039023e3d1835a809f0d3c4ea400d811e055c0064039809e210a016c4d90059007600e89b5007226bc04f89c11f3203744d8409b8e4e038201cc01d136a027c4e0809b1f323bcc3e289b30072027c4e090090fee26ea04dc849003a26d483889b0803b02a404d80e11f321b3404f89c10dca0074210886510d203644d984d9215615742af80ed20121c4c2fe80f30cbe172406940ed8d9a212c076884881b302a404d80e11f321b3404f89c10dca0074210886510d212744dd865701b240247a290ab109621242af80ed8fde1cb4871858281b3026c0708f9909c226c2054cf990d9a027c12a89c08137026c00e89b11f321b3404f89c110ca21a429189ad212a210441f88050fde1c9c4de8205136603244dd878927e61e8483984e308be160204dc09b0e4e26f204dc01d13623c9c4d9809f040a270200ec9af015226cc04d91e501c2027c4e08f990e0e00744d8409b9f32027c4e089af0dca026c4d69095136102a64d780d91362027c4e08f990e0e135c42587d901522d1c4dd40d9813e27044d789bd004e26b406c91e513663cbc424872d04ae3e6206cc9bd135e))) (q (q (ReplayFast.packedGroup 6 0xae2f480048053198c00240278c7e0012012c7230009007e393800480334dd41b4401180224e7400c80dd035e0d02008c011237e045200cc3630012003c01f8a308023484c008908f0031005600a8844803309f40028019009e032c1538725001e3f0c086897d02fa2622008c00500321c949098c970aa6043400780a31f86004200ccc970e4a04343ee9213000a18bc32a800f01461b641338fad10821ff409289fb13e200e42e989ef233e27da008c27d054e0044430898110ba25f436980f4800b00142ac801e800b00ac00280770032004c2ed9213004a0d440148059171900668df8018800b00c40028027189500a6007835106b243c45d54027804a1f142ed4025800a00d40028041173a1b7c7e18b3f06aa2a3a005c5590e4a00f40054019801e0014504400b8406004a002c0190922001402892130dae002c611904f0a7a1fb431d8843153601247e18baa801704ec01285db003240540df8051287a50bc2a992132856093c0a186c129660b840054019800a006463c813b049e00ea00cc051000a006437a80a7004d006602887dd00510016028805500a60b9c00780190fba001200cc0190bb6009436b883f0fa21fbc5fa82ef27490066173800f00aa009426a848f0bb61b5c00c870f05d618043f4900f1445015637485da80a7009426a848f0dae014c02b8bf500b61f5c3f984b90abe01548a1405b8e5a006441040578f9e1f4439d883f0031014e01284d5091e1b5c167805300ae016c5fa87cf0fa21f543fa84b91e72052408480e72499016e26a914302063fb456e87d901ce476a02bc4d50abe44c43fa91430231014e012800f00a6015489c87f50fde01fc2ed4053801e009426a848f00a21f3c3ea805280ab009436b819a80a712e4099834480a32bec01240498dae441408d834b15364db45a54041866600ac1a880128063290c01891bf04d900c6521835716d500ae09d80291f860a1c89d402982760c62012c025003f00a40e9802b002614ec00f81431fce0dec062402b8e4a290c101824f010100a603e802581c20d440128fc317790096555835901c1002e52d824c8013002c392802b0fba14a401582e5006244a4000800b24261c940248053001203ec8ca80250d8e3c8c1294009805644a4172804900a600c4014800b0dea049c02a8371012600fc00e800900a20cf407f8040801301ec963836300110156a5c932e809300ac00587dd0002484c0488fa10002044c39284830172376c776808501f2198407181c905124102015c00b24260d9c0098553285e1e7a005c3630002002c0158013225200fc518801d1f864da4030403f85ca00048b6812b21de42ec2ea402b80560154070402b8ab200043944009863e0074098806080031c8c1b38727001214bc00082c506c600ac09d916d00ad00ae3ce804880130d9c004899f065a04d2004c05d028600fc320802b08364694004806b067900ae162836725c64d640d9400980ba0d9c15f82cb058a00fc06094510a8e190400486132332105c20d80a507da0dbc0d981890056043c02d801d26d201061b18060807f017439382bf059214a4319803f0932060c0a1804080bb1c9c004872306ce004c0008ffd0a51016e1b1812880831bec5d8804109a20e940974049849e015a01dd0e5176d009e0078a16804b0ddc90a4023931a260c3e28980802b3f243968ff31f09004e057800580260054002872702020382002c0150026001401180650165008e00a8aeb0027004c0028067002f027c0034013800e00540028013002e038400282b7000e074c1a5814b0039005e12282b70ab20d2c00e83290e520da433490250a2e06a405a8ef08027001412282b7002a12c4003947d0026038401386430cd2409400b803b003a379428b80bd0aae02d48d98023004a06fc0d0846d21620e0201dc34b000d009e00980150e51004e00280070026074c04f8023848a0adc022866e80270014003947d0e4e074c15b80f72366004c0a58318800b001c01380050076262c011898c80770d3c00340058e4e12c400a804b000a009c02b8047023a1f7c24786d7015212a2013c0151571006634f90ec802b001c085809e800f001c4ea8015004e275a003c007013500560378007802a001c90989d6802b27544e280151396001c4eb8059015e534400389d713a6467c0be8606802b0054057801900be274a00cc0070e46275a00ac6cd000e275c2ac89c705f22c5c4e986651065001e4e386d7009242d44e58015015e09bc24784d5215602a479c80b113a6129c22687d906f23d341c9803b003219041f58007083225e49719105292620e48c589c48077271c00a80af00921b5c05887d91e9a0e4c8558f39089a09bc4e990b51396243c4e283f10a96016a00ac9d5138e1b5c00a89c501de1c1c00c8849000e1cb48828978802b00ec4e38049216a272c24c870b0ab2023433385431e223c9c2978641002a028405d403b8076012637289d4800f001c4ea403b938e1b5c61889d2800f001c013c07513a5001e00389cf0c6a0b1401340078dca271c85a89cb0e161b343248259011a00ec4e28099000e091c05883eb257e02bc2a18015025900ee2ac82f90dca1b34383899d109602a43f7902f224e15d4135810505de023a013c559138e0be43728ff101e620e42e48f1307421c1c4e240238dca008c00e8047023a) (ReplayFast.packedGroup 4 0x36421872f10723ef442087c7003e28fc00986f7000e004407080090052002c5138001006a44ac027844d13fa0e4c1f180151766141c2ae800d0851007e522801f1472004407083e51419007e01082810012009c010898f0c76291437386cd0016289c001801f01c21c3c41f87d10fde175c50640219f86005c9b68fc3002e16bc51c88b90033167418f400b8032002c52280090002283429782f9004227f402085c9007e12648f38056807f2914009804b1f8603cc31d898e8043006400580e10042040450d40218032002c29783eb148a283417c86cd01c20024000849900ae3f0c01f898f01f218ec88282410cc2210441f8843100a1fbc397855d089a0b7437d8083060600ec51f86e727ca041c211831d26de16da00cc01900863c9c07089fd141a1b5c52282f9004242644f5402180320fac7ba40198042004a008c009003d002e078800a8013016400980111e32002419480190f39016609d8011802e004400e8fc306aa037c155898c808714c4005c00b008607a400b40578086005a02ac13b002d014e06b860e802f003c00b402b805643da008c6770021001606d800480030004002405198c60012027d32d0009012606a800480830e84002403f818e001201ec5a7000900ee89b8004807302b40024035a6b60012018d0250009)) (q (ReplayFast.packedGroup 3 0xc1948047063e00041b381d300f20744026831101161adc99d81d903d6001c03180390062014c01b400782c6009c024803d00a2006c8d5400180d2003c194831f06d20004003933b0e1202240c080330e3a021c0d681d9005e45540228072800f0ca41b48001063e4cec2f9838500650016003801305ba00148df801c800b001c009835523de001c00980051f86008a003c24f00a90016004802500162914366801f147e00440038fc3131e4414421800d01ca0024000800305aa0014894807100760bea006c0e1148a289c50d804b0059001e0038145002e007c51f8009005628e431a900b002e162400685c90031) (ReplayFast.packedGroup 0 0x5001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28118 : (runProg 6 (evenMask 217) (s28118,get4 s28118 0) p28118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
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
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h30 h46 h47 h62 h64 h78 h79 h91 h95 h96 h106 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s28118 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u27 27),(R (R Z4860 u78 78) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1949 u46 46),Z5698,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2724 53),(R Z6745 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4016 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1132,Z5142,Z1132,Z1132⟩,⟨Z2072,Z5797,Z2072,Z2072⟩,⟨(R u128 Z2890 128),(R Z7339 u46 46),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4374,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1337 u94 94),Z5299,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2295,Z6078,Z2295,Z2295⟩,⟨(R Z3073 u64 64),(R (R Z7843 u46 46) u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4759 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1735,Z5531,Z1735,Z1735⟩,⟨Z2498,Z6378,Z2498,Z2498⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R Z4878 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1977,Z5720,Z1977,Z1977⟩,⟨(R u117 Z2747 117),(R Z6914 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4046 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1180 u95 95),Z5165,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u121 Z2128 121),Z5828,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2917 57),(R Z7464 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z459,Z4486,Z459,Z459⟩,⟨Z1410,(R Z5353 u106 106),Z1410,Z1410⟩,⟨Z2347,(R Z6158 u47 47),Z2347,Z2347⟩,(R u128 Z3298 128)⟩,⟨⟨(R u79 Z733 79),(R Z4778 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1802,(R Z5550 u106 106),Z1802,Z1802⟩,⟨Z2599,Z6470,Z2599,Z2599⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3877,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4898 u78 78) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2022,Z5749,Z2022,Z2022⟩,⟨(R u117 Z2782 117),(R Z7049 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z281,Z4175,Z281,Z281⟩,⟨(R u96 Z1219 96),Z5194,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2222,(R Z5863 u124 124),Z2222,Z2222⟩,⟨(R u121 Z2941 121),(R Z7553 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4566 u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5379 u106 106) u124 124),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u79 Z2437 79),Z6242,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3375⟩,⟨⟨Z771,(R Z4798 u78 78),Z771,Z771⟩,⟨(R u4 Z1834 4),Z5571,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,Z6602,Z2660,Z2660⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3979 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u30 Z1090 30),Z5104,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2052,(R Z5773 u106 106),Z2052,Z2052⟩,⟨(R u53 Z2822 53),(R Z7198 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4242 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5258 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2254,Z6006,Z2254,Z2254⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7682 u46 46) u47 47),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u68 Z581 68),Z4679,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1649 96),Z5407,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6314 u95 95),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3428⟩,⟨⟨(R u65 Z854 65),(R Z4842 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1879 53),(R Z5664 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2684,(R Z6662 u47 47),Z2684,Z2684⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3799,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z948 91),(R (R Z4864 u78 78) u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1961,Z5704,Z1961,Z1961⟩,⟨(R u53 Z2731 53),(R Z6775 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z175,(R Z4023 u78 78),Z175,Z175⟩,⟨Z1143,(R Z5148 u106 106),Z1143,Z1143⟩,⟨Z2080,(R Z5804 u124 124),Z2080,Z2080⟩,⟨Z2897,(R (R Z7392 u46 46) u47 47),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z401 1),Z4388,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1369 91),Z5309,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6094,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z650 u78 78),(R Z4763 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1760 u106 106),Z5536,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6394,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z4883 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1999 u47 47),Z5726,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u117 Z2751 117),Z6965,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z248,Z4126,Z248,Z248⟩,⟨Z1192,Z5172,Z1192,Z1192⟩,⟨(R Z2159 u46 46),Z5834,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2928 57),(R Z7475 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4499,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5364,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z6178,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩,⟨⟨(R u79 Z740 79),(R Z4783 u78 78),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1813,Z5554,Z1813,Z1813⟩,⟨Z2608,Z6486,Z2608,Z2608⟩,Z3611⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3882,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5063 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2027,(R Z5756 u106 106),Z2027,Z2027⟩,⟨(R u117 Z2789 117),(R Z7079 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 Z315 79),Z4190,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u96 Z1226 96),(R Z5225 u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2237,Z5954,Z2237,Z2237⟩,⟨(R u121 Z2945 121),Z7576,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4587 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u30 Z1506 30),Z5385,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2441,Z6266,Z2441,Z2441⟩,Z3386⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4817 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u68 Z1848 68),Z5576,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,(R Z6618 u47 47),Z2666,Z2666⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3987 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1114,Z5110,Z1114,Z1114⟩,⟨Z2058,(R Z5779 u106 106),Z2058,Z2058⟩,⟨(R u117 Z2836 117),(R Z7235 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4270,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u30 Z1289 30),(R Z5270 u106 106),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2261,Z6022,Z2261,Z2261⟩,⟨(R u57 Z3002 57),(R Z7724 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4694,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),(R Z5412 u124 124),(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩,⟨Z2485,Z6326,Z2485,Z2485⟩,Z3446⟩,⟨⟨Z888,(R (R Z4846 u78 78) u124 124),Z888,Z888⟩,⟨(R u117 Z1903 117),(R Z5668 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2693,(R Z6676 u46 46),Z2693,Z2693⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,(R Z4869 u78 78),Z966,Z966⟩,⟨Z1968,(R Z5710 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2738 117),(R Z6802 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4032 u78 78),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1161,(R (R Z5154 u106 106) u124 124),Z1161,Z1161⟩,⟨(R u57 Z2089 57),(R Z5811 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2901,(R Z7419 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z421 65),Z4403,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5331,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2328,Z6114,Z2328,Z2328⟩,Z3211⟩,⟨⟨Z657,(R Z4768 u78 78),Z657,Z657⟩,⟨(R Z1764 u106 106),Z5541,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6422,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R Z4888 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2004,Z5734,Z2004,Z2004⟩,⟨(R u53 Z2756 53),(R Z6978 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z254,Z4143,Z254,Z254⟩,⟨(R Z1206 u32 32),Z5178,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2189,Z5843,Z2189,Z2189⟩,⟨(R u121 Z2932 121),(R (R Z7483 u46 46) u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4526,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1432 96),Z5369,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2428,Z6210,Z2428,Z2428⟩,Z3341⟩,⟨⟨(R u79 Z749 79),(R (R Z4789 u78 78) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,Z5559,Z1817,Z1817⟩,⟨Z2623,Z6514,Z2623,Z2623⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3886,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),Z5076,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2033,(R Z5761 u106 106),Z2033,Z2033⟩,⟨(R u53 Z2808 53),Z7146,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u79 Z327 79),Z4206,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u57 Z1242 57),Z5229,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,Z5970,Z2241,Z2241⟩,⟨(R u57 Z2949 57),(R Z7623 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4608,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5390,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u79 Z2445 79),(R Z6278 u46 46),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3413⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4821 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u68 Z1857 68),(R Z5581 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2670,(R Z6638 u46 46),Z2670,Z2670⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3995 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1123 u94 94),Z5129,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2062,(R Z5785 u106 106),Z2062,Z2062⟩,⟨(R u117 Z2846 117),(R Z7269 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4282,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1302,(R Z5276 u106 106),Z1302,Z1302⟩,⟨Z2273,Z6042,Z2273,Z2273⟩,⟨(R u121 Z3036 121),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z599,Z4707,Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z5522 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,(R Z6336 u46 46),Z2489,Z2489⟩,Z3472⟩,⟨⟨Z901,(R Z4851 u78 78),Z901,Z901⟩,⟨(R u117 Z1911 117),Z5676,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2713 u124 124),(R (R Z6692 u46 46) u47 47),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R (R Z4873 u78 78) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1973,(R Z5716 u106 106),Z1973,Z1973⟩,⟨(R u117 Z2742 117),(R Z6870 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4036 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1176 u95 95),Z5159,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 Z2121 121),Z5819,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2905 128),(R Z7431 u47 47),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4410 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5336,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2342,Z6142,Z2342,Z2342⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u30 Z664 30),(R (R Z4774 u78 78) u106 106),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1788,(R Z5545 u106 106),Z1788,Z1788⟩,⟨Z2581,(R Z6438 u47 47),Z2581,Z2581⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3873,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4893 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2012,(R Z5740 u124 124),Z2012,Z2012⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z7023 u46 46),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R Z275 u78 78),Z4158,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1212,Z5183,Z1212,Z1212⟩,⟨(R Z2212 u47 47),(R Z5854 u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2936 121),Z7510,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4542 u124 124),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u30 Z1453 30),(R Z5374 u106 106),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2432,(R Z6224 u47 47),Z2432,Z2432⟩,Z3355⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z4793 u78 78),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u4 Z1827 4),Z5566,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2646,(R Z6577 u95 95),Z2646,Z2646⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3959,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1076,Z5081,Z1076,Z1076⟩,⟨Z2041,(R Z5768 u106 106),Z2041,Z2041⟩,⟨(R u53 Z2818 53),(R Z7164 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4231,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),Z5234,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,Z5986,Z2248,Z2248⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7673,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4662 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5399,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2454,Z6294,Z2454,Z2454⟩,Z3422⟩,⟨⟨(R u65 Z840 65),(R Z4838 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1863 68),Z5654,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,Z6654,Z2677,Z2677⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4008 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1127 u94 94),(R Z5135 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2067,Z5792,Z2067,Z2067⟩,⟨Z2878,(R Z7283 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z378 68),(R Z4302 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1329,Z5284,Z1329,Z1329⟩,⟨(R (R Z2291 u106 106) u124 124),Z6058,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7827 u46 46) u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z624,(R Z4754 u78 78),Z624,Z624⟩,⟨Z1712,Z5526,Z1712,Z1712⟩,⟨(R u128 Z2494 128),Z6354,(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3489⟩,⟨⟨Z914,(R Z4855 u78 78),Z914,Z914⟩,⟨Z1924,(R Z5684 u124 124),Z1924,Z1924⟩,⟨(R Z2717 u124 124),Z6725,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z940,(R (R Z4861 u78 78) u106 106),Z940,Z940⟩,⟨(R Z1950 u46 46),(R Z5699 u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2725 53),(R Z6760 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4019 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1134,Z5144,Z1134,Z1134⟩,⟨Z2077,Z5798,Z2077,Z2077⟩,⟨(R u128 Z2893 128),(R Z7380 u47 47),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u1 Z395 1),Z4378,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1338,Z5302,Z1338,Z1338⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6082,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R Z3074 u64 64),(R Z7844 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4760 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1736,(R Z5532 u106 106),Z1736,Z1736⟩,⟨(R u128 Z2499 128),Z6382,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z4879 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1978,Z5721,Z1978,Z1978⟩,⟨(R u117 Z2748 117),Z6934,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4047 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1181 u95 95),Z5166,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2138,(R Z5829 u124 124),Z2138,Z2138⟩,⟨(R u57 Z2920 57),(R Z7465 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z461,Z4490,Z461,Z461⟩,⟨(R (R Z1415 u27 27) u32 32),Z5359,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2376,Z6162,Z2376,Z2376⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u79 Z735 79),(R Z4779 u78 78),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1803,Z5551,Z1803,Z1803⟩,⟨Z2600,Z6474,Z2600,Z2600⟩,Z3601⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨(R u53 Z1038 53),(R Z4900 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2023,(R Z5751 u124 124),Z2023,Z2023⟩,⟨(R u117 Z2783 117),Z7053,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4178 u124 124),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1222 96),Z5199,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2224,Z5865,Z2224,Z2224⟩,⟨(R u121 Z2942 121),Z7567,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R Z4579 u106 106) u124 124),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R Z1498 u94 94),(R Z5381 u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2438,Z6246,Z2438,Z2438⟩,Z3382⟩,⟨⟨Z773,(R Z4814 u78 78),Z773,Z773⟩,⟨(R u4 Z1836 4),Z5572,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,Z6606,Z2661,Z2661⟩,Z3680⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3982 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u30 Z1093 30),Z5106,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2053,(R Z5774 u106 106),Z2053,Z2053⟩,⟨(R u117 Z2833 117),(R Z7199 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4258,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),Z5262,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,Z6010,Z2256,Z2256⟩,⟨Z2999,(R Z7700 u95 95),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z583 68),Z4680,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5408,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2481,Z6318,Z2481,Z2481⟩,Z3430⟩,⟨⟨Z864,(R Z4843 u78 78),Z864,Z864⟩,⟨(R u53 Z1885 53),(R Z5665 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2689,Z6666,Z2689,Z2689⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3800,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z952 91),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1962,(R Z5706 u124 124),Z1962,Z1962⟩,⟨(R u53 Z2735 53),Z6787,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4024 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1146,(R Z5149 u106 106),Z1146,Z1146⟩,⟨Z2081,Z5807,Z2081,Z2081⟩,⟨Z2898,(R Z7393 u46 46),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z404 1),Z4390,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1375 91),Z5328,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6102,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z653,(R Z4764 u78 78),Z653,Z653⟩,⟨Z1761,Z5537,Z1761,Z1761⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6402,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z4884 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2000,Z5728,Z2000,Z2000⟩,⟨(R u117 Z2752 117),(R Z6967 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z249,Z4128,Z249,Z249⟩,⟨Z1195,Z5174,Z1195,Z1195⟩,⟨Z2160,(R Z5836 u124 124),Z2160,Z2160⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7476 u47 47),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4502 u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5365,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R Z2398 u78 78) u126 126),Z6182,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,Z3319⟩,⟨⟨(R u79 Z742 79),(R Z4785 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1814,Z5555,Z1814,Z1814⟩,⟨Z2609,Z6502,Z2609,Z2609⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3883,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),Z5066,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2029,(R Z5757 u106 106),Z2029,Z2029⟩,⟨(R Z2805 u126 126),(R Z7091 u46 46),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u79 Z316 79),Z4197,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u96 Z1228 96),Z5226,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2238,Z5958,Z2238,Z2238⟩,⟨Z2946,Z7586,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z554 4),Z4600,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5386,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u79 Z2442 79),Z6270,(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3388⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4818 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1851 68),Z5577,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,Z6622,Z2667,Z2667⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3988 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1115,Z5111,Z1115,Z1115⟩,⟨Z2059,(R (R Z5780 u106 106) u124 124),Z2059,Z2059⟩,⟨(R u117 Z2843 117),(R Z7244 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4271,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1291,(R Z5272 u106 106),Z1291,Z1291⟩,⟨Z2264,Z6030,Z2264,Z2264⟩,⟨(R u57 Z3010 57),(R (R Z7727 u46 46) u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4695,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1663 1),Z5414,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2486 128),Z6329,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3469⟩,⟨⟨Z895,(R Z4848 u78 78),Z895,Z895⟩,⟨(R u117 Z1905 117),(R (R Z5669 u106 106) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2698,(R Z6678 u47 47),Z2698,Z2698⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R Z4870 u78 78),Z970,Z970⟩,⟨Z1970,(R Z5712 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2739 117),(R Z6825 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4033 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1162,(R Z5156 u106 106),Z1162,Z1162⟩,⟨(R u57 Z2091 57),Z5813,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u128 Z2902 128),Z7428,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4406,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5332,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2330,Z6118,Z2330,Z2330⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u30 Z658 30),(R Z4770 u78 78),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1765,(R Z5542 u106 106),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6426,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3553⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3863,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4889 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2008,(R Z5735 u124 124),Z2008,Z2008⟩,⟨(R u53 Z2757 53),(R Z6979 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z257,Z4146,Z257,Z257⟩,⟨(R Z1207 u32 32),Z5179,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2191,Z5846,Z2191,Z2191⟩,⟨(R u121 Z2933 121),(R Z7484 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z493,Z4530,Z493,Z493⟩,⟨Z1447,(R Z5370 u124 124),Z1447,Z1447⟩,⟨Z2429,Z6214,Z2429,Z2429⟩,Z3351⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4790 u78 78),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1818,Z5560,Z1818,Z1818⟩,⟨Z2634,(R Z6518 u46 46),Z2634,Z2634⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3907,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),Z5077,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2035,(R Z5764 u106 106),Z2035,Z2035⟩,⟨(R u53 Z2809 53),(R Z7159 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z330,Z4210,Z330,Z330⟩,⟨(R Z1256 u27 27),Z5230,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2242,Z5974,Z2242,Z2242⟩,⟨(R u57 Z2950 57),Z7641,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4609 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u30 Z1517 30),Z5393,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u79 Z2446 79),(R Z6280 u46 46),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3415⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4822 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u68 Z1859 68),Z5583,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2671,(R Z6642 u47 47),Z2671,Z2671⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3996 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1124 u94 94),Z5130,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2064,(R (R Z5787 u106 106) u124 124),Z2064,Z2064⟩,⟨(R u117 Z2847 117),(R Z7275 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4286,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u30 Z1305 30),Z5277,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2275,Z6046,Z2275,Z2275⟩,⟨(R u121 Z3037 121),(R Z7808 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z609,Z4719,Z609,Z609⟩,⟨(R u65 Z1698 65),Z5523,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u128 Z2490 128),(R Z6338 u47 47),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3473⟩,⟨⟨Z908,(R Z4852 u78 78),Z908,Z908⟩,⟨(R u117 Z1913 117),(R Z5677 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2714 u124 124),(R Z6694 u46 46),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z4875 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1974,Z5717,Z1974,Z1974⟩,⟨(R u117 Z2743 117),(R Z6874 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4039 u78 78) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1177 u95 95),Z5161,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2123 121),(R Z5820 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2908,(R Z7440 u46 46),Z2908,Z2908⟩⟩,⟨⟨Z436,Z4418,Z436,Z436⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5337 u124 124),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2344,Z6146,Z2344,Z2344⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u30 Z666 30),(R Z4775 u78 78),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1789,(R Z5546 u106 106),Z1789,Z1789⟩,⟨Z2582,Z6442,Z2582,Z2582⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3874,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4894 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2016,(R Z5744 u124 124),Z2016,Z2016⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z7027 u46 46),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R Z276 u78 78),Z4167,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1213 96),(R Z5187 u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2213,Z5856,Z2213,Z2213⟩,⟨(R u121 Z2937 121),(R Z7518 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4561 u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1473 u61 61),(R Z5375 u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u79 Z2434 79),Z6226,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3357⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z4794 u78 78),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u4 Z1828 4),Z5567,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,(R Z6578 u95 95),Z2649,Z2649⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3971,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1079,Z5084,Z1079,Z1079⟩,⟨Z2044,(R Z5769 u106 106),Z2044,Z2044⟩,⟨(R u53 Z2819 53),(R (R Z7167 u46 46) u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4234,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),(R Z5248 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2249,(R Z5994 u95 95),Z2249,Z2249⟩,⟨(R u57 Z2954 57),(R Z7674 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4674,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u30 Z1521 30) u32 32),Z5403,(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨Z2472,Z6298,Z2472,Z2472⟩,Z3424⟩,⟨⟨(R u65 Z843 65),(R (R Z4839 u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1864 68),Z5659,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2680,(R Z6657 u46 46),Z2680,Z2680⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4012 u78 78) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1128 u94 94),(R Z5138 u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2068,(R Z5793 u124 124),Z2068,Z2068⟩,⟨(R Z2880 u64 64),(R (R Z7287 u46 46) u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4309,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1330,Z5286,Z1330,Z1330⟩,⟨(R (R Z2292 u106 106) u124 124),Z6070,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7834 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4756 u78 78),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1726,Z5527,Z1726,Z1726⟩,⟨Z2495,Z6358,Z2495,Z2495⟩,Z3491⟩,⟨⟨Z915,(R (R Z4856 u78 78) u124 124),Z915,Z915⟩,⟨Z1937,Z5693,Z1937,Z1937⟩,⟨(R Z2718 u124 124),Z6732,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3789,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z941 u27 27),(R (R Z4862 u78 78) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1954,Z5701,Z1954,Z1954⟩,⟨(R u53 Z2726 53),(R Z6761 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4020 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1135,(R Z5145 u124 124),Z1135,Z1135⟩,⟨Z2078,Z5802,Z2078,Z2078⟩,⟨(R u128 Z2894 128),(R Z7384 u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4382 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1339 u94 94),Z5303,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6086 u46 46),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨(R Z3075 u64 64),(R (R Z7849 u46 46) u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4761 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1739,Z5533,Z1739,Z1739⟩,⟨(R u128 Z2500 128),(R Z6386 u46 46),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3840,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R (R Z4880 u78 78) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1984,(R Z5722 u124 124),Z1984,Z1984⟩,⟨(R u117 Z2749 117),Z6940,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z225,(R Z4048 u78 78),Z225,Z225⟩,⟨Z1182,(R Z5169 u124 124),Z1182,Z1182⟩,⟨Z2151,Z5831,Z2151,Z2151⟩,⟨(R u57 Z2921 57),(R Z7470 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z462,Z4491,Z462,Z462⟩,⟨(R Z1418 u27 27),(R Z5360 u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6170,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u79 Z736 79),(R Z4780 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1805,Z5552,Z1805,Z1805⟩,⟨Z2602,(R Z6478 u46 46),Z2602,Z2602⟩,Z3603⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3880,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z4902 u78 78) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2024,(R Z5754 u106 106),Z2024,Z2024⟩,⟨(R u117 Z2785 117),(R Z7064 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z303 u15 15),Z4186,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1223 96),Z5223,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2233,(R Z5867 u124 124),Z2233,Z2233⟩,⟨(R u121 Z2943 121),(R Z7574 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z546,(R Z4585 u106 106),Z546,Z546⟩,⟨(R Z1499 u95 95),Z5382,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2439,Z6250,Z2439,Z2439⟩,Z3384⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4815 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1837 4),Z5573,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2663,Z6610,Z2663,Z2663⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3985 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1103,Z5108,Z1103,Z1103⟩,⟨Z2055,(R Z5775 u106 106),Z2055,Z2055⟩,⟨(R u117 Z2834 117),(R Z7212 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4266,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),(R Z5268 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,(R Z6014 u46 46),Z2258,Z2258⟩,⟨(R u57 Z3000 57),(R Z7720 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4689,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5409 u124 124),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u128 Z2483 128),Z6322,(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3441⟩,⟨⟨Z885,(R Z4844 u78 78),Z885,Z885⟩,⟨(R u53 Z1888 53),(R Z5666 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2691,(R Z6673 u46 46),Z2691,Z2691⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z958 91),(R (R Z4867 u78 78) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1963,(R Z5708 u106 106),Z1963,Z1963⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6789 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4025 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1155,(R Z5150 u106 106),Z1155,Z1155⟩,⟨Z2082,(R Z5808 u124 124),Z2082,Z2082⟩,⟨(R u128 Z2899 128),(R Z7407 u46 46),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4394,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1376 91),Z5329,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2322,Z6106,Z2322,Z2322⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z654,(R (R Z4765 u78 78) u124 124),Z654,Z654⟩,⟨(R Z1762 u106 106),Z5538,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6406,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R Z4885 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2001 u47 47),(R Z5729 u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2754 53),(R Z6968 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z250,Z4134,Z250,Z250⟩,⟨(R Z1203 u32 32),(R Z5175 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2161 u46 46),Z5838,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2930 121),(R Z7479 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4519,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5366,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6202,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,Z3331⟩,⟨⟨(R u79 Z744 79),(R Z4787 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1815,(R Z5556 u124 124),Z1815,Z1815⟩,⟨Z2611,Z6506,Z2611,Z2611⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3884,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),Z5067,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,(R (R Z5758 u106 106) u124 124),Z2030,Z2030⟩,⟨Z2806,(R Z7124 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z317,Z4198,Z317,Z317⟩,⟨Z1231,Z5227,Z1231,Z1231⟩,⟨Z2239,Z5962,Z2239,Z2239⟩,⟨(R u62 (R u57 Z2947 57) 62),(R (R Z7601 u46 46) u95 95),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u4 Z555 4),Z4604,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u30 Z1508 30),(R Z5387 u124 124),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u79 Z2443 79),Z6273,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3390⟩,⟨⟨(R Z784 u32 32),(R Z4819 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1853 68),(R Z5578 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,Z6630,Z2668,Z2668⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3993 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1118,(R Z5112 u124 124),Z1118,Z1118⟩,⟨Z2060,(R Z5782 u106 106),Z2060,Z2060⟩,⟨(R u117 Z2844 117),(R Z7245 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4274 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u30 Z1299 30),(R Z5273 u106 106),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2266,Z6034,Z2266,Z2266⟩,⟨(R u57 Z3011 57),(R (R Z7783 u46 46) u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4696,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1689 65),(R Z5416 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,Z6330,Z2487,Z2487⟩,Z3470⟩,⟨⟨Z897,(R (R Z4849 u78 78) u106 106),Z897,Z897⟩,⟨(R u117 Z1907 117),Z5672,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2704,Z6682,Z2704,Z2704⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3826,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z973 4),(R Z4871 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1971,(R Z5713 u106 106),Z1971,Z1971⟩,⟨(R u117 Z2740 117),(R Z6835 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4034 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1167,Z5157,Z1167,Z1167⟩,⟨(R u57 Z2093 57),(R Z5815 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u128 Z2903 128),Z7429,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4407,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5333,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2334,Z6126,Z2334,Z2334⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u30 Z660 30),(R Z4772 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1782,(R Z5543 u106 106),Z1782,Z1782⟩,⟨Z2560,Z6430,Z2560,Z2560⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3866,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4890 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2010,Z5738,Z2010,Z2010⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z7005 u46 46) u95 95),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z264,(R Z4150 u106 106),Z264,Z264⟩,⟨(R Z1208 u32 32),(R Z5180 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2198,Z5849,Z2198,Z2198⟩,⟨(R u121 Z2934 121),Z7495,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4538,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u30 Z1448 30),Z5372,(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨Z2430,(R Z6218 u46 46),Z2430,Z2430⟩,Z3352⟩,⟨⟨(R u79 Z753 79),(R Z4791 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u4 Z1822 4),Z5561,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,Z6526,Z2635,Z2635⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3911,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),Z5079,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2038,(R (R Z5765 u106 106) u124 124),Z2038,Z2038⟩,⟨(R u53 Z2810 53),(R Z7160 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z334,Z4218,Z334,Z334⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5231,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2243,Z5978,Z2243,Z2243⟩,⟨(R u62 (R u57 Z2951 57) 62),(R (R Z7656 u46 46) u95 95),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4612 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5394 u124 124),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u79 Z2447 79),(R Z6282 u47 47),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3417⟩,⟨⟨(R u1 Z814 1),(R (R Z4823 u78 78) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1860 68),(R Z5585 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2674,Z6646,Z2674,Z2674⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4004 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1125,Z5132,Z1125,Z1125⟩,⟨Z2065,Z5789,Z2065,Z2065⟩,⟨(R u117 Z2848 117),(R Z7279 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4288,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1316,Z5279,Z1316,Z1316⟩,⟨(R (R Z2289 u106 106) u124 124),Z6050,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7812 u46 46) u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z619,(R Z4751 u78 78),Z619,Z619⟩,⟨(R u65 Z1700 65),Z5524,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2491,Z6342,Z2491,Z2491⟩,Z3475⟩,⟨⟨Z911,(R Z4853 u78 78),Z911,Z911⟩,⟨(R u117 Z1914 117),Z5681,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2715,(R Z6702 u47 47),Z2715,Z2715⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R Z4876 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1975,Z5718,Z1975,Z1975⟩,⟨(R u117 Z2744 117),(R (R Z6878 u46 46) u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4040 u78 78) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1178,(R Z5162 u124 124),Z1178,Z1178⟩,⟨(R u121 Z2125 121),Z5823,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2914 57),(R Z7441 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z440,Z4470,Z440,Z440⟩,⟨Z1394,Z5339,Z1394,Z1394⟩,⟨Z2345,Z6150,Z2345,Z2345⟩,(R u128 Z3245 128)⟩,⟨⟨(R u30 Z669 30),(R Z4776 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1797,(R Z5547 u106 106),Z1797,Z1797⟩,⟨Z2585,Z6450,Z2585,Z2585⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3875,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1018,(R (R Z4895 u78 78) u124 124),Z1018,Z1018⟩,⟨Z2018,Z5746,Z2018,Z2018⟩,⟨(R u53 Z2763 53),(R (R Z7031 u46 46) u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4171,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 Z1216 96),Z5189,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2214 u47 47),Z5859,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2938 121),Z7520,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4562 u106 106),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5376 u106 106),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2435,Z6234,Z2435,Z2435⟩,Z3359⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4795 u78 78),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u4 Z1831 4),Z5568,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2658,(R Z6582 u95 95),Z2658,Z2658⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3977 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u30 Z1087 30),(R Z5085 u124 124),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2045,(R Z5770 u106 106),Z2045,Z2045⟩,⟨(R u53 Z2820 53),(R Z7168 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4238,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5252,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2250,Z5998,Z2250,Z2250⟩,⟨(R u57 Z2956 57),(R Z7675 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4676,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1568,Z5404,Z1568,Z1568⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6302,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3425⟩,⟨⟨(R u65 Z845 65),(R Z4840 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R Z5660 u124 124),Z1871,Z1871⟩,⟨Z2681,(R Z6658 u46 46),Z2681,Z2681⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4013 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1129,Z5139,Z1129,Z1129⟩,⟨Z2070,Z5795,Z2070,Z2070⟩,⟨(R Z2881 u64 64),(R Z7290 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z387,Z4310,Z387,Z387⟩,⟨(R Z1335 u94 94),(R Z5289 u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2293 u124 124),Z6074,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3060,(R (R Z7837 u46 46) u47 47),Z3060,Z3060⟩⟩,⟨⟨(R u79 Z637 79),(R Z4757 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1729,Z5528,Z1729,Z1729⟩,⟨(R u128 Z2496 128),Z6370,(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3493⟩,⟨⟨Z917,(R Z4858 u78 78),Z917,Z917⟩,⟨(R Z1945 u46 46),Z5694,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2721 53),Z6733,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z945 91),(R (R Z4863 u78 78) u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1959,(R Z5702 u124 124),Z1959,Z1959⟩,⟨(R u53 Z2728 53),Z6764,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4021 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1137,Z5147,Z1137,Z1137⟩,⟨Z2079,Z5803,Z2079,Z2079⟩,⟨(R u128 Z2896 128),(R Z7388 u46 46),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4386,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1340 u94 94),(R Z5307 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z6090 u47 47),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,(R Z3078 u64 64)⟩,⟨⟨Z645,(R Z4762 u78 78),Z645,Z645⟩,⟨Z1744,Z5535,Z1744,Z1744⟩,⟨Z2502,(R Z6390 u47 47),Z2502,Z2502⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R Z4882 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1998 u47 47),Z5724,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2750 117),(R Z6942 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z228,Z4122,Z228,Z228⟩,⟨Z1186,Z5171,Z1186,Z1186⟩,⟨(R Z2157 u46 46),(R Z5832 u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2926 57),(R Z7471 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z466,Z4498,Z466,Z466⟩,⟨(R Z1420 u32 32),Z5362,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6174,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R u79 Z738 79),(R (R Z4781 u78 78) u124 124),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1808,Z5553,Z1808,Z1808⟩,⟨Z2607,(R Z6482 u47 47),Z2607,Z2607⟩,Z3606⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3881,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),Z5059,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2026,(R Z5755 u106 106),Z2026,Z2026⟩,⟨(R u117 Z2786 117),(R Z7078 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z306 u15 15),Z4187,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1224,Z5224,Z1224,Z1224⟩,⟨Z2236,(R Z5870 u124 124),Z2236,Z2236⟩,⟨(R u121 Z2944 121),(R Z7575 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4586 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u30 Z1505 30),Z5383,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u79 Z2440 79),Z6262,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3385⟩,⟨⟨(R Z780 u15 15),(R (R Z4816 u78 78) u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1838 4),(R Z5574 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,(R Z6614 u46 46),Z2665,Z2665⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3986 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1105,Z5109,Z1105,Z1105⟩,⟨Z2056,(R (R Z5776 u106 106) u124 124),Z2056,Z2056⟩,⟨(R u117 Z2835 117),(R Z7224 u47 47),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4269,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1288,(R Z5269 u106 106),Z1288,Z1288⟩,⟨Z2259,(R Z6018 u47 47),Z2259,Z2259⟩,⟨(R u57 Z3001 57),(R Z7723 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4691,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5411,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2484,Z6325,Z2484,Z2484⟩,Z3445⟩,⟨⟨Z887,(R Z4845 u78 78),Z887,Z887⟩,⟨(R u117 Z1900 117),(R Z5667 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2692,(R Z6674 u46 46),Z2692,Z2692⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z961 91),(R Z4868 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1965,(R Z5709 u106 106),Z1965,Z1965⟩,⟨(R u117 Z2737 117),(R Z6790 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4028 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1158,(R Z5153 u106 106),Z1158,Z1158⟩,⟨(R u57 Z2086 57),Z5810,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z2900 128),(R Z7408 u47 47),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4401,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1387 91),(R Z5330 u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2325,Z6110,Z2325,Z2325⟩,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u30 Z655 30),(R Z4767 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1763 u106 106),(R Z5539 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6418,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R (R Z4886 u78 78) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2003 u47 47),Z5733,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6976,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z251,Z4142,Z251,Z251⟩,⟨Z1205,Z5177,Z1205,Z1205⟩,⟨(R Z2162 u46 46),Z5839,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2931 121),(R Z7480 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4520,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1431 96),Z5368,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z6206,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,Z3337⟩,⟨⟨(R u79 Z746 79),(R Z4788 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1816,Z5558,Z1816,Z1816⟩,⟨Z2613,Z6510,Z2613,Z2613⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3885,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),Z5074,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2032,(R Z5760 u106 106),Z2032,Z2032⟩,⟨(R u53 Z2807 53),(R Z7140 u95 95),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u79 Z322 79),Z4199,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1235,Z5228,Z1235,Z1235⟩,⟨Z2240,Z5966,Z2240,Z2240⟩,⟨(R u57 Z2948 57),(R (R Z7602 u47 47) u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4607,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5389,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2444,Z6274,Z2444,Z2444⟩,Z3412⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4820 u78 78),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u68 Z1854 68),Z5580,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2669,Z6634,Z2669,Z2669⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3994 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1121,Z5114,Z1121,Z1121⟩,⟨Z2061,(R (R Z5783 u106 106) u124 124),Z2061,Z2061⟩,⟨(R u117 Z2845 117),(R (R Z7262 u47 47) u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4278,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u30 Z1300 30),(R (R Z5274 u106 106) u124 124),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2267,Z6038,Z2267,Z2267⟩,⟨(R u57 Z3013 57),(R (R Z7787 u46 46) u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z595,Z4705,Z595,Z595⟩,⟨(R u65 Z1692 65),Z5521,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 Z2488 128),(R Z6334 u46 46),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3471⟩,⟨⟨Z899,(R Z4850 u78 78),Z899,Z899⟩,⟨(R u117 Z1909 117),Z5675,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2705,(R (R Z6690 u46 46) u47 47),Z2705,Z2705⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z4872 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1972,(R (R Z5714 u106 106) u124 124),Z1972,Z1972⟩,⟨(R u117 Z2741 117),(R Z6859 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4035 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1174,Z5158,Z1174,Z1174⟩,⟨(R u57 Z2095 57),Z5818,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2904,(R Z7430 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z430 65),Z4408,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1391 91),Z5335,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2336,Z6138,Z2336,Z2336⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z663,(R Z4773 u78 78),Z663,Z663⟩,⟨Z1787,(R Z5544 u106 106),Z1787,Z1787⟩,⟨Z2576,(R Z6434 u46 46),Z2576,Z2576⟩,Z3582⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3868,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4891 u78 78) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2011,Z5739,Z2011,Z2011⟩,⟨(R u53 Z2759 53),(R (R Z7006 u47 47) u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z270,Z4154,Z270,Z270⟩,⟨(R u96 Z1210 96),Z5182,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2210 u47 47),Z5853,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2935 121),Z7501,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4539,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u30 Z1450 30),(R Z5373 u106 106),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u79 Z2431 79),(R Z6222 u47 47),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3353⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4792 u78 78),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u4 Z1825 4),Z5562,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2639,(R Z6570 u95 95),Z2639,Z2639⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3919,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1070,Z5080,Z1070,Z1070⟩,⟨Z2039,(R Z5767 u106 106),Z2039,Z2039⟩,⟨(R u53 Z2817 53),(R Z7163 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4230,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R Z5232 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2245,Z5982,Z2245,Z2245⟩,⟨(R u62 (R u57 Z2952 57) 62),(R (R Z7657 u47 47) u95 95),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u4 Z564 4),Z4631,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5396,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2448,Z6286,Z2448,Z2448⟩,Z3418⟩,⟨⟨(R u1 Z817 1),(R Z4825 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1862 68),(R Z5653 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2675,Z6653,Z2675,Z2675⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4007 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1126 u94 94),Z5134,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2066,Z5790,Z2066,Z2066⟩,⟨Z2859,(R Z7280 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z373 68),Z4298,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1328,(R Z5282 u124 124),Z1328,Z1328⟩,⟨(R Z2290 u106 106),Z6054,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3039 121),(R Z7823 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4752 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1706,Z5525,Z1706,Z1706⟩,⟨(R u128 Z2492 128),Z6350,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3488⟩,⟨⟨Z913,(R Z4854 u78 78),Z913,Z913⟩,⟨(R u117 Z1917 117),Z5683,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2716 u124 124),Z6716,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R Z4877 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1976,Z5719,Z1976,Z1976⟩,⟨(R u117 Z2745 117),Z6902,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4045 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1179 u95 95),Z5164,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u121 Z2126 121),Z5824,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2916 57),(R (R Z7457 u46 46) u95 95),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z447,(R Z4474 u106 106),Z447,Z447⟩,⟨Z1409,Z5352,Z1409,Z1409⟩,⟨Z2346,(R Z6154 u46 46),Z2346,Z2346⟩,(R Z3263 u95 95)⟩,⟨⟨(R u79 Z732 79),(R Z4777 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1799,(R (R Z5548 u106 106) u124 124),Z1799,Z1799⟩,⟨Z2598,Z6462,Z2598,Z2598⟩,Z3587⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3876,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R Z4897 u78 78),Z1023,Z1023⟩,⟨Z2021,(R Z5747 u124 124),Z2021,Z2021⟩,⟨(R u117 Z2780 117),Z7048,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4174,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1217 96),(R Z5191 u124 124),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2220,(R Z5861 u124 124),Z2220,Z2220⟩,⟨(R u121 Z2939 121),Z7540,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4563 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5378 u106 106),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u79 Z2436 79),Z6238,(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3373⟩,⟨⟨Z758,(R (R Z4796 u78 78) u124 124),Z758,Z758⟩,⟨(R u4 Z1833 4),(R Z5569 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2659,(R Z6594 u95 95),Z2659,Z2659⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3978 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,Z5087,Z1088,Z1088⟩,⟨Z2046,(R (R Z5771 u106 106) u124 124),Z2046,Z2046⟩,⟨(R u53 Z2821 53),(R Z7185 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4239,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5254,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2252,Z6002,Z2252,Z2252⟩,⟨(R u121 Z2981 121),(R Z7678 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4677,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z5405 u124 124),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6306,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3427⟩,⟨⟨(R u65 Z849 65),(R Z4841 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1874 53),(R Z5663 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2683,(R Z6660 u46 46),Z2683,Z2683⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4015 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1130,Z5140,Z1130,Z1130⟩,⟨Z2071,Z5796,Z2071,Z2071⟩,⟨(R Z2883 u64 64),(R Z7303 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4311,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1336 u94 94),Z5298,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6077,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3072,(R Z7838 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4758 u78 78) u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1734,(R Z5529 u124 124),Z1734,Z1734⟩,⟨(R u128 Z2497 128),Z6374,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3498⟩,⟨⟨Z924,(R (R Z4859 u78 78) u106 106),Z924,Z924⟩,⟨(R Z1948 u46 46),(R Z5695 u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2722 53),(R Z6744 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28118 ok28118)
