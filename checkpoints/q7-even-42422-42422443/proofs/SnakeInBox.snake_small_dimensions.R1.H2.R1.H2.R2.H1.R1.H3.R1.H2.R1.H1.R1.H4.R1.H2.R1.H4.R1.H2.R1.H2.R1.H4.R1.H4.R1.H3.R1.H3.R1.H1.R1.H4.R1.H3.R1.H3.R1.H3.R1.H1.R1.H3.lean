import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s19915 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 86869740879902) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 1022424879364341808) (lf 2617548835) (lf 2617548835)) (node (lf 936861435992506508) (lf 1044957171957956668) (lf 936861435992506508) (lf 936861435992506508)) (lf 3211559)) (node (node (lf 1812062219) (lf 102263037837370) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238057828838834188) (lf 5903651734897633214476) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 122609976631447) (lf 3457393)) (node (node (lf 1204243) (lf 124803965452300) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 122055320649742) (lf 33538930286613) (lf 33538930286613)) (lf 62129454227497) (lf 102263507877946)) (node (node (lf 102265185853586) (lf 138003608682518) (lf 102265185853586) (lf 102265185853586)) (node (lf 14161600707) (lf 720660606935629850) (lf 14161600707) (lf 14161600707)) (lf 2056371) (lf 95663954444316))) (node (node (node (lf 1597579) (lf 94566322225196) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 127558583386168) (lf 1368103) (lf 1368103)) (lf 131405666967695) (lf 3359035)) (node (node (lf 81000834017453136398098436) (lf 112158508318796) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709976289488486540) (lf 7674692288364302270476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1777865) (lf 3408255)) (node (node (lf 10182728842672787832836) (lf 1022405085873045518) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11946737814) (lf 999887088138846228) (lf 11946737814) (lf 11946737814)) (lf 1941675) (lf 117656670568534)) (node (node (lf 33537319477261) (lf 1022435873004388378) (lf 33537319477261) (lf 33537319477261)) (node (lf 98531217821732469624815622) (lf 122056125956122) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1007675) (lf 102262903357468))) (node (node (node (lf 319495) (lf 927837189072076846) (lf 319495) (lf 319495)) (node (lf 3825541159) (lf 127558583386174) (lf 3825541159) (lf 3825541159)) (lf 101553901283135817486237712) (lf 3342663)) (node (node (lf 113810124972175) (lf 8322285658) (lf 113810124972175) (lf 113810124972175)) (node (lf 792729753094504590) (lf 7969669057857863204878) (lf 792729753094504590) (lf 792729753094504590)) (lf 122609909481630) (lf 126450682527751)) (node (node (lf 118208171532435) (lf 1044959917650018318) (lf 118208171532435) (lf 118208171532435)) (node (lf 1126003273486385306) (lf 122055723302932) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 7315693613) (lf 9060712544)) (node (node (lf 34636696870927) (lf 1022424878290599968) (lf 34636696870927) (lf 34636696870927)) (node (lf 5973286983) (lf 846766893926121508) (lf 5973286983) (lf 5973286983)) (lf 3260681) (lf 117653784674332))) (node (node (node (lf 1384583) (lf 837768493180338228) (lf 1384583) (lf 1384583)) (node (lf 3959791659) (lf 138003609223256) (lf 3959791659) (lf 3959791659)) (lf 14564352149) (lf 3539291)) (node (node (lf 2214731789) (lf 8456634464) (lf 2214731789) (lf 2214731789)) (node (lf 11879686313) (lf 999887087736193038) (lf 11879686313) (lf 11879686313)) (lf 107598678076773038304280612) (lf 95666438012974)) (node (node (lf 10805780631) (lf 1044959918052671508) (lf 10805780631) (lf 10805780631)) (node (lf 103916399665325) (lf 792716001950433302) (lf 103916399665325) (lf 103916399665325)) (lf 62129722695761) (lf 837756396002066460)) (node (node (lf 999887088878043278) (lf 1022425978070679588) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1663051) (lf 999913478297354288) (lf 1663051) (lf 1663051)) (lf 3293461) (lf 8322318364)))) (node (node (node (node (lf 286727) (lf 783720900679024684) (lf 286727) (lf 286727)) (node (lf 12013854883) (lf 1022431476434206768) (lf 12013854883) (lf 12013854883)) (node (lf 1062963875027648652) (lf 122060286918718) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3359023)) (node (node (lf 13624254603) (lf 102262903668794) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 6493974566855176880140) (lf 103915728511141) (lf 103915728511141)) (lf 999917878962176150) (lf 3252619)) (node (node (lf 10134659219) (lf 1022424876948422668) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 999917874062229518) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 128108541313192) (lf 112159246467148)) (node (node (lf 18143888236557) (lf 1022407285701640218) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681079912863791333380) (lf 6936714446720102334490) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 137454121795762) (lf 98962086723612))) (node (node (node (lf 7158066364012550996100) (lf 94565517000748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766243) (lf 1022431477239513148) (lf 11342766243) (lf 11342766243)) (lf 131405532684431) (lf 3506491)) (node (node (lf 774698310208405636) (lf 113257214640206) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994343) (lf 7969930265536739541004) (lf 34637904994343) (lf 34637904994343)) (lf 6510305357) (lf 3539327)) (node (node (lf 12147925139) (lf 1022413881966198798) (lf 12147925139) (lf 12147925139)) (node (lf 171527639466008) (lf 738671706910261268) (lf 171527639466008) (lf 171527639466008)) (lf 1958059) (lf 9060483162)) (node (node (lf 1946329101) (lf 1044959918455324698) (lf 1946329101) (lf 1946329101)) (node (lf 118211393151171) (lf 7674692299359418548256) (lf 118211393151171) (lf 118211393151171)) (lf 14093884496544902529086) (lf 112156897542172))) (node (node (node (lf 1368199) (lf 95663954804782) (lf 1368199) (lf 1368199)) (node (lf 7046766629) (lf 124809469526084) (lf 7046766629) (lf 7046766629)) (lf 114912791199944) (lf 3244369)) (node (node (lf 113811198697611) (lf 126451354222682) (lf 113811198697611) (lf 113811198697611)) (node (lf 1071953480082833550) (lf 6493947546356924235790) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 6510288977) (lf 8926511132)) (node (node (lf 1253401) (lf 1022407285298987028) (lf 1253401) (lf 1253401)) (node (lf 33539064504365) (lf 6936669408524805292054) (lf 33539064504365) (lf 33539064504365)) (lf 7584211047) (lf 7517011975)) (node (node (lf 88521357615247) (lf 1022431475360464928) (lf 88521357615247) (lf 88521357615247)) (node (lf 7047094345) (lf 999906880422182948) (lf 7047094345) (lf 7047094345)) (lf 3195149) (lf 6443188252))) (node (node (node (lf 1384581) (lf 963869282746941492) (lf 1384581) (lf 1384581)) (node (lf 12550774955) (lf 6493893502061884063756) (lf 12550774955) (lf 12550774955)) (lf 14497235092) (lf 3375461)) (node (node (lf 5436088337) (lf 8456732784) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 6936768483318561112078) (lf 3959857203) (lf 3959857203)) (lf 108203214782563847118798886) (lf 837768495663366196)) (node (node (lf 14563942553) (lf 1130491477466808342) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705583) (lf 846759197478977558) (lf 69823216705583) (lf 69823216705583)) (lf 13577312605488510795824) (lf 86869740339228)) (node (node (lf 53328528793629) (lf 1044959919126413348) (lf 53328528793629) (lf 53328528793629)) (node (lf 13758980291) (lf 122058407641144) (lf 13758980291) (lf 13758980291)) (lf 3277079) (lf 126452293746716)))) (node (node (node (node (lf 548883) (lf 810742499382820908) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 124807186710584) (lf 95119098552483) (lf 95119098552483)) (lf 12322920481182758551566) (lf 3309873)) (node (node (lf 11476885643) (lf 102263038115898) (lf 11476885643) (lf 11476885643)) (node (lf 130304812916909) (lf 7674566187574735667212) (lf 130304812916909) (lf 130304812916909)) (lf 1777753) (lf 3375485)) (node (node (lf 10403111059) (lf 124809469067276) (lf 10403111059) (lf 10403111059)) (node (lf 103366241173668) (lf 5903651739295679725588) (lf 103366241173668) (lf 103366241173668)) (lf 909355) (lf 112159112527948)) (node (node (lf 33537051025429) (lf 137999044509722) (lf 33537051025429) (lf 33537051025429)) (node (lf 13758963909) (lf 846761396367982618) (lf 13758963909) (lf 13758963909)) (lf 8523800679) (lf 98963563118620))) (node (node (node (lf 565253) (lf 6862999539014284247086) (lf 565253) (lf 565253)) (node (lf 11745419427) (lf 138003608993852) (lf 11745419427) (lf 11745419427)) (lf 8781587041621250719886) (lf 3547567)) (node (node (lf 918828891648401540) (lf 117654455844950) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943850287122169894) (lf 999880490666328078) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6107537437) (lf 113258757996572)) (node (node (lf 10256524826167014998022) (lf 1130506870092955662) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 94905178124558541550665770) (lf 6936768486617095995412) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 2056363) (lf 8322236421)) (node (node (lf 18144022454295) (lf 1022413883174158368) (lf 18144022454295) (lf 18144022454295)) (node (lf 7896134315035445444742) (lf 972865486348337184) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 3195139) (lf 112158642372636))) (node (node (node (lf 335879) (lf 1035923578652721198) (lf 335879) (lf 335879)) (node (lf 11342766245) (lf 124809469542470) (lf 11342766245) (lf 11342766245)) (lf 114912656949392) (lf 3178841)) (node (node (lf 7600842263877932630150) (lf 8456732762) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 7969687072256372719630) (lf 62125695688721) (lf 62125695688721)) (lf 1585320401054597152) (lf 963864887183458348)) (node (node (lf 5972893719) (lf 124804502323220) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860077) (lf 999883789738131478) (lf 68723570860077) (lf 68723570860077)) (lf 8523735143) (lf 126451354222599)) (node (node (lf 122606352326799) (lf 1044959918857977888) (lf 122606352326799) (lf 122606352326799)) (node (lf 14564270279) (lf 999913477626265638) (lf 14564270279) (lf 14564270279)) (lf 3211535) (lf 8322236444))) (node (node (node (lf 1646737) (lf 98963563479092) (lf 1646737) (lf 1646737)) (node (lf 11745452171) (lf 6493920523659648335884) (lf 11745452171) (lf 11745452171)) (lf 1761367) (lf 3424615)) (node (node (lf 11879456911) (lf 1022399588180606988) (lf 11879456911) (lf 11879456911)) (node (lf 1466531) (lf 891790796243009550) (lf 1466531) (lf 1466531)) (lf 131407143297191) (lf 98964972798004)) (node (node (lf 50029859676187) (lf 124804636540950) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685025441) (lf 972859988790198294) (lf 12685025441) (lf 12685025441)) (lf 958563) (lf 94564040146972)) (node (node (lf 87046200935750735069642768) (lf 1022424878693253158) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1679437) (lf 122059749982264) (lf 1679437) (lf 1679437)) (lf 3178785) (lf 6641611579735509680158)))) (node (node (node (node (lf 1138823) (lf 837764097147093036) (lf 1138823) (lf 1138823)) (node (lf 774711505958748292) (lf 124808529051704) (lf 774711505958748292) (lf 774711505958748292)) (lf 122609573945543) (lf 3211577)) (node (node (lf 80999653353768227677749252) (lf 112156897656908) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 6936714439023520940044) (lf 130304812884109) (lf 130304812884109)) (lf 1549291054346862616) (lf 3473789)) (node (node (lf 14161240211) (lf 1022399588314824718) (lf 14161240211) (lf 14161240211)) (node (lf 1458342) (lf 6493974571253223391252) (lf 1458342) (lf 1458342)) (lf 1958125) (lf 117656670388310)) (node (node (lf 4093878299) (lf 1022424877887946778) (lf 4093878299) (lf 4093878299)) (node (lf 56630687899719) (lf 7969840201240773361690) (lf 56630687899719) (lf 56630687899719)) (lf 1900760) (lf 102261024309276))) (node (node (node (lf 1613957) (lf 837765194242801710) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 138001997414462) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1712209) (lf 3293509)) (node (node (lf 81605370723237347941498886) (lf 117656200675414) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403519221927) (lf 6936651389728249266190) (lf 131403519221927) (lf 131403519221927)) (lf 8389402653) (lf 6442680325)) (node (node (lf 118207768879251) (lf 1130512367651176462) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124557991190806554) (lf 7674692292762348781588) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8389533805) (lf 8926298208)) (node (node (lf 34636831121431) (lf 1022420480244023328) (lf 34636831121431) (lf 34636831121431)) (node (lf 8486466157489704943750) (lf 1044957170078908448) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 3383707) (lf 113256409186332))) (node (node (node (lf 598041) (lf 1035923578652753966) (lf 598041) (lf 598041)) (node (lf 15637749925) (lf 124809469624400) (lf 15637749925) (lf 15637749925)) (lf 1728659) (lf 3359067)) (node (node (lf 1140973581) (lf 126451354222688) (lf 1140973581) (lf 1140973581)) (node (lf 11216124826914660876304) (lf 6936696425724523053070) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1859779) (lf 94565516541959)) (node (node (lf 3825475609) (lf 1022425976996937748) (lf 3825475609) (lf 3825475609)) (node (lf 68723570810909) (lf 999887088273063958) (lf 68723570810909) (lf 68723570810909)) (lf 16040911055) (lf 8456634375)) (node (node (lf 122606218043535) (lf 124805576065060) (lf 122606218043535) (lf 122606218043535)) (node (lf 15638012101) (lf 999902483180912688) (lf 15638012101) (lf 15638012101)) (lf 3178773) (lf 7516979228))) (node (node (node (lf 7379454317793767374980) (lf 963872581281824826) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538393350181) (lf 999880490532110348) (lf 33538393350181) (lf 33538393350181)) (lf 12618104419557713690646) (lf 3457387)) (node (node (lf 14026940557) (lf 1130491476795719692) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 7969840194643703595022) (lf 1482805) (lf 1482805)) (lf 1071983720075411622) (lf 927843783054671877)) (node (node (lf 102815008776339) (lf 1022425977131155478) (lf 102815008776339) (lf 102815008776339)) (node (lf 12617908384) (lf 999907978994302998) (lf 12617908384) (lf 12617908384)) (lf 679987) (lf 94566321848348)) (node (node (lf 10625756950164750401552) (lf 1044959919260631078) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5167947789) (lf 999907981544439868) (lf 5167947789) (lf 5167947789)) (lf 3293473) (lf 837756400565698590))))) (node (node (node (node (node (lf 548869) (lf 1035914782559731742) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 1130511270421233712) (lf 11208532131) (lf 11208532131)) (node (lf 8707800064226900869260) (lf 122058944577598) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3309863)) (node (node (lf 9597722763) (lf 102261293056058) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 693631312187310092) (lf 97318390292645) (lf 97318390292645)) (lf 118211661586583) (lf 3482023)) (node (node (lf 1543675923) (lf 1022420478901846028) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 1044913185855356942) (lf 31339638464533) (lf 31339638464533)) (lf 13282160193960348811304) (lf 102263037575173)) (node (node (lf 102265185853578) (lf 1044959918186889238) (lf 102265185853578) (lf 102265185853578)) (node (lf 8338874188302428700867) (lf 7674566195271317061658) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1859795) (lf 95664222879772))) (node (node (node (lf 1335443) (lf 1035922479141093420) (lf 1335443) (lf 1335443)) (node (lf 10846892702916925472774) (lf 138001326260284) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 122609439695047) (lf 3391803)) (node (node (lf 112709673787531) (lf 112158642765900) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 7969840193544191967244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1777817) (lf 3441023)) (node (node (lf 10182836929063844724740) (lf 1130491476929937422) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1405154423310975000) (lf 8560009907512451268628) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 1958115) (lf 117655261069319)) (node (node (lf 2214830093) (lf 1130522264061280282) (lf 2214830093) (lf 2214830093)) (node (lf 127007083520195) (lf 1044919782925123610) (lf 127007083520195) (lf 127007083520195)) (lf 2056379) (lf 102263037575196))) (node (node (node (lf 581639) (lf 927837189206294574) (lf 581639) (lf 581639)) (node (lf 7046766631) (lf 1022425980218163268) (lf 7046766631) (lf 7046766631)) (lf 101553901350691461164236816) (lf 3440975)) (node (node (lf 113811198713999) (lf 8456503386) (lf 113811198713999) (lf 113811198713999)) (node (lf 1071953480082866342) (lf 999881590177972238) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 14967029918) (lf 7516422151)) (node (node (lf 14429642899) (lf 1022399588717477908) (lf 14429642899) (lf 14429642899)) (node (lf 9224218816401005428890) (lf 999906879348441108) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 8389500973) (lf 8926511200)) (node (node (lf 34636696838159) (lf 1130511269347491872) (lf 34636696838159) (lf 34636696838159)) (node (lf 7047028807) (lf 90164114685988) (lf 7047028807) (lf 7047028807)) (lf 3293449) (lf 117654187327516))) (node (node (node (lf 1646727) (lf 837768495059386420) (lf 1646727) (lf 1646727)) (node (lf 3959808043) (lf 127558584352872) (lf 3959808043) (lf 3959808043)) (lf 14161584277) (lf 3318163)) (node (node (lf 3288473613) (lf 8456732768) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 999889286759481358) (lf 11879686289) (lf 11879686289)) (lf 107598678076771388835266596) (lf 95665028186119)) (node (node (lf 14563877015) (lf 1022401787874983958) (lf 14563877015) (lf 14563877015)) (node (lf 12685058221) (lf 999895884366217238) (lf 12685058221) (lf 12685058221)) (lf 62129454063665) (lf 86867458637852)) (node (node (lf 999887088878010510) (lf 1022431475628900388) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 6107537483) (lf 999917876343930928) (lf 6107537483) (lf 6107537483)) (lf 3162391) (lf 8456536092)))) (node (node (node (node (lf 548871) (lf 6862999537914772619308) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 124809469362224) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 999917878491414608) (lf 1695823) (lf 1695823)) (lf 3457327)) (node (node (lf 10403045515) (lf 102263037886522) (lf 10403045515) (lf 10403045515)) (node (lf 97318390243469) (lf 720652909951582220) (lf 97318390243469) (lf 97318390243469)) (lf 972895731106496662) (lf 3449251)) (node (node (lf 10403094675) (lf 1022425976460066828) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 5903633724897170210836) (lf 103915996995733) (lf 103915996995733)) (lf 909421) (lf 112159112298572)) (node (node (lf 33537319477275) (lf 1022408385213284378) (lf 33537319477275) (lf 33537319477275)) (node (lf 11953940559313576148996) (lf 999889287564787738) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8389566565) (lf 98962489376796))) (node (node (node (lf 106501) (lf 94566322307116) (lf 106501) (lf 106501)) (node (lf 11745435815) (lf 1130522266342981692) (lf 11745435815) (lf 11745435815)) (lf 131406606491791) (lf 3522875)) (node (node (lf 918813498284261508) (lf 113258019946574) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189316623) (lf 999917873928011788) (lf 26941189316623) (lf 26941189316623)) (lf 8389402715) (lf 98964972404743)) (node (node (lf 12147957909) (lf 124804099670030) (lf 12147957909) (lf 12147957909)) (node (lf 1405154423310975000) (lf 999889287162134548) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 1859787) (lf 8926298202)) (node (node (lf 4093878293) (lf 1022407286104293408) (lf 4093878293) (lf 4093878293)) (node (lf 127007486173379) (lf 7969840204539308245024) (lf 127007486173379) (lf 127007486173379)) (lf 1720444884832141374) (lf 1035940071326973980))) (node (node (node (lf 1630343) (lf 95664223240238) (lf 1630343) (lf 1630343)) (node (lf 3825606697) (lf 1044959921273897028) (lf 3825606697) (lf 3825606697)) (lf 941365585509941392) (lf 3293521)) (node (node (lf 113811198828687) (lf 126452159529050) (lf 113811198828687) (lf 113811198828687)) (node (lf 1071952929991475342) (lf 6936669404126758780942) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 6510288929) (lf 86870345089054)) (node (node (lf 1677910037) (lf 1022408384810631188) (lf 1677910037) (lf 1677910037)) (node (lf 33539064504349) (lf 693636810148102166) (lf 33539064504349) (lf 33539064504349)) (lf 8523751535) (lf 8926494820)) (node (node (lf 122606352326811) (lf 1022435873407041568) (lf 122606352326811) (lf 122606352326811)) (node (lf 7047159881) (lf 999913477492047908) (lf 7047159881) (lf 7047159881)) (lf 3244301) (lf 6711623708))) (node (node (node (lf 1646725) (lf 98962489688116) (lf 1646725) (lf 1646725)) (node (lf 11611234443) (lf 6936615359831718608908) (lf 11611234443) (lf 11611234443)) (lf 118761350267028) (lf 3391845)) (node (node (lf 5436219409) (lf 1022395190134030348) (lf 5436219409) (lf 5436219409)) (node (lf 1482931) (lf 792711603903922190) (lf 1482931) (lf 1482931)) (lf 108203214782563297027211302) (lf 963869285229969460)) (node (node (lf 972865490711134356) (lf 1022407285433204758) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 69823216705567) (lf 7674692293861860409366) (lf 69823216705567) (lf 69823216705567)) (lf 13577312605488242360368) (lf 86869874556956)) (node (node (lf 53328528777241) (lf 1022413883576811558) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758980235) (lf 14898675768) (lf 13758980235) (lf 13758980235)) (lf 3293463) (lf 8322416668)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764095133827116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 15234220088) (lf 99517413499043) (lf 99517413499043)) (lf 12322920481182758518798) (lf 3424565)) (node (node (lf 13624369291) (lf 927853679464792140) (lf 13624369291) (lf 13624369291)) (node (lf 130304007577741) (lf 7969714092754625363980) (lf 130304007577741) (lf 130304007577741)) (lf 53332287348809) (lf 3391869)) (node (node (lf 12013723795) (lf 138003608600588) (lf 12013723795) (lf 12013723795)) (node (lf 103366241173652) (lf 693635710233821204) (lf 103366241173652) (lf 103366241173652)) (lf 811051) (lf 112159112544332)) (node (node (lf 1946378261) (lf 1022420479841370138) (lf 1946378261) (lf 1946378261)) (node (lf 918844288368394372) (lf 122056125906970) (lf 918844288368394372) (lf 918844288368394372)) (lf 8523800663) (lf 98964368424988))) (node (node (node (lf 1155205) (lf 810743596478529582) (lf 1155205) (lf 1155205)) (node (lf 127005338427555) (lf 1044959920737026108) (lf 127005338427555) (lf 127005338427555)) (lf 8781650092566125297806) (lf 3178821)) (node (node (lf 1171471) (lf 1035945568885276758) (lf 1171471) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 5682272792713718054926) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 8389353501) (lf 6040027141)) (node (node (lf 84023517438318590189256710) (lf 1022424877082640398) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124558541550665754) (lf 846758097833099284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1663147) (lf 8322236423)) (node (node (lf 18144022454287) (lf 1130500274231050272) (lf 18144022454287) (lf 18144022454287)) (node (lf 8486430125394151096454) (lf 122056528609312) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3416479) (lf 963883575726948380))) (node (node (node (lf 204817) (lf 95665028595758) (lf 204817) (lf 204817)) (node (lf 11879653543) (lf 138003609075782) (lf 11879653543) (lf 11879653543)) (lf 6107619411) (lf 3227993)) (node (node (lf 7600842271574581174406) (lf 7517012064) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11215841098488869093392) (lf 999883789201260558) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 827491) (lf 94564711235591)) (node (node (lf 2214797333) (lf 1022420479438716948) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860061) (lf 8559982887014198624278) (lf 68723570860061) (lf 68723570860061)) (lf 7449927759) (lf 126452763689062)) (node (node (lf 87421577519247) (lf 1130531060557086752) (lf 87421577519247) (lf 87421577519247)) (node (lf 15638012103) (lf 846773490995888176) (lf 15638012103) (lf 15638012103)) (lf 3244303) (lf 8456454172))) (node (node (node (lf 1384601) (lf 98964368785460) (lf 1384601) (lf 1384601)) (node (lf 12550758563) (lf 666609714423037964) (lf 12550758563) (lf 12550758563)) (lf 48934106488855) (lf 3457383)) (node (node (lf 14026940559) (lf 1022401787203895308) (lf 14026940559) (lf 14026940559)) (node (lf 1466515) (lf 122055320600590) (lf 1466515) (lf 1466515)) (lf 1071984270166999238) (lf 98964972896308)) (node (node (lf 50031738724379) (lf 1130506870629826582) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548465) (lf 122055857520662) (lf 1548465) (lf 1548465)) (lf 958515) (lf 94564442800156)) (node (node (lf 10625756950164884652056) (lf 1022425978204897318) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 5436448837) (lf 127558247841848) (lf 5436448837) (lf 5436448837)) (lf 3211553) (lf 6862999530218191224862)))) (node (node (node (node (lf 1204359) (lf 963864884700430380) (lf 1204359) (lf 1204359)) (node (lf 810740302977712260) (lf 124809065988152) (lf 810740302977712260) (lf 810740302977712260)) (lf 114912858267791) (lf 3227961)) (node (node (lf 81000833945388945089052676) (lf 1035940071327088716) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 999889286625263628) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1777879) (lf 3539325)) (node (node (lf 7748434236364146507923) (lf 1130485979371716622) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1458326) (lf 720657307998093332) (lf 1458326) (lf 1458326)) (lf 1941731) (lf 117656670437462)) (node (node (lf 18143888187405) (lf 1022425977399590938) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687948871) (lf 999902481704517658) (lf 56630687948871) (lf 56630687948871)) (lf 1024123) (lf 102261292744732))) (node (node (node (lf 1105927) (lf 837765194645454894) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 138003205521470) (lf 1384489) (lf 1384489)) (lf 62128917192783) (lf 3342661)) (node (node (lf 81605370723245044590043142) (lf 6711672922) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131403519221903) (lf 675618013592076302) (lf 131403519221903) (lf 131403519221903)) (lf 8389238813) (lf 6442680327)) (node (node (lf 10671562903) (lf 1022431474152505358) (lf 10671562903) (lf 10671562903)) (node (lf 103916399648923) (lf 7969840197942238478356) (lf 103916399648923) (lf 103916399648923)) (lf 7584194637) (lf 126452763508832)) (node (node (lf 34636831121423) (lf 1130506871300915232) (lf 34636831121423) (lf 34636831121423)) (node (lf 1646665) (lf 792723698129174564) (lf 1646665) (lf 1646665)) (lf 3178761) (lf 1035941170838618140))) (node (node (node (lf 79791760605869320014184452) (lf 1035923580129165358) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 138003609157712) (lf 15637815465) (lf 15637815465)) (lf 14430134467) (lf 3391835)) (node (node (lf 2214731791) (lf 126452159529056) (lf 2214731791) (lf 2214731791)) (node (lf 11879702701) (lf 720654009865863182) (lf 11879702701) (lf 11879702701)) (lf 1859747) (lf 94566926483500)) (node (node (lf 5972959257) (lf 1022431474555158548) (lf 5972959257) (lf 5972959257)) (node (lf 68723570745373) (lf 999889287296352278) (lf 68723570745373) (lf 68723570745373)) (lf 16040911023) (lf 8456732677)) (node (node (lf 720663361889681550) (lf 1022420480512458788) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14564335817) (lf 8560136023695180660784) (lf 14564335817) (lf 14564335817)) (lf 3195157) (lf 8322285596))) (node (node (node (lf 1138699) (lf 102261024571450) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 8559955859918876213260) (lf 26941055082509) (lf 26941055082509)) (lf 122610110881991) (lf 3285391)) (node (node (lf 11879587985) (lf 1022407284762116108) (lf 11879587985) (lf 11879587985)) (node (lf 33538661834789) (lf 999902480899211278) (lf 33538661834789) (lf 33538661834789)) (lf 1908841) (lf 102263641866298)) (node (node (lf 102815008776331) (lf 1022431474689376278) (lf 102815008776331) (lf 102815008776331)) (node (lf 4765294659) (lf 999913476552523798) (lf 4765294659) (lf 4765294659)) (lf 111830139851395718072385586) (lf 94566456066076)) (node (node (lf 10805829785) (lf 124806381371440) (lf 10805829785) (lf 10805829785)) (node (lf 130306155323589) (lf 7969930291925018607676) (lf 130306155323589) (lf 130306155323589)) (lf 3326241) (lf 86867861782558))))) (node (node (node (node (node (lf 90119) (lf 86869875327006) (lf 90119) (lf 90119)) (node (lf 12013838499) (lf 1022425978875985968) (lf 12013838499) (lf 12013838499)) (node (lf 1062963875027697804) (lf 972891874627551294) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3457325)) (node (node (lf 10403029131) (lf 1035930175722487866) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511147) (lf 6936669403027247153164) (lf 103915728511147) (lf 103915728511147)) (lf 122609976533143) (lf 3359091)) (node (node (lf 1812111379) (lf 1130506869958737932) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 999907978457432078) (lf 33538661720085) (lf 33538661720085)) (lf 15638257865) (lf 102263507894330)) (node (node (lf 102264984453258) (lf 1022405086678351898) (lf 102264984453258) (lf 102264984453258)) (node (lf 1613893) (lf 7969714100451206758426) (lf 1613893) (lf 1613893)) (lf 1859763) (lf 95665833492508))) (node (node (node (lf 1597587) (lf 94565516967980) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1022424880169648188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 113813078204559) (lf 3440955)) (node (node (lf 112711552835723) (lf 113256140849230) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 999902480764993548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6107521051) (lf 3473791)) (node (node (lf 10182836931263069331460) (lf 1022407284896333838) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 171527639564328) (lf 6493992585651732906004) (lf 171527639564328) (lf 171527639564328)) (lf 2056431) (lf 117656670666838)) (node (node (lf 4093911069) (lf 124809469181978) (lf 4093911069) (lf 4093911069)) (node (lf 127007486189767) (lf 7969930273233320935450) (lf 127007486189767) (lf 127007486189767)) (lf 14020088513050675347516) (lf 112156226453532))) (node (node (node (lf 1171591) (lf 963865984212058158) (lf 1171591) (lf 1171591)) (node (lf 3288670245) (lf 1022431477776384068) (lf 3288670245) (lf 3288670245)) (lf 114912858317001) (lf 3457359)) (node (node (lf 96217938911371) (lf 126450683117658) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 8559964868217642598414) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14966964382) (lf 8321728517)) (node (node (lf 14429708439) (lf 1022401787740766228) (lf 14429708439) (lf 14429708439)) (node (lf 1126002723126591642) (lf 5903651740395191353366) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15906480301) (lf 126452763508836)) (node (node (lf 10551816850933027127318) (lf 1022425977802244128) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 7047028805) (lf 846766894060372004) (lf 7047028805) (lf 7047028805)) (lf 3326217) (lf 1035945568885194780))) (node (node (node (lf 1187973) (lf 837768495193604148) (lf 1187973) (lf 1187973)) (node (lf 11745468587) (lf 138004280361064) (lf 11745468587) (lf 11745468587)) (lf 14564237461) (lf 3375457)) (node (node (lf 5435957261) (lf 8456732772) (lf 5435957261) (lf 5435957261)) (node (lf 797232803100295312) (lf 7305658328797149446158) (lf 797232803100295312) (lf 797232803100295312)) (lf 57731273252903) (lf 95666438111278)) (node (node (lf 10805780629) (lf 1130488178931875862) (lf 10805780629) (lf 10805780629)) (node (lf 103916332548268) (lf 846759197344727062) (lf 103916332548268) (lf 103916332548268)) (lf 13577312605488510992464) (lf 86867861291036)) (node (node (lf 999886538786652302) (lf 1022435873675477028) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 6107553867) (lf 1044957171152650288) (lf 6107553867) (lf 6107553867)) (lf 3211543) (lf 126451354222620)))) (node (node (node (node (lf 155659) (lf 810742497369554988) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 138003608895536) (lf 55528894341157) (lf 55528894341157)) (lf 44535523106831) (lf 3178801)) (node (node (lf 11476787339) (lf 1035930175722520634) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 6936696424625011425292) (lf 130304007577765) (lf 130304007577765)) (lf 999917878962077846) (lf 3187075)) (node (node (lf 12013707411) (lf 1022431474018287628) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 6936651393026784149524) (lf 99517816152213) (lf 99517816152213)) (lf 892971) (lf 112159112429644)) (node (node (lf 2214830107) (lf 1022413882771505178) (lf 2214830107) (lf 2214830107)) (node (lf 11953940561512800755716) (lf 6936768489915630878746) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 8389566517) (lf 98962757812252))) (node (node (node (lf 172037) (lf 94566322405420) (lf 172037) (lf 172037)) (node (lf 127005338443943) (lf 122058407960636) (lf 127005338443943) (lf 127005338443943)) (lf 8781650092566125297862) (lf 3309887)) (node (node (lf 7527046280383705464964) (lf 117654187360342) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994319) (lf 6124985643284297842702) (lf 34637904994319) (lf 34637904994319)) (lf 6510305309) (lf 8926511111)) (node (node (lf 810731505810817156) (lf 137998239203342) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1531963) (lf 747678906165018644) (lf 1531963) (lf 1531963)) (lf 1859755) (lf 126452763508826)) (node (node (lf 4093878285) (lf 1130493677161185312) (lf 4093878285) (lf 4093878285)) (node (lf 127008023044291) (lf 999902482107170848) (lf 127008023044291) (lf 127008023044291)) (lf 1720444884832075838) (lf 112157702848540))) (node (node (node (lf 139271) (lf 95665833852974) (lf 139271) (lf 139271)) (node (lf 7046832169) (lf 1022431477910601798) (lf 7046832169) (lf 7046832169)) (lf 114912791199888) (lf 3342673)) (node (node (lf 6420178585566483398790) (lf 8322416730) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1450033) (lf 693632412101591054) (lf 1450033) (lf 1450033)) (lf 6510223393) (lf 810742499852582956)) (node (node (lf 2214797335) (lf 1022413882368851988) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860085) (lf 7674539171474529533974) (lf 68723570860085) (lf 68723570860085)) (lf 7584211023) (lf 8926511204)) (node (node (lf 88521357582479) (lf 124809469231136) (lf 88521357582479) (lf 88521357582479)) (node (lf 13490512069) (lf 999895885439959078) (lf 13490512069) (lf 13490512069)) (lf 3260685) (lf 126450683035676))) (node (node (node (lf 1253521) (lf 98964368736308) (lf 1253521) (lf 1253521)) (node (lf 11745452195) (lf 5682263784414951669772) (lf 11745452195) (lf 11745452195)) (lf 14094467220) (lf 3424613)) (node (node (lf 9731956877) (lf 1022398488668962828) (lf 9731956877) (lf 9731956877)) (node (lf 12550840499) (lf 999895883829346318) (lf 12550840499) (lf 12550840499)) (lf 131407277777063) (lf 98964972716084)) (node (node (lf 1269787) (lf 1022408384944848918) (lf 1269787) (lf 1269787)) (node (lf 69823216607263) (lf 999902481436082198) (lf 69823216607263) (lf 69823216607263)) (lf 13577312604388730732592) (lf 810742494416699420)) (node (node (lf 53328528777233) (lf 1022420480646676518) (lf 53328528777233) (lf 53328528777233)) (node (lf 13893198019) (lf 122058944577592) (lf 13893198019) (lf 13893198019)) (lf 3326231) (lf 8456634396)))) (node (node (node (node (lf 1138821) (lf 837764096207568940) (lf 1138821) (lf 1138821)) (node (lf 99517413531813) (lf 16844832824) (lf 99517413531813) (lf 99517413531813)) (lf 12322920480632667160590) (lf 3522869)) (node (node (lf 7453250302387237781643) (lf 927853681746493516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 999887087601975308) (lf 103915460010125) (lf 103915460010125)) (lf 12691792317210438467608) (lf 3416479)) (node (node (lf 14161207443) (lf 1044959917515800588) (lf 14161207443) (lf 14161207443)) (node (lf 99517749035156) (lf 6936669407425293664276) (lf 99517749035156) (lf 99517749035156)) (lf 614443) (lf 963883579015348302)) (node (node (lf 33537051025421) (lf 1130506870898262042) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630279) (lf 846761396502233114) (lf 1630279) (lf 1630279)) (lf 7986798679) (lf 98964502642716))) (node (node (node (lf 1220741) (lf 810743596881182766) (lf 1220741) (lf 1220741)) (node (lf 15503515811) (lf 124807723647038) (lf 15503515811) (lf 15503515811)) (lf 8781650092566125265038) (lf 3195205)) (node (node (lf 81604190059559036492267526) (lf 117655261151318) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 5903633721598635327502) (lf 97318524510351) (lf 97318524510351)) (lf 8389402701) (lf 6040027143)) (node (node (lf 10256777027746147745798) (lf 1130511268139532302) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124558541550600218) (lf 81368021663764) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 9224444023323630321834) (lf 9060712538)) (node (node (lf 34636831121435) (lf 124805307629600) (lf 34636831121435) (lf 34636831121435)) (node (lf 8486466154191170060422) (lf 999913477223612448) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 3449251) (lf 113255738097692))) (node (node (node (lf 335889) (lf 95665833902126) (lf 335889) (lf 335889)) (node (lf 15637749927) (lf 1044959921408114758) (lf 15637749927) (lf 15637749927)) (lf 1761491) (lf 3277145)) (node (node (lf 7600842271574514024582) (lf 8322318432) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11216124826914795126800) (lf 8559982882616152113166) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 843875) (lf 1035922479140667399)) (node (node (lf 3825410069) (lf 124804502372372) (lf 3825410069) (lf 3825410069)) (node (lf 33538661785629) (lf 6936696430122569564182) (lf 33538661785629) (lf 33538661785629)) (lf 8523735119) (lf 8926494832)) (node (node (lf 122606218076311) (lf 1022408385884373028) (lf 122606218076311) (lf 122606218076311)) (node (lf 14027399365) (lf 122057602302000) (lf 14027399365) (lf 14027399365)) (lf 3293455) (lf 6711672860))) (node (node (node (lf 1646745) (lf 98964503003188) (lf 1646745) (lf 1646745)) (node (lf 12550758539) (lf 6936642381429482881036) (lf 12550758539) (lf 12550758539)) (lf 12618104419557713788998) (lf 3309929)) (node (node (lf 10805715085) (lf 1130488178260787212) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 846754799432466446) (lf 12550824099) (lf 12550824099)) (lf 1071984270166999206) (lf 98964972994612)) (node (node (lf 50031738740763) (lf 124804636590102) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548449) (lf 1044917583901868054) (lf 1548449) (lf 1548449)) (lf 974931) (lf 94564711235612)) (node (node (lf 10625756950164884652048) (lf 1022431475763118118) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535388872717) (lf 936852081955291196) (lf 44535388872717) (lf 44535388872717)) (lf 3244321) (lf 810734802801426462)))) (node (node (node (node (lf 1204363) (lf 94564443177004) (lf 1204363) (lf 1204363)) (node (lf 810742502000967812) (lf 15235530808) (lf 810742502000967812) (lf 810742502000967812)) (lf 131406606508239) (lf 3277113)) (node (node (lf 81000834017446539126980612) (lf 112157702963276) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 6936768482219049484300) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14564384969) (lf 3359103)) (node (node (lf 1220629) (lf 1022401787338113038) (lf 1220629) (lf 1220629)) (node (lf 11946737814) (lf 6936696429023057936404) (lf 11946737814) (lf 11946737814)) (lf 2056429) (lf 117656670470230)) (node (node (lf 33537319477269) (lf 1130512368456482842) (lf 33537319477269) (lf 33537319477269)) (node (lf 98530627489893313900199942) (lf 936833390257618970) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1040507) (lf 1035930175722176540))) (node (node (node (lf 122887) (lf 927837186790375470) (lf 122887) (lf 122887)) (node (lf 2751782949) (lf 15235530814) (lf 2751782949) (lf 2751782949)) (lf 62128917192781) (lf 3211591)) (node (node (lf 96216999387275) (lf 126450683084890) (lf 96216999387275) (lf 96216999387275)) (node (lf 96218744414351) (lf 7305586271203111387150) (lf 96218744414351) (lf 96218744414351)) (lf 122609976598687) (lf 9060483100)) (node (node (lf 14429659287) (lf 124809469083662) (lf 14429659287) (lf 14429659287)) (node (lf 1126003273486450858) (lf 999902481301864468) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 7584194605) (lf 9060614240)) (node (node (lf 17044242358287) (lf 124805307678752) (lf 17044242358287) (lf 17044242358287)) (node (lf 4899528773) (lf 6936768495413189017636) (lf 4899528773) (lf 4899528773)) (lf 3211529) (lf 113257214492700))) (node (node (node (lf 1187975) (lf 95665968349230) (lf 1187975) (lf 1187975)) (node (lf 1044931881915957412) (lf 1044959922079203408) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 14430134419) (lf 3440987)) (node (node (lf 3288473615) (lf 126452293746784) (lf 3288473615) (lf 3288473615)) (node (lf 11879702697) (lf 7674566188674247294990) (lf 11879702697) (lf 11879702697)) (lf 57731139018789) (lf 94566926499884)) (node (node (lf 5973155865) (lf 124809469132820) (lf 5973155865) (lf 5973155865)) (node (lf 12685107381) (lf 999890386807996438) (lf 12685107381) (lf 12685107381)) (lf 16040714415) (lf 8926511228)) (node (node (lf 8191075032088930599054) (lf 124805576114212) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15638077641) (lf 122057602351152) (lf 15638077641) (lf 15638077641)) (lf 3227925) (lf 8456503324))) (node (node (node (lf 1006739467) (lf 1035930175722438714) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350157) (lf 6936651388628737638412) (lf 33538393350157) (lf 33538393350157)) (lf 122610110881943) (lf 3375473)) (node (node (lf 14027071633) (lf 1022408384273760268) (lf 14027071633) (lf 14027071633)) (node (lf 29140480991253) (lf 936826793187852302) (lf 29140480991253) (lf 29140480991253)) (lf 62129454243941) (lf 102263507779642)) (node (node (lf 837756402512576650) (lf 1022435872735952918) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13356277955) (lf 1044957169407819798) (lf 13356277955) (lf 13356277955)) (lf 2056419) (lf 927837185984806940)) (node (node (lf 10805829777) (lf 138000520904752) (lf 10805829777) (lf 10805829777)) (node (lf 114912724033677) (lf 999913479102660668) (lf 114912724033677) (lf 114912724033677)) (lf 3227941) (lf 86869740830750))))) (node (node (node (node (node (lf 155655) (lf 783720899202629676) (lf 155655) (lf 155655)) (node (lf 11476983971) (lf 1130512369932877872) (lf 11476983971) (lf 11476983971)) (node (lf 1062962225558880396) (lf 122059749982270) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3522861)) (node (node (lf 11476770955) (lf 102262098362426) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 999883789067042828) (lf 97318390292621) (lf 97318390292621)) (lf 999917878962176198) (lf 3424627)) (node (node (lf 1812127763) (lf 124803965501452) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 7969930266636251168782) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15638257833) (lf 112159112249420)) (node (node (lf 18143888236565) (lf 1130491477735243802) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953832472922519257092) (lf 999887088541499418) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1728691) (lf 837768490630152220))) (node (node (node (lf 1597603) (lf 94566322274348) (lf 1597603) (lf 1597603)) (node (lf 10847144904496058220550) (lf 1022425979681292348) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 122609439662223) (lf 3473723)) (node (node (lf 112711552868493) (lf 113258019897422) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 999906878811570188) (lf 1433647) (lf 1433647)) (lf 12765696388194831515674) (lf 3506559)) (node (node (lf 10268876947) (lf 1022408384407977998) (lf 10268876947) (lf 10268876947)) (node (lf 1405154423310975000) (lf 6936714443421567451156) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 1958091) (lf 8926265434)) (node (node (lf 33537050976269) (lf 138003608715290) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023060679) (lf 999895885037305888) (lf 127008023060679) (lf 127008023060679)) (lf 1720444884832141422) (lf 112156629106716))) (node (node (node (lf 1237127) (lf 963865986091106350) (lf 1237127) (lf 1237127)) (node (lf 3825541157) (lf 1022435875822960708) (lf 3825541157) (lf 3825541157)) (lf 114912858316945) (lf 3178833)) (node (node (lf 113810124955787) (lf 8322318426) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071953480082866318) (lf 5903651735997144842254) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 122609909481630) (lf 8321728519)) (node (node (lf 7895918115861830975622) (lf 1022405086275698708) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 6493947550754970746902) (lf 1548349) (lf 1548349)) (lf 15906472108) (lf 8926396516)) (node (node (lf 88521357615255) (lf 1130512368859136032) (lf 88521357615255) (lf 88521357615255)) (node (lf 5973352521) (lf 999902482375606308) (lf 5973352521) (lf 5973352521)) (lf 3178765) (lf 117656066375708))) (node (node (node (lf 1253509) (lf 8486430114392524308532) (lf 1253509) (lf 1253509)) (node (lf 11611234467) (lf 5903597691702104670220) (lf 11611234467) (lf 11611234467)) (lf 14497235140) (lf 3514795)) (node (node (lf 3288604689) (lf 126452293927014) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 999890386271125518) (lf 1466419) (lf 1466419)) (lf 108203214782563847118798918) (lf 95666438127662)) (node (node (lf 14563877013) (lf 1022405086409916438) (lf 14563877013) (lf 14563877013)) (node (lf 34638576082975) (lf 122055857471510) (lf 34638576082975) (lf 34638576082975)) (lf 13577312605488510992432) (lf 86868935032860)) (node (node (lf 1318945) (lf 124809469263908) (lf 1318945) (lf 1318945)) (node (lf 13893214411) (lf 103358254252088) (lf 13893214411) (lf 13893214411)) (lf 3227927) (lf 126452159528988)))) (node (node (node (node (lf 286731) (lf 810742499248603180) (lf 286731) (lf 286731)) (node (lf 88253503491431971867082756) (lf 1044959919931719728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12322920481182758551622) (lf 3211569)) (node (node (lf 13624270987) (lf 102262903799866) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511117) (lf 7305631306099873546252) (lf 103915728511117) (lf 103915728511117)) (lf 999917328870719638) (lf 3219847)) (node (node (lf 14161191059) (lf 1022435872064864268) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 999881590580625428) (lf 103915996881045) (lf 103915996881045)) (lf 909387) (lf 112157702848519)) (node (node (lf 15944730714125) (lf 124804904976410) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931139) (lf 792718200973688858) (lf 13758931139) (lf 13758931139)) (lf 7852564533) (lf 1035926877187244060))) (node (node (node (lf 303109) (lf 94566456721452) (lf 303109) (lf 303109)) (node (lf 15503532199) (lf 124809469460540) (lf 15503532199) (lf 15503532199)) (lf 8191291231262545068174) (lf 3350935)) (node (node (lf 918828891447050372) (lf 117656066408534) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637770711055) (lf 666610814337318926) (lf 34637770711055) (lf 34637770711055)) (lf 8389353549) (lf 102263507337244)) (node (node (lf 1237015) (lf 1022420479036063758) (lf 1237015) (lf 1237015)) (node (lf 34638710399003) (lf 792714902036152340) (lf 34638710399003) (lf 34638710399003)) (lf 2056395) (lf 8926396506)) (node (node (lf 1302559) (lf 1022408385615937568) (lf 1302559) (lf 1302559)) (node (lf 127008023109831) (lf 936836688792502304) (lf 127008023109831) (lf 127008023109831)) (lf 14093884496544902529086) (lf 112158508154908))) (node (node (node (lf 204807) (lf 95664223289390) (lf 204807) (lf 204807)) (node (lf 7046897705) (lf 1022435875957178438) (lf 7046897705) (lf 7046897705)) (lf 114912791167120) (lf 3424599)) (node (node (lf 7600770206283894702214) (lf 8456634458) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62125695688749) (lf 7674539167076483022862) (lf 62125695688749) (lf 62125695688749)) (lf 53332287299617) (lf 837764097616855084)) (node (node (lf 3825410071) (lf 1130500273425743892) (lf 3825410071) (lf 3825410071)) (node (lf 33539064438813) (lf 7969687076654419230742) (lf 33539064438813) (lf 33539064438813)) (lf 7584210991) (lf 126452763590758)) (node (node (lf 122606352326807) (lf 138003608764448) (lf 122606352326807) (lf 122606352326807)) (node (lf 14027399367) (lf 122056931262502) (lf 14027399367) (lf 14027399367)) (lf 3162383) (lf 7516930076))) (node (node (node (lf 1384593) (lf 98962758172724) (lf 1384593) (lf 1384593)) (node (lf 12550791339) (lf 5903624713299868942348) (lf 12550791339) (lf 12550791339)) (lf 14497120404) (lf 3457381)) (node (node (lf 10805715087) (lf 1130484879725854732) (lf 10805715087) (lf 10805715087)) (node (lf 1532083) (lf 846754799298215950) (lf 1532083) (lf 1532083)) (lf 128108608413863) (lf 98964972765236)) (node (node (lf 32437673631771) (lf 1022413882503069718) (lf 32437673631771) (lf 32437673631771)) (node (lf 1432179320012783646) (lf 936831191234363414) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 974965) (lf 837764092583575580)) (node (node (lf 10625473221738958618640) (lf 124805710331942) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13893197963) (lf 972891874627551288) (lf 13893197963) (lf 13893197963)) (lf 3490079) (lf 8456732700)))) (node (node (node (node (lf 1204357) (lf 837764097012875308) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 124807723647032) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 114912858300559) (lf 3178809)) (node (node (lf 1155085) (lf 112156629221452) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 8560009903114404757516) (lf 130303739076749) (lf 130303739076749)) (lf 1549287205854838808) (lf 3441021)) (node (node (lf 12013756563) (lf 1022398488803180558) (lf 12013756563) (lf 12013756563)) (node (lf 12013854871) (lf 999883789603913748) (lf 12013854871) (lf 12013854871)) (lf 109412288176133264657432618) (lf 113257214492679)) (node (node (lf 1946378253) (lf 137999044558874) (lf 1946378253) (lf 1946378253)) (node (lf 56630151028807) (lf 7674692296060883664922) (lf 56630151028807) (lf 56630151028807)) (lf 1908953) (lf 102260621656092))) (node (node (node (lf 1351813) (lf 810743598894448686) (lf 1351813) (lf 1351813)) (node (lf 15503581351) (lf 138001863180350) (lf 15503581351) (lf 15503581351)) (lf 8781650092016033906830) (lf 3260741)) (node (node (lf 81605370651179753903570950) (lf 117656066457686) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524477583) (lf 6493929531958414721038) (lf 97318524477583) (lf 97318524477583)) (lf 6510190621) (lf 9060433948)) (node (node (lf 10256777031044749778950) (lf 1022425976594284558) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 94905178115550791936065562) (lf 846758097967349780) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 7584194661) (lf 8926511194)) (node (node (lf 18144022421519) (lf 137999447162912) (lf 18144022421519) (lf 18144022421519)) (node (lf 8486466157489772093574) (lf 999917875270189088) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 3514795) (lf 113256140750876))) (node (node (node (lf 598033) (lf 95665968119854) (lf 598033) (lf 598033)) (node (lf 11879653541) (lf 1022435876628267088) (lf 11879653541) (lf 11879653541)) (lf 1728707) (lf 3342681)) (node (node (lf 1187857) (lf 8456536160) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795094032) (lf 6493974567954688507918) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1892579) (lf 94566926385196)) (node (node (lf 5972893717) (lf 1022424877485293588) (lf 5972893717) (lf 5972893717)) (node (lf 68723570810925) (lf 720658407912374294) (lf 68723570810925) (lf 68723570810925)) (lf 8523735087) (lf 8926511216)) (node (node (lf 122606218076303) (lf 1022413883442593828) (lf 122606218076303) (lf 122606218076303)) (node (lf 14564270277) (lf 7305757426680649449520) (lf 14564270277) (lf 14564270277)) (lf 3326223) (lf 126450683084828))) (node (node (node (lf 1646761) (lf 98964503232564) (lf 1646761) (lf 1646761)) (node (lf 1417261) (lf 7305577262904345001996) (lf 1417261) (lf 1417261)) (lf 12618104419557713788950) (lf 3359083)) (node (node (lf 11879456909) (lf 1022405085738827788) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 7674692289463813898254) (lf 12550824083) (lf 12550824083)) (lf 1044962122311188646) (lf 98964973010996)) (node (node (lf 50031738707979) (lf 1022424877619511318) (lf 50031738707979) (lf 50031738707979)) (node (lf 1450145) (lf 999906879482658838) (lf 1450145) (lf 1450145)) (lf 974899) (lf 94565516541980)) (node (node (lf 10625756950164884619280) (lf 124809469280294) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5436448781) (lf 122058407657532) (lf 5436448781) (lf 5436448781)) (lf 3277089) (lf 837756398552432670)))) (node (node (node (node (lf 1335435) (lf 94564711612460) (lf 1335435) (lf 1335435)) (node (lf 810742502202318980) (lf 16846143544) (lf 810742502202318980) (lf 810742502202318980)) (lf 122609573945487) (lf 3309881)) (node (node (lf 81000834017453136196747268) (lf 112158508269644) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707655931444491223180) (lf 846753699786588172) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14564384921) (lf 3383707)) (node (node (lf 83417800140907063963435012) (lf 1130488178395004942) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1360022) (lf 7305631310497920057364) (lf 1360022) (lf 1360022)) (lf 1941707) (lf 1035945570965700694)) (node (node (lf 2214830101) (lf 1022431474957811738) (lf 2214830101) (lf 2214830101)) (node (lf 98531217785703672605851654) (lf 972862187813453850) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1007707) (lf 102262098051100))) (node (node (node (lf 188423) (lf 927837187193028654) (lf 188423) (lf 188423)) (node (lf 3288670247) (lf 16846143550) (lf 3288670247) (lf 3288670247)) (lf 101553310987325458780586000) (lf 3260743)) (node (node (lf 96217938927759) (lf 7516979290) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 7674521152677973508110) (lf 131403384938639) (lf 131403384938639)) (lf 14967029966) (lf 6711115783)) (node (node (lf 10671546515) (lf 138003608616974) (lf 10671546515) (lf 10671546515)) (node (lf 1126003273486450842) (lf 8560136008302017871892) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 8389501029) (lf 8926494816)) (node (node (lf 34636696870935) (lf 137999447212064) (lf 34636696870935) (lf 34636696870935)) (node (lf 5436416071) (lf 999895885305741348) (lf 5436416071) (lf 5436416071)) (lf 3227913) (lf 113258019799068))) (node (node (node (lf 1253511) (lf 837768492777685044) (lf 1253511) (lf 1253511)) (node (lf 3154485291) (lf 124809469689944) (lf 3154485291) (lf 3154485291)) (lf 14564352197) (lf 3490139)) (node (node (lf 5435957263) (lf 8322416736) (lf 5435957263) (lf 5435957263)) (node (lf 11879702673) (lf 7969714093854136991758) (lf 11879702673) (lf 11879702673)) (lf 107598678076773038304280644) (lf 94566456066055)) (node (node (lf 10268893333) (lf 138003608666132) (lf 10268893333) (lf 10268893333)) (node (lf 12685107373) (lf 6936768487716607623190) (lf 12685107373) (lf 12685107373)) (lf 131407076245678) (lf 783713199668314140)) (node (node (lf 999887088878043286) (lf 1022424878559035428) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 15638143177) (lf 999906881227489328) (lf 15638143177) (lf 15638143177)) (lf 3277077) (lf 7517011996))) (node (node (node (lf 1812045835) (lf 102262903619642) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 999881590043754508) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 119311441649815) (lf 3408241)) (node (node (lf 14027202705) (lf 1022413881831981068) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286629) (lf 972855590743687182) (lf 33538930286629) (lf 33538930286629)) (lf 62129454227529) (lf 102262098051079)) (node (node (lf 86871821664394) (lf 124809469149206) (lf 86871821664394) (lf 86871821664394)) (node (lf 13624729795) (lf 6936696432321592819738) (lf 13624729795) (lf 13624729795)) (lf 2056403) (lf 95663551791132)) (node (node (lf 88521290481808) (lf 124806381420592) (lf 88521290481808) (lf 88521290481808)) (node (lf 1062963875027697860) (lf 999917877149237308) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3162407) (lf 86869875048478))))))
set_option maxRecDepth 524288 in
private def p19915 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x145e34185168caf1a0c34046138d16184a31dc68b0cd918be317863a8c9b18bc32b46418c5e193231ac62f0c8118b633186748c23198c31646038cc618422ffc6630c05004e34780128b8b1a3c31a45c38d1a17fa2bdc6850af5016e2e2805a8b7b170c02d45bb8b7a016a2d8c5bb00b5004e2d880128b5f0da42ab859d02e6098c2d745498a921354639457986d605d419985790b3a0cd428a85770a2231a435086950cb6129a198c5a106610ce62d083388667168419943378b420cda253c59f094d138626984e089c7134c2714cdb8096336a64bc045192d0ae612982b8815303dc05444ed809613b2633c55d18cd33b62aa8c6c989b168c6264c4584a2311261dc035187508e60248238876b012c1da43b980960ee21d9c04b07650ec602583b0981b012c6064219806e0862057c033015d02ae01980aa870713641c1412d806a04b2068c04501a1035602280d489f3135c27c4147808e051a069c04501a5033602280cc819f011406740ad806602b2058c033016113de26b84f689eb135c27a44f389ae13ca10bc037042d087e01b821e843700dc10d421d806e08721c9c03907250cf62d1833c867f168c19f43418b460d021a1c5a30685307e2cd8c1e882f011420b4cd58b36335233bc0490ced33ae0758c5499d3053c62a4ce7819a0234672c08f0a69338e1da8ce189b20e042c44cdf8b12046c66e445d8a5a09d4139858908b7116c22e802899bb14b4295809518e133662a884e8882f03cc20b8cd899b70dfc1d94cd9811e033a66bc541041a09fa66ac59f0b3a234265ac02107de32d224fc49f0915334e0cf81a314f131ee09d831a8c5718ac3188c7a8b73166c2dc4cd1982219a2667c3690aae16a62cd85a8999b055462a4ccb8b1614fc2d2c59b0b491816341860498af063c4c24c1784c6305a2d4c5a518ae16a2322c6830c8933263108a8d031e2dfa310c18703362a122dcc5b90c41331e01a8037062931ee3548c7a8c4b18942bd4cc5806a00dc661c2eb0629182634f8608997308f44fc4345856a0d12050c05b19720282338c6710d16190a660c49b090d19be341866e8b9f00f434685cf016d259601e80b706da02e22dfc6890b7e016a48fc64d03e218bc2fd491b92ca24fc48f84850362246a4b2c1b70366259424289a692d3273c4c38923090a06f44b44cbf8ca2178e34685e28e2b10342398714997b07c4657ccaf0bcd176e34785da94a712fc5294cbb869a204a65cccad0b7932de2fa81f88bab056462a45c98c22198c2ea410f821e172265ac3b5086d32ce2c08caa8d0f1a2c343857a8ca71a243294cb18d1a173a657c6890be932b634785c89957011c024831c99530d441a686cc994f03f403c4ca581ba039c49145c180b6170432a4ca38ca61a2432445fd8d1217f20c1c49b091106060c1801d0301308e2ab85931845327e19a8c9f094d32861c0837d08cd327e31586310cc1193e345864e8d3b18c431546738d0619ca2d4c69d0c4216742d485770661327661686909937159c16682c2993316442a885a6992f03c40674c9584de31ba273c39b09cd324e17a8467071e00a262cc2ef18b132461ec80788bef17dc647c5c100b5186e2fa86890c35187e331861e88ef114c23b4693827601e233cc54b0b4d145e33c85168b6716cc3494c8d85de318a2dcc5b90d221692645c5a304de0d02644c0cb086531f663e864e990f161c23446598d3e19622d6c59d0b593216038807503fd320e1d78c0e9193168c4644c138b46304a22cc45708b200a2640c5a3068931fe0a28320891b05142464c7d8d161a8a1f6c3ef07da00a263dc59d0b2215442d444eb89aa13aa33bc4d709b608e232fc5b90cee145a2dbc5b70cbd31e634a865a98ef09a460e4c7587d60fa4014444d889a196a639c4fd09d1317662e86a298e3136426d802898df168c177834498db164c2d34c6b8a8a30fa634c59d0b51319e0658c6584de0b1a631c1450635318662b869c98bf161c2474c5d8d1619c2158c2630561316e12f82cf0561316629485250679308e2cf826306d205cc2d7cc230b5d169e2ce85a68b6b167433885b50d46169a62bc69f0d21182e341860a856716741318369056616bc30586830d493156194805b0c3a170633d85c098a70bcc2c48115063513b61be83b28573012427682b90471314601b82510406086a054c033051e02a2627c5db021f1a3c2f9410d821e04342c44c4d85da0cf2625c2eb0635312601a82eb05e604b2623c4d709e214d2622c2030431310e024826504ce08e2620c25304a20a72211c9c5077e27221dbc42318820edc1da841906fa0ffa620c3cd079e0ffa211c423181930fe2d182690a6930f62ac83e70a6930ee085812c9873092c1914c37879e10642274c3580960f4c03c4c33806602a2618c3dd00f11896343868b0c4930be2ae8436985b1a7c310422985e208a418c4c2b83f604ec0f1444d8b661a82224c44900e21132614c3a90051309e2d1826906be0d02612c59d06d2155c13185ad1847306419a4c1589a6163c2a08c1498430bbc2c446659822199260fc58d0a860d5c2d24c1d8b460bbc19e4c1b8b3a16ac2d6856f0a16169260cc6a10c471a543114c1785d20cc2464c2ef04de0cf23f2c7e51191305610684e28fcb12b43f24c1385de0cfa608c69f0d39303e26b855b046e13e2606c37f0771) (ReplayFast.packedGroup 6 0x4826f7c9930312240a6f5c52d0b0a136c150829d1b6237aa6f6c4db1a7537ae189821a9b130b6c6c44de99bd2254c17f89489bd30c0418189da93ab092412189d49bcf00c401789de833b379c0ce818b1289379e4a981871325379607080e91219378e00c805d0155378604180d088f70f4423d4ddf939a29642678a5e9bbb06344d24cbf826632fc24a4ddb9876017c6d84da582be36926ecccb10169043e08781f0931f263c4c483031289375e26e89c09bab05340994dd3803a04b26e8c58309ae1364245848908320eca6e7c0c10865373626684cb14ad372e26d8dc984b2086a316c62d0b7911ee26b84d908f60ed26e3c255063137162c28caa9b6300d46d847918b0a0c6a317c9e912c20c0c510425d845609721c6c05b0c5e0e323c7c4d70f221e3c27e878c8ccf0f5407c83fd08a1018e26b806300c21422315c3690c56199a6e1c19f034623b26e0c9d909ba285a6dfcdbf11ee06340cf88f31b3a23b26dfc1a3032e06a44c28d9d128d36f63eb84fd0fb136ce0c68db29b4316fc6d04c5b98b60b4a6ddcc51058536e64da89ab0606251a6dbca5114be11cc4bf4db584a608e26d9c9a9033e068c4b089151b63042c6d7c08518e136b626b8dab80ea01cc2844da981fe113a2e0c5c1092930e62de861f1871369e28c8521058d3696084812c9b470d746094da18bea07da10bc203042d2e26177831a964f0bd4139833c95332e2454c818f164d367e2a282a29b3b059c61d4d9b81ea10126ccc047008a07926cbc4550b1136562a18d9399b2169a273c4d509cd1e163bf87851b2312ac3c04d8f875e121a65bc5bf196d236646c8784987b135c61e4d8d84d20d7c60e4d8b86c60c426c4c2390631123625e848c9b0f038c1698099195a183a673c39b19da1a94322840e909713ec1668566900f161c6bb8ce7068519fe33f8ccb06b60d641a984b3100e20e2419c38f0705201e4198cf1100d19fe259884a8c7f18fc33f4d8589f616626c1c2a50542084c13580289b0316341a685a491b312e4255877e8fcb1f9446c4d318892114407984368273008c00e81391a6135fe17882350631044e08a81130b1135f604180ed186602ac6a080cd1af70f9c2ae8d049af3057c62485889ae3156c16144099ae216c2200c4090a3e100248fc0e9123e10fa6bbc2f504e60d0a6bac3230c3e1782112c4e5044935ce07485f50c9207c421f81af081635026b8c5e30b8604c411181af054e03326b7c0e1005600fc08185bb0bb635aa6b6c5210a6610126b5c19b024118d60828187024117b61e984ef0a1110d631a85ec885f10bc21a4b79808600fc5bc4d6981fe11426b3c0f9089d359628c8527080934162a28d048b9f02042e74d63878616fa6b0c2eb0631317e0a28c5f18fd357e2ad823709e9357628f85330539356e123802f007e053c6474d5980a60154193c61f064d355e22f8588822f045c2c44d55820604826a9c2eb0b110816102821a9aa30c5c2c44d4f820a063c0904d4d810a02aa6a5c09102fd352603e80b70136351e65685d09a8b0bcc0144d4380fa02e26a0c08301da033a69fcc691a7b30641984c2988b634c42438141185134ee12b821a9a7312bc25987a6992300e46484011991e016c2f48635026a00441ce48ef805a00ac4774d37810630ca69acb31164e09ec53a45778aee0cc2699c081016d34c622d84888d0b0f343424d2f85160862696c021186530862d18c209a5709a41a040b181ea02c2694c5db0bc9349e042817e9a4b022c0bf4d238aae31a256dc1bd15b534862e685de9a3f155c4294d1d90e2234c10688249a3708dc1904d198222051a68bc20d0b1e138228ac515067134561b685aa9a230db46884d13869a199a688c5570b59343e17583129a1b0d7c67a4d0b85e208e2684c2eb0621341e13282c69a0b099429a48298a7e150c414433b86761622681c0830051340613a8340989b09bc6264cff8af61a422fbc5f703dd33f6037807303fd33ee1c7846699f301b42284cf785da0c4a67ac269067933ce176858899e309a46264cef84e6339e13a8458989b0d746264cd998c2169265ac55b09e5327e22a8466817b09c405e82c699270e1c317805a98e7022c0664c5b8c0616f260bc26f06790436086812c92d3093c120866a9237022c067469f85be0b7403c469581fa07fa347c24b18a91a3612d85088d170b8c170807885b316f430182d88d13098c19c46438c86193c23a442f8a4e10ba342c37d07691a0e17b8c92814300ac05046818b42327a33dc04519cd19d600c8cb48cdb246c4b444e78b2a139a159c55705650ede02583b68cd7135466c43458b460d12310c19d0c41199e2d08c168cc70bbc18c465b8a9e316a19ac5a10669137e26984de823f00b408f420f805e083a1c4c03107110e1e0188386871700c41c5409d8056027204fc02b013d02660158098813700ac04d4135807e04d2099c03f026504de01f8136826300fc0984123805a048a05ac03d016902e601e80b8816f00f405b40bb807a02ea112c0410449089e0208226844701041114125805a04921c6c031071904860168120873f010c1cf43a180860e821cec043073916ae2ce85aa89d31354274463f8d2a19aa2bdc69f0af518de33d86368b9b19ec2e646318cf618fa2f3c6890bcd177634485dc8c2b18c430a46078c62181a2f7c6670bdd)) (q (ReplayFast.packedGroup 6 0x153421d85649db7098c1984cd789f6335a76cc37d072514563118c790a293b5e21d85688a7710f429d85689dab152c2b24cbf82a232fa768c46708d20e4476845158a2a129a769c2031b91363e25e8d8e9da304ac03c4ecf84ca0a72314c0cb05b615e62ae8d068aeb15e460c85748b6f1a7435486290b6e114c634850f8a1e129a766c531058d3b2e0088cd89d9305cc3fd4e779cee13e2762c5191d893b1e0eb8d249d8b359420383d5089d3b0e03682e49d83152c2aa88a883eb011c02281da83e707cc02981f49d7f3184676423384da08ca226c44d18d93af62a58c6c9d7739640c24eb9988a0c7269fc3690aae098c69f4eb78196157475acc891d6714cc1634eb185d221d2757c2710595189631283369d5b032c0f14eab8a520a82275c55109d5333e1a882610a86333a754c8c9164e08e261cc24b187133fe1748cff1b0135c613282db1ae135ae1298d6a9d4f094c1724ea5988a0c426a2c2f11a8939c60af8e709d47032c160465f89aa0f9432f4ea187ce100a745ce591d153a7e0d38a808d3703bc33d46158c2a1a6a74ec2ef18de05ec655817918e13a6e2ac84f289eb05d40b787d2846708cc27a438989ba0e2274cc049009613e274bc07704713a56342842c9d27080c11c410f80fe03840c4810e8d2707840ef80bf0d253a4611084e88cbf154c32f4e8f810a0612746c55d08593a2e08b81849d1318fc2b247ff82e61ffa743c5bf1ae53a1628f853305453a0e01b803305353a060b781750fa139fe1f384049cfb0d1c4644e7b9c2e0782334cb6d036e2bea176c26905da0d841a1457b8af619a273cc5190a4e0ffa73bc04b075a00a273ac0f91c95239e27e88e69ae308dc6b84093812602142024e73808e01140f14e6985ea39a46404c898aba3222057c085015d212e337865709c209e42b344f58ab60b0c42584f49ce304240a34cd78a7e162c2704c9b8a8a101a12fc25f19ad1a062ad8d5f046e13ec64d41358d22144409a457582ea16b42d585110a1e15d43404e6f981e357c1e983b09a7715146cf8d3b054139a600f802302fd181e1ab825f059e307c66b86070d35336666c8c68800f054c0034e23829a388a2f6c2550bd9000601f8000985312f461446838b0e1a0a6fdc1531bf537f60a68dfc99270ef46494e6189ae16226f5c51b1bd511762d1845c99c7012c6714e5d879639a2718c0d91cb904ce08381329c3b19dc718413980ce04e26b7c14d1add339e2aa8ce69c1f05547304ca7808e329a706c0df1c3937e60718e0c873f0f141cf4dd982a2383a6d7c0331b5d35ae0788df89a93054c6b54d3981b23522112c24304490fae2558d3884d70fac13544e78aa6139a6a1c0d91a8534be12b8d2e92d316444b448298a7220a2335c5910cd50b5e06e82d71bb2183270bc0831c2d37fe0788dfe9bc303b46f044ed879a13b2622c037188939b62ae80cb059504d661683308023142c2868d3e8007118c2c440018022000c000813499cb03c40688dff19c9246e079841f03ae246a735c55d0861055e082815703260482734c24f1ccf05742df400b80160e1a732c0f71c9531ce0788c729cc714a429984369cc30c0c0924e5f810a35346198c6b030939761fc8d489cb71464294829c9863096c6184e598126024429a4e5781fe096c1724e5581fa1142055c0f90155329e0b08ca699e7168c67942b5856a03c433d4d8b85d6362a164c3cf07650b0616485290581394e13282db1b4e0a82728c6a90b59393e2a5858d1b253936176835d0625391e72383fe8ccb0d443cc44d18cf219942684e4b810a30ca724c5391b0109ae052826b0129391e2a28c33080132e60818cb89aab052c6aa4e45876238841da41178232045a721c07d01b2026a09ac5e90269390610082229c7f0dec1de8386821f043c04d4e3d87a201e270ec0811c3938ee0e781fe9c73109c0e88d4081570ff40554e37835e35f2152c30306550a6e14d8521054938d60218df09c6705a470a4e3185e61622694c0f5186532f603f809a826705340d88cbd026532e60a58d29197138be28f84369c5b071c68c4e2b8226051a714c3d10761389e2f981f89bfb040c6fe4e25810603b40554d6384b230d200dc0431ac5006600b801b00f1005600a801900f138660ea8e189c4700fc0d885f69927010c1bd8c929c43156427a463582a618d270fc1190309022604380890a69386623e8e18800f00b40fc85f30bea176c2df80070241085e12882169c3b103405b4e1b837a34ca6f8c02d1be11e363cd878d069a1f821cfc37b09ca0e7a70cc1631a31385e0768c329c2b00cc07a80789c270f6c2284425877a0dec1ce83870b8a18f215dc425085214d215ac2b5057614d2708c1d51a31383e23981329c1b09ec04e4e0b804e0eac11c4e0984820c8a703c3d309de336a702c16308fa051a193c3270b79089e2ff8226822b120408a81469c07091c1914e0188aa126c2354d299a520482001c631191e000c1ce4da181ce36826ffc08d056a03426fec19f1bf707c46278120986303fc6184df9856e08e400f80d08c431884536818b14e91d7e3b5876106d21d7a6f7cdef0342062c4794de9811631c26decdbd0fa936be6f18dae942337a44ec8a11060a25426fbc0db127537d62b189c890cf13944334df38602055408f4cb9820604c24eac9d5197227a26f8cc8f0bbe) (ReplayFast.packedGroup 6 0x270451281ff06e2074451a8a01058e24cc1568848812f14ac28d8397012e101c1cc86b78fa212d43d24399896e12e444f43979e1e255c2c1846702ce2924291852b0a5a146c4848397096e12e439a889f1b620ffc4cc80f9031a06644e08a2503fe0dc40e88a3514020b1c49982ad10990e5e4848a490b06119c23d8a431e1e255c0b385230a5614b42c2851b0d6e1f446d884b513321e941ff80f9072e27040ff81d1146a32044998797065e28941b88a01058e0ab43bf43978b06119c28d852b0fa212d43d283ff07b61adc7878957006a059c48480f900f208ec6d8899909ae1f3435984db09b20e5c0528029020204244bb81b1029a3c3c4ab80350d1628040738e2303de0e6465743978476242478789570d6e36c44cc84d70f9a1acc0218e171266036c0d98a1702b207bc2fb85f1072e173a78cc8ad0f8212e44574eef808a1daa69ec4d709b234f26c4c0ef03fd32be6578dd48cef148c29686771dde16146c48161063527c6020803d13e13c5e14a821c882b136c26c8033082927c649989f11e2b094c15b86769e27135c11d824f14960f742844f11849a006a787c11d1e1b160c2364f0b884e12141dc42438082090c2dd4ded8b0a0a241898dec9e13020c0544f078a4614b41638f029253036c07389289e0b06dc48e47ff8ffe3bee0d881b3123125be4b7810912993be624d85988fff259c0de89208ed700d426d84d90116042c01444f589ea1ffc3b54ef78be207ba779c58509b6331c18883131a5e3bea776c89110ee21941a9879491233bb41ac834b11213bb63f7834d0f4538164b6898309ca25e202ecdb100ba392a520ca410ef537ae4e6895d122235bc4bf4dd79bae27126efc40b09d9375e4d784e513a111ae23589d098af05e40bd8c7094832904448835b0f4529061a8834f0fdd28ce00a8c32919f233c0cd81891289275e26d8ef891cf23dc4d8827b135523964b1891d036e261234bc255047118ee423863b0d2e307a467cc57128d228e123824b13ad201662283188fc70ff41c9465f899a293223fc4d709b211fc1da446b9bae26aa0f4c4d7119e1f8c0f488e711c907a623581e905f2161418d831918a23694317446b83d2161418c82f90f223c046d68dc50b0609542cb8c9108d507a62c28a33148207a412d837306323bcc32f41e98f223c046d684d71b8a1f8c291852b0a5a161428d831904aa19dc2cb850919220b1c3f788e307ba36241bc8ddf06c6076470b8805080607a445189c913820fd447b4d899dee07fa520c7e310ed28ce51987e3119e148c296887706c620bc1b98a0f059e217416182c7188a385c4f4827b122928ce3f1858509ae136c43b83111c0a08546c487e30a5a30744488a331b8a37ac5204e058b0a371e32f83189483290419789a891af076470247e38fc620662cb87e99b8e3c123f1c8cf10321f8c46b88cf10321f8c26b84fd097223723f1c4d70fd213f43f1481990321f7425587d2903337142c2881913a20c6c7768961006a36ca776c4db09b2061c0cd89a9122a02140888033005120662cc8dc50a5a16141ba8377183a28cc18c835b06a63bb440c4dc79b8a16142cc8dad1e02371c64848d78972235a235cda508d53c162c184669e07095433b4f0189ae3bfe038806f0a113bf62c282b706313bee0848cdc8513136c1448ef984ae086277bc5230a5a1e440e682c69beb27446fa89b09a930f5c234400d801a35226dacdb506313bd633b83189de70b6c33b4ceb849633aa778c9e114aa13745214de9822237a2474c5850631233e47088e90956233a777c0ef058d3bb60b4852d0a360a8462084a11c293bae1ed844e9dd3122c1ca84ea9dbf115424544eb993231742754e3d804e08d41d94e2f88aa30826b1c4ab0e85322628c8e2e8c2b322469e8ede8c270d6477343098c2a0c222a0c0371ac50c1e023804b091d0a060258e3c84ff1a8c30986a50c0a19bc2a0826105d20d242c7820d108e09fc18382810612138c1e2824d199931a61ae8d0f182630740858d4a8b6f155c2d4451584420c7a288c1b316010ce622985b70a2a0ce4350851118d134f61e783b48b7316e419b45a98b523ba42b98d3c9dd331a42b785a89dcf14e42d24ee58ae60cda771c25904311966177835d0621143e608865908a6143c6364ecb8a96364a338c5931b2510560428028826b13ac33884148023004476581350b493ad60ef808b03c5373e2238dce9cdb0bac6314c7f8a660ffa630c34719950a0614080e304fd16b663085ac98bf0da42d645778b5a16ac2888576910b152c2d6484389fa139a316c3690561153e2a6854f1085140e3168502885b10b443ec3d107690ea61d4887c8f3b126c26043a98f3a221207dc145097a032c0f180fb075208ac62f84890b0e0c6a62fc16900f20f441ed842e875312f462f8c7f1cda0ea41388d4481f7032c2ae80fd01f63ad20c1c45503051e76256879c9dc3007c01181849d9f01f405a428f851e399258dc16518752a2e54581a916353a7600e8e6980da04b268bc11d08d9313e627812499a7040c6f8457586d615d232fc5851d49167e2cf865e87130f141c4427384e639a209cc05f027113ae2c884ea90b714b474e48478a82345a204c0410811210616d8ece8cc3211c42d839b108119766698b2103522a52289c65d0cc21a1c34e8513066d3b7e0658c2e9dbb))) (q (q (ReplayFast.packedGroup 6 0x14ac02f45d189b20f641c983f1072a00f405985230a5617440d78d3911ae017e218890d00321ac470a825b04aa017c50482ab13e922566aa810711da376445345d1872a02cc44a88a10ba201f402f890981fa22922e8c0b3072a228444a84d907b20e4c1f8803d01721744656809b00be235e21185dd07b2135c284823b04b2240447d802f1c1e227c47688a788ca243a452c01903fd017e1ec85230a5614b4218890d0d6200643be805f1c2922861ec8440912b0f642208895054e3c0c4f582ad13dd225615582af1129227e1e08e66912b0f6426b868d13fd16fe26b84d913920f54211839311ee0fc4015807d01b2026c2e585c7196202e415385bf1e0626bc155868d136116fe01e89d10786224c4e58465128e26d40aa824f0b7d224e01e8e5d136912c600084b0907b160c26c8d490725191e27e87bc896314ac1ca8523016610e421887bf0f6a12ac3db40df88fa130202fc2550589000605980970a4614ac000805f130a123c21189c901be064c4a38465139613241e384b107e2173c21889c5081a10fc3238cb11c1a05c445245cf81be02cc291852b09ae13b4342840b086610fc24286470ffe173a258c423139202cc291852b09b20e4c1e6843109622712247c985032e23da02fc001091e017a258c40d0961017e1ba805f11e606b44c9405f8332065c48140198072160c26c807500e6017c036816900320e4a3f1c4ad1e3104e6296852b012a00e42c185850afa146c26b84db09b2012c1e6868519ba0e4c2028447083204e40ff81411852119466f413982d204e2247c0b3012e148c29584d709b203d4211848f09da0f343428433072612f423d87e303fd123e00080970a56108c29180b30862123c3b588a5096622aa3f1c0390b0601cc02f80199da200623b5c4b9095a229a330c16503fd00662c1839108d2059400c812c896312c444a84b3112512c625884bb114d123e211848f133e06641ba8a28891f135c20584ed081a266c0cc8375144d108e26c83d50fc5000605980970a4614ac26b800108461dac04280ab086613b438a876b09ae025c291852b01660214055843309da10542c1848f12ba29440d58a2f051e282c05985230a5a135c51e82c7055a1984259883c8f4b0da40f4476b92ba06a4488471594b2103452846f982c238b220ac0470222105202dc4d907aa0e4c1fe805a8847000404b858309b2108c1ea839308d20ff41b881cb0d7703f435cc16903fd108e21181cb030214b42c283750679192607a81fe8883135c3464423800200f404b852b0a3613644a389c901be1ae41eb847b1c320e4c21189c512ce0fc42028093035610340a58103137202a44d886bb0c9211042cb8df48d7700b426d85dd0b7e048c11d824505f2086c4d546b9800212a62c1846886e3251c02dc1a911ed000604b80390a361364232810b0002016c1b884a918e2024c326c3930bc70f642cc44a99392272c05985230a56011c02584a912ce10c438a89c486e3059461d81cb18d2060202dc0010216119401e80b30a4614ac26b84d914be273452c843309920f1c06f84ed14a2103402d83931b5e0f644888a6300560fdc21f86491cba287202dc1651876042c295851b080a024c02e8cf103090006232803d09ae13641ea839307e20ff400084ed00b6297c48889cd14a200ac03e80d9035a05941e08a2f18760c3c50e89e702ba091c2df85cb1bf20dc4505405b807a160c00a85e3139623dc4e28471091600ac06c81ad078236944dc830f135626d4123815d00b6193424b45e3802a272c47b89c501b206b44dc85e300da113a2f1c015136a05741e08c3b1c220c3c4b389ab08e6356c32a8496802b05940e58694800313641ea839307fa119405980390816111c2f18419002a00040b281cb03fd00064e588f7138a03640d689b9000236b42cc4001936a05741e08c3b1c220c3c4b389ab08e6091c00040158816042c01e85830952122c638815f1c7607a403d8015139623dc4e2823b005603641e089b502ba16fc4de85d312c9178e23285230a56160c26b89cd086e05942a084890d0915060e381fe899f351c04c41378bc604da254c583008e012c24543eb808a340a16bc2ad05ad0e5e0848c7083170fac0c584ad096222820c5c3eb0fb612a43d74097831607a45248585012e3c046d68397138238ec18d4097812e135c5258dbd09561f843f384fd0fd50e5e26b8597148e285c0ae8397148a0f1c07484cf0d761ae465b87d712d2317464c418b8316292c04b84d7095a12cc46d88d509fa237a176c10911ad062e6d68f0100c6292478789570a4614ac2c184d70b2e291c50b815d072e29141e382ed14021a341e983771382062c21884c5097e122c1b981d51de636920c5ca4501d227c478789570ed615044cc8c550316091c512828913bd0bb652280971492135c26c824b01d60bb4499854118aa010c01f8a431e1625da2a0cf0f12ae00d40158de71212372c041812918e10bb652280eb04963c3c4ab85230a56136c059803d18aa00ac6f389091dc615046e58db1148610c41768999081a05cc37c439782ba36b4780806314923c3c4ab803509ae0f7461b8c311e26113c2848a431402107c12c8043078224cc6f380dd18a9025e04b87290f92292478789570a4614ac2c1852d0a36230425d8467112e059c1ff840701f236c44cc818d0332) (ReplayFast.packedGroup 6 0x267c0c6813312f6121452c4151878e10fc651849481bf0004031815b012e0f6425484231b9a037c52683c70b7e018411d825504b236c44f989e113360104017818d196d037e031809707b212a400084231b9a135c06f85090782010c0ad80610476096412d8db1131a26240178da10b8206bc23884731ce2258a06fc0630002025c2118dcd031a0f04021800102b6025c1ec842309ae037c284823b04b20b644f140df8002136404b83d907260fc41e0804302b6135c284823b04b2126432886550ca632c46478d73029600bc4924063812e0f6425480010846373426b8a5700c636c44d0818d02a2293c02183bf0a1208ec12c80df13ca0b660178cb682a300040c6809709ae1a14238813312fa121452f414b8366383202fc1b100bd048e07380e111fd0396021804113e5037e0ad8159143502860748df680b7103448f4015805a00bc4a44001812e016c00a8000813f107c227401993060f0c4bc4015803203bc0ff81cd0f21000600a805b0002025c05089170b0a24ac1ba892f062606ac180807f8f261e2c255878880bf041c65f4015812e00541ec84410a4614b42c282c71e060c6200ac09707b2110426c839300b600e4291852b0a5a146c02280ef002a017c03f8169080a324406f808304aa0b0c066407f812e016c00a84a900bf03bc02283d9088213641c9852b0a5a146c0b28c91080a385c12c83750539005602d80ef012e0f642c1858509ae04e42278509083e09542cb848708d2005418e405b812e0004490805f00b6160c2cb846880bf136402d83d90726011401c852b0a36136c23289cb00be272420283c701da020c01481010212049c09489671922372c0a8823b04aa096c4d589af136200bc10080eb0811017e26c805b1dde261423289cb07b20e4c1f884d7084604e422088f70a1227144da89b10a82065c11d80430782057404f405b814201fc02f89d10b0a251c02d8db9062a1e3a02fc05f08ca090c4e5405f93a227241e48947024623dc072814b00be01fc4d58f15135e080402089d1049200bc01c85bb0bb60b646a7898485b33c544d780f1008a136c26c808b1bd200a44b381010811052e4e4812311ee03944a389d1079201fc4d58249005e011401c852d0a3626c46fa88e7053e1b641908de912ce052c16c432191ee233c3bb4123928e017c02284d909b600e404180290202251c4e489d100fe26ac2c1812301d626c478a89af04020c8415384971bd226140c98db9023e17642e182250796271224bcf150ba10c8678a804509b2136c01c8083005203b42c28de1019a0c84291852b09ae07640a08e948247274403f89ab049200bc4e483c9092e16ec2ed804509b2136c01c8083005204044a38db90245125e2c18043007e27144b383cb879a11fc234407f93a20114295851b00fe26d412780a1128e37b441e802d02aa1014076824313960f5c4e489b101d637d44e883c90072135c24d84a30d0a01e44e282510086375c281424389221662050c4650b3101fe26b8139138a0f0c21188f70056136c4da807f04ee275c10e8c4513620be44d780e304fa26e4187894700b6055409285db048501fe4da824f09ae04e44e283c3008613641ea839307e2108c47b807f08ca251c6f6805b02aa26c404fc0e3014101fe26c83d507260fc421188f70b06135c4e58469079605747778985032e01fc04f85cb0ca6125c23889cd0d0a107c4e284c108e607644b3454189b609dc77188e681bf136c26c80450106037a09cc41b09d9037e01485830b0a07340e4811a802b07347384001812e000400a813909ae025c20584ed0a56160c28d84d90a821c5406f846502ca178c1c9840501ea38ec24584be8bc7037c23285e281bf160c23484d7081613b438a80df0f2117462c2832081bf073c06f4541812e0f5407e84b18816113a09cc4d7081613b426c89c5081a27244e683d508460e4c47b83f11c86172c2ee813908ca272c47b80d9005600f4059889313a2110478389b1135e08fc44f89b48273160c4a384691aaa259c70c89851a9e017e0aa89b4802b000404b801500be271409c84d9079a0e4c1f884d709da012c05985230a56160c4e4843308f6272c1e384b108d236c426485cf130912c6295851b080904e64e284d709da10644e6405f812e136402f83d501fa108c1c983f10272242c4508d3882730f5426b84ed0d0a108c07e80b3114a04e40e3849b1ba1017e059809700be14ac29180b30862025c2588541012e0f642dfc4d70a11150605985230a5a096c12a8a0513e60b14155877c896302cc291852b09ae017c218854114a9017e291852b09ae13b42198685097a13641e683930a36366c4524015800202cc04b85230a56135c1ca84b10b7e017c00a843114ba15063dd86470f71005600a84d907aa0e4c1f88d39035e242200ac42301fa00f4059891507860ddc47f80dd049a174400a81610a81005621188f1002a23b42e9c14b19a5005621188f107aa0e54291852b08ca243c6e884730f66005421b45d181ba108c01c88f30ba223c40de8e1b0ba617742f388948ba3093406e83c3007a02cc0238cdd020204244768df102aa240202fc39507b2174406c80dd00be108c22088fe8ba313641ec839307e20e542e885cb0ba6390c02f80fd0846110447f86b1017622860d788a48d630a9c1558f0311f9017e1ec80b30a46)) (q (ReplayFast.packedGroup 6 0xfc448a8e27001b32b42ed800c800f005404b806308ca20f4295851b080a033409c800714ba283c111814a800f005402c80070243093c12689fa80b3025c26b83c90786048452685f500960164276400783ce033400d80070001079e000819f0035052e00d80010296067c02183bf0002006c0a983cb0ba626a420a89828297018c52a847b14c504e62cb806282430334000801b02a6025c031846505b207e2066c015000203a40738a0880b3177428d809700c6119441e852b080a000400d81530072148c23d8433010631c4080819f0241006e04b806308ca006c23d895c8037000404b806308ca146c41e852b12b2006c2028139063a10544a1814d010a0fc400a894d01ce256c1df84cd00b2110c32085fb0c96180c0fb81af036e245c07680cd1c2e0a9c13b82d48273025c0318465107a0fc40008015129a039c4ac801b12b60efc2668059088619042fd851b0a5610140f981f9029a250c20a8945036a255202cc015012e018c232894d0ac6165c4b0401b812e018c232801b12c2025c03184650002108c6e188ed12a2056402c89171e020f5c04f895c80b3000400a809700c611944a680e7107a0fc47218cad0be607bc0db81b300b2257200dc09700c611944a88015012e018c232894d049a108c476802b0002370c073883d07e2056400d85cb1c8610244ae89171236251208dc09700c6135c24d868481cb018c04b84d7023604e4072899a823724dc23d893c81cb135c09c891b14a1016e4d489411236298a00ac09700c60f5c28d8465107a14ac00a8405088200040f3803909ae039402281391e2a37b44ea805b123637a45318a51078637aa02dc09700c60f5c28d8465107a14ac00a84050882039478a8ded13aa135c09c800100b6054c07f8495089e107c53189a51222294407083c3072d0396000805b002a025c0318465107a0fc40a5847b02360394475891d03e3038431a8d210811039604b851b00c6119441e852b002a101424a83d708820004190805b02a603fc1f8803901b60394023816319ba01e4080823b024237c42ef85cd1c8624541e1890a8297016c28d809700c6119441e852b002a101407f849507e20f5c291893d1222390c22785cb086e177423f8d5512fd046e02d809700c60f5c00a8441000211ec70c80e511d6250449b8919078635bc127892a81cb016c04b806307ae146c232883d0a56005420280ff092a0fc4072811b096234e208dccb911e1039600081b7037625d202dc51b012e018c232883d0a56005420280ff092a0fc41eb800111da2574227840b083e245c69c81b7036601664a18e191289005604b806308ca0004211801500b213344ad4059802a00042668001012e108c02c80a102a6005424c828f09b634bc03183d713c624ec4cf803d14b211ec220865f14ba09241e183ca80b300040a9801509320a3c07b80970846125403183d708ca00e42c18585008a020c78a8c710202046c0b1847f00f2039432f823b04b601646f883bf0786297202cc00102a6125404b80450072020c63881010242178430f84db1a5e108c07484c113c60c0c50c401589320a3c26d8d2f012e108c031846500020054074895b13c6267c31a8a190bc20c0c6ac401589320a3c04b8423092a018c232883d07e200040f3805b12b6251400a89170366052c2eb8cb10c8217c40f88059087e173c2068958829700040d9809700c6119426b814b1a66377c4ac401589b634bc04b806308ca016c4a4842312b612641478015092a20f41f883d7000200e42c18585008a020c78a8c711296254408d8041047a056423f8959077e3a1a02dc0f7012e1254000803900b601140418c71020237ec0d78efd0199016e24c828f09b634bc04b8423092a000402d84a90a0615044b184db1a5e025c031846501ee00e41eb8499051e263c211899f0b0a0c54291852b09ae058c23f80790862096c129898b133626a420688668a8304140d98dfa8a0700040a9809700c60f5c495891d1276249448c824708fe24dc02183bf079512a6000812f0a05016e0008153008e012c254805b0a07040c6fd8efb1e09016e04b806308ca20f41f8800112f224644b183bf00b512a600080a1127625ec0db8dfc8933000425484cd000212640a984db1a5e025c03184651422125409285e10c3e108c50c8e0313c5130604b842309820002254c09700c6126424a800102a6136c6978465142204942f0861f084612a4260c05501d20c8c50c44a9812e018c24c84950002054c26d8d2f08ca284409285db1c4d126604b806308ca136c697801501ee108c24a83d7000200e44ad84cd01d21e44023816308fe01e44ac89510476010c1df8159196d125604b806308ca00046e1831d051e12540d28952892b067c000431d812e018c232831d00010036006809a8813062465e43cb830e04146f84397820a38d2031c0630b310c8626b803d0d7e1b044a084fd0d85088e1258a20801f003c1114063812e018c47483d509ae09542844063812e136428d80630a56101432640638002025c01c842300c6035c07480e701422824022808318e21664254825b024e324202dc1b300b50c760c6819f12890b660cf895a81bf063406f4151808e0e5a031c0630b31037e0d2899280c7136404b83d907260fc425480010846373426b806302b6037c02584ed0d0a36c4205847102a2) (q (ReplayFast.packedGroup 6 0xf4561804116ba2de44c0897f057a0adc15f82bb16c614d47038b7d00c62de41bf83e10e2e02840548e6f181902a601e804100860e9c3a887590aa604d2050ce071abe336a031c03d15862de42b18b7b00b70f3c20d844e801300f4561804116ba2de44c0897f01e2094c15b82e50012016c621804116ba094c01e8ac301e20adc172897f13022de4004805b050a2db4046806316b600ec2788ce51896382c5b3831b05fe1aac6a2400980822d7401e8ac3056e094c07882e500122d9a04cc3cf012f106c2254009852629fc1488b6d007a2b0c13b8005009a014400485fd0b9602640d0837716b1018e141828d00b500260208b5d16f200244c0897f04ee025c02d82850506018a04bc27705220a34031cb6d16b60bfc107405b856e0aec6b584f119c9016615582d280ab01bc0398dd31865014e230858880371e842558796803300cc26d84d907d5004e295851b080d003600083851e19001e02b80d70002038406d8007001a379447580191e2a245447e801312160dec272801b11e2014c4798107036201541d084351ba90156009890b08e62444487841f1dd5014e48d89108037038400680071bca006448a80db11d63c5447e80131216139402980451bd2006a029c00109ae00dc029874480370034070800701b623ac78a88fd1bca006448a801312161394296858509ae23cc00d890306860ea4197890680a7137447d401b803600d40a8800d01c2001c06d88eb1e2a23f46f28019122a004c48584e500020a2447d84dd11e614b42c284d7120e32040da83a9100603143d288588037038400688f3000e036c4758de500360a2400680e1000e036c4758f1511fa23ec0008de50032245426e80131216139426b8907036a200c0ec8910803723cc47681871e2a23f400c89150a5a161448183430036241c26b832f036a0ea43b084e5018e016c485401b9e2a23f400c8915008a135c483832f036a1abc1d4876118e213940a08d3d1215003600380e900a6136c0198d2f001a028478489e3008a020c78a8a2918e227d4080805502a2006c4ad85e1060a187c7048a1880ab003400384970141006e5148033082a05440ce895b060a047a006c0590f220f6c00080db001a006c49b837b000e00644a084db1a5e249426e803300ae035c023816300f2094c49384e500aa18e41c54055840201541134059800e00642cc401b81b6003402d84191279004e20d805a801b00340008385008a36c4786400d808a00cc0418c71000e3c5400c84db1a5e013406b8585001a006c64b80d1054e0d1402c805b027e040400084d712c625ac4b689791c0a08041bd82250752004c300405b89ae13641644059800e020c06b801b01a20a9c0068045006631c40808f150032136c697805300aa260c4fc89a913d205444b0818700b2047c2ec85c31c81006e0228033010631c408080070032136c697840b083e106c00d405989b634bc3174013800200c426b820109ba004c0bb88c4803716140038f15009a0004018852d09ae27dc4f389a514a2298c100837b09ba13941cf88c50c7a004c6408177111900661ee8440801b00340d781b11a82107c4d2400d800e020c022803318e23c5406b800d01a2102c20f841b13ee04040298131000e015c2f4863114a204bc000837b073a0e7c6db8a6307b61102006c4db000e34bc0418045006631c478a8055054e00642f5800d0bfe262c7208988803304040298130801b001c153808301523c5426d8d2f00aa17ac30885ff003200344ee8e4113dd00664f68e4113b50036197836e800f039c091892901d22824003800d00020e142c184671c4a0fc4505805300ae000420f847b140a0dec1c384bf0c6611c409b4015833e06344a68db1131900360d78d41083e282a003c0450066020c6388001070a160c68b896e8003025c0008015000e048c21180cc800f000404b806308ca001c6e1801b02a6005426d800d003208ec090805b0b96177409282f90436165c317400d800e006c04b806308ca20f41f88001001a07c4488847b12150036000809700c611940038dc3001a179428d883d0a56101400d83f109ae039402c81031aaa06dc2ef8dd50b9a11c472186851215016604b806307ae0164528847f12fd016623d89791c32266a00cc001012e018c23280071b86003441e801b02a600b41f88043072a16ec1e1805903e2016c2e585dd1aaa165c4d48a631c32006202dc001012e018c232883d07e2006c28d852b080a01640f88dc31c86165c02d40598b2e2452003c0070002006c0a98015012e108c02c8415063a003430c811a80b3025c21180590bc2187c00380010036054c00a811b899a282450c824b06460be426d8301060628a478b89e280b3001c00d8001033e13346aa897a801b025c031801b0002176c31a800708ca20f41f8800d1aaa0164211811b082a13344bd411b800e0004266899e80b3018c47988f11c322442003c0010036054c0168015012e018c232883d07e2001c21181231b86016408d81390be617d400688ff1e22242a09cc001012e018c23280070846370c00a81230036054c0fc40598002025c0318465000e108c6e180150246006c0a980591c4e000404b806308ca370c00a81230036054c41e83f10bb60034092890105f20c0c6e588fa80b3000404b806308ca001c2118dc3002a048c00d8153107a) (ReplayFast.packedGroup 6 0x1f72012c021004a061201cc08b030900de13880c9012900266628008806b146429482a2802f0b3c12f4009802e002437380390e0a098c3ae8037069a0ba43ab85390d9200d46c04039802e1d5c3ae80370e8600e436e806b096a1c4a01cc0170eba002437386070e9900de00b86f6806b1a44616833702e61cda019c69d0d52221200bc00900ca00cc01b8069006a0b3417283731d0a005c3aa80a90aae00cc01c873f0e96014429b867d0ad210e421e87110a8a100a01ac0170eaa02a401a8039019a0b3c36d8e8306c60d1c1af86f50e0202b42c98e010e49033600b80cd0e7d014600b87550152155c60886091d7a344439286cb00a205141b485150561033600b87550152155c01a8033007238043928ebd0d4a195c3a585370ad210e421e84010e2102b61748d3e8153002400b86e481430d34033406b806600dc134835f1b3d019e1b480e4802f005c25784b50e4d005e00b870b09561c1a00bc0390066100421c80ad0a7200d470080671daa13ec00b4067815a19f46088ebd0e3612ac38c4017807200d423685871c020194056800900d200cc0358401089e0f9c203854505ca1464205803700ce005c06680a909fe13f428080a109e630dc20d8a9b177e2cac5e48ae30352038c01e8e310ba606bc0a38b5a819b033405480ad00ca00cc01c84fd09ba02845538c3709e503360568065006a00e405484fd09ba02842798c3716860194004806905ca00e45ef827b198e2fb418186cc815302a439c40ad815a12bc39740ad998a02b438686f30dae1d1c29f84d30199039613185b6815b331405640c386a216a2056c101001200d401c86e1018638042ab8691015a1c82066c0090dc2155c2ce8033007236342a286fd04c60da468986270a2e0f8420340c380121b8401b8ccf183e1bf432c86f2813b30b4608836b0aed025e0a2831e80a31c943808c8d0d95002604b80350072380400487250b26030c3528657019a1cfc07286db04ca1d542a5853700a213ec27e809c80a300cc01b85650ace10f416680510e210396352866f198a1bd442384fb1abe1d4c27e8754819b00243a540c3812e169c2a58754801303943a38539007200d470080c3019a331400485a50203163437784ab0dd903960618039006a3804662853f019a332c004c3471192002465486ce819b025c34c86910cae304464c80cd01ca152c75e86d104ca1a02072cd710dad03360728096818700e401a8e01012e03340618c9901cb1c7c75e874e8187331435085b3183e1bc42a18cc50b16332c73e80c2819b150c66280971abe13ec06686a50d4216cc60f86f30de2152c2c5884b19950336066863b0de63af437540cd8e8e3af438e40c3983e16941a886e8815b304463640a989561caa050c73b09561cb204ecd5f0ea502662aa8d92812f1cdc6b1875c811f06f45ac408d8b0e11b203bcb8115b62d5a028c545053d013e53a8b1d03122c52026c07d01b2133c767403b8196157416382c10a6608dc30a400985b63a0a002c041007a2de45ae8ac3007600140268a7f009e014462285ed16b62df40318b6304f61b64369800909ba2dec1fd8b7680c703c47534051807a2b0c5bc805116f603cc04c4051809e013453f804116ba2de462285ed16b62df400487490e1e13740468ed916ed013e0268a7f007601045ae8b790a8a17b45be804f079e02345bd80090e1d013e01d8545007a2b0c5bc8ed916ee025c5bc804116ba00ec2f68b7d0a8a013453f800907ea1c3a026c005007600f4561804116ba2de46f0841b16f601342a2829716b617b45be800900c61d22026c03d1c2e2b0a002c03d1586001453f80ed009900160028277007a2b0c0208b5d056e2d8c13d8076809b001413b803d1a6e2b0a002c04f007600f4561800514fe03b40418299011e02b2002c03d158601045ae82b716c60a9c002804d00a20b4c3078cad013a2de404683f1007a2b0c1fb809796f603cc04b408d879e0f345bd83f516ed013e0208b5d045608dc01e8ac3056e2d8c153800500a22db4754808d009e2d640508a7f1b0e069c0ca8b0f16a2042c04581c902f902860208b5d007a2b0c15b8b63011a3894047c04116ba08dc01d80430a8a1b7c27586d4809f01045ae803d15860adc5b1808d034a013a046c04116ba09dc13c8077988a2d6a027c03d158601045ae82b716c60a9c002804d009e01444c0897f05a6180c2fc8d8703de38dc53f406389ba2ddc1e68ed8807700f4561804116ba2de44c0897f007601c403182bd057e030c050853480c7018c5b9803d158600ec0798b7b00de01c40208b5d16f226044bf82bb1c7a08e42778c4716fa023c1bf80090dc603541d8875906d2323437f4063807a2b0c01d80f116c62dcc0798b7b01da29fc037804116ba2de44bf85290a66081c11c84ef16fa0024371875906d2312c37f8c3f0db2085c13d8b5a807700f4561804116ba2de44c080630152106c5bd80cd09de0ebc5be800900761b8c391859305662e2437f403b96f200f4561898100822d7403180a9019a25fc214867b0576081c07283ab00ee023401d86ad00f2351463d40098012158c5b140e580822d7411780cd96f201045ae8063130200f456180a912fe0aec103841b16f6010c11c825304aa2d8c5be85630ea213ac3ac407780ee0e9411c40a981a2008400f808d011e311c74b83b280c7))))) (q (q (q (ReplayFast.packedGroup 6 0x166c55f45b1838206f45b745ad95d22e340de8b5e8b3b2dac57b81bd172d166e0df8afc8adb141c03c456b83ea08f22a9c19f034a063458a454f856e0c7a195c15106550bb617687628a8304b4086801d1866004a27cccf309f1149e0d28526835b06640d68a8085270a4c0d1819f14e112c60bd820e88b70dd468743ff8a3614ac1ff43318446116c1984497964e0bdc258432b83161adc3e4430586060c141808bba834300fc195404f8342013c24b8e9f162114d62c28ef48a4f068c0c68a848a2b014c18584f882a306240a8450d8f161f6c1a687988a1737bc23dc9b90332261221ec47b0879133e1f38c9a85db12ac3b44293899e2c62124ce1905da0922102c257040a314418c4287850e0a4c29a45038a3614b415045018a323aaa27fc50109fe06ac0d68a6e8a0306940cf81a314e913fe54681a9163913e60b3810c89db20043b284b30ff5139e0428e1e89cb151420244dd833e068c53d44cf83522a22260c1a9152d12ee16082c7009214cc13682710661097612e807886072ef45e9830316610cc6198802888a3163477340418086010401e8ae48657010c195407788a201da25bc52118fd11fe104802880ef01dc23f8ac703862d120dcc1b103722e8224ecabf0ac62b121c6c02f09ba0f141c640c9819232c46a144958092094c03c43f587ea2e3c0e18b4687eb07040de8b60808b01141fa445188fe12540dd81b9156507be2288ad701b22a220a9c153189e07ba243c2570629114607080db14d1103e2b6850b0ad50f7e0a7840e8703156c74c432b807a2af2071c0dd01c6299a183c38108d902de05b8cb11ded002e018832b0c3218742e2800b191d0b7615482ad155909f607c845084b312ac25c87d282c305844e784cd14b505860b08a5b099229820b0ca5b094205841bb84a10b2e29940b48a0d0ac60dd46598cfd146228fc50685310a4a147470a807912260a84077827d127e0b1c156880882c316040b08cab02d20b720b0ca1f0b2e299412781af02c2296c2c084b50df207344d3893f147e020418c8253141a158c16b416182c20dd45184161896a05840e3820082c305841bb8a0d143e269c4af81018602092c08081551ae9058625a8377068e058412c8649068e160418c85310a3a0a842c08ea51b4909661ef81610afe0c1c2c081fd1b4a01e418882591df10f7e1ef849d0b310f7e2bf83df07a6121a25ac581063505862bf816102d21222186c30d0b110a9618083051785091e12382a48963340401442b385de0aca254cbd517e2158c5f941a1809e0684310449995b22dfc0de8b54892f06440ca8a6e809f3324027449596962e040db8acc88ff11fc0e081b5037e2ad223fc077036606c455d408f88ba023c0d88ac288bb2e1c0478ae088b70e3c014445983a6097c160444b844631aa221c4b3095e1ea2061c261018511060858d26887f14942978430887b14ac2918430886b022c04882c683cf079c738442987ba113a211c59b19fd023e0d9808e883301cc761440f82aa0564585440989ea1fe21fdcb93162e0c0c5c543f783b6077c06584be87eb03c403c43ef82de1d9476487f682df05bc3cc817110f505be0b781750f910fb61f68a7903262a1a1f6c19703522c5a1f5c3e70ab210c21f0c04700920c7a1ebc04904aa01e216ec1fd00f1066e5528b3d03362eb210fc217043e0b7416143cd8c6e18721e5cb51036e2b4a1dfc83106da1fca1b3c367106d0ec61a580ac874f2f145f38303166d0e761ce8774874b35846228cc2874335846228d08873f0cfc1a08275044d0e7640f84b310550cd6131836906690e6627e884685ef0bdc0bc833e872f2cf41818bc6871701d467c42fd84b20c5217dc2fb05fa2cf2165c23705950e1e20c84be82a3062c44b83f1019a12ec0a84123869a048a165c55909f20eac06582cb04e209b415d8029027e346a193c15d064d0e0e06081fd03c50dfe1288e9286df31ec61580c705750d1675a82ba818b051460782370ab6346c1d682bb018a3aba1a1c1fd03f601e219cc68508610cc61078382864730841428c1c8643139c62e8cec863b088433142d98b2a0e6c2a983e508a6190c20741518316062446040098012054216ac00918ad0a0600482808593002476842bd801239da15dc0091a890ace004845c8533002442d429780121a4a148c009194d0a3e0048c30851b00246d942898012360a142c00919dd09ee004880684f3002461442698012116a12fc0090d3d09260048cdc847b0024345422780121a0a112c00907d9088e0048c74841f002422c4207801230d2014c009005101e600480788403168c0c040fb801203ea0fcc5ad1dcd07c637c81e788aa35e2081c5430205016606e8058833b164c19c4189895a0e620c3c1611c7505f62c68612820b0f9c6e74101820a040201bc3ef006d018e15b806282ef152c2a74005807e00120a5c2dd04560b020a3c537109505062938ec4827303d472f41378062324a09ac28b1cc904c61ad83570f29048e2d9862305d23604286833082433124029411f88aa126c234411b8a32147c218410789922ed2081c26106a23b942d24101832237ca072c2eb1b2d03360c587c8819300ac06c85b0815702ac23740a988aa330204ac48709160514262406b863e342c18d406987b635a2032c08b0ce9014602888e3096e1fba028c4b50976) (ReplayFast.packedGroup 6 0xe142cc858704f613ec18986ab0cd2152c26f40b781da01f41bc81dd097e102c26181d906560f9c05b8da502be312468486510516139205bc65f0c8606bc0d5846f016e0e3c24b801b065e2e0c2648b8483bb03b426184bf06f20774222813b0bb21b420eec37907161ac20b5c13b0d6102de26684cb160e2e945f780db0102056405b40ed80fa03b41bc81df034a041c07f864106560774364816b050e10a42cc4287882e108420782b50a4215141a085d681db12fc261837900fa0cac1fb81db083e03c4063842b0c86197c2fc838f092e03b425684b90bca23441b4887e81db0f9c00d88d901da0da42728a4084a71de4255877083bb077404781a505d9075e5c381bf16b103b6076831f04a612d414382e480fb075c10281070d86193431f81af03a60cac1f8807d02be1ac41bc407d89fe041c36086cb08de036403e8d391c860f5420585c7196202d41568da90d9918fe088863e8d8704440428e751b1a0612102c1d50985075e10281d70656042c31f86939d6a061459386cf0dad18fe0c08d4b183912de08580851cea1a4c0c28463844e3432207c12b0d610b262678d9f05c2118c164821a870f042c12d40af821602140c2825b021602bc6a68cf11cd108160eb810b1d8e12fc195825b010a081419c833d8b3217b418f4205865612fc085825b010a0244261817b1d8e10e41bc82cd040a12b425c8639115e234475e86a50cae166427d840e840b0cac1bc83f1081606bc36182cd0656111c21c82050d5a290434f854b0ad219f46088c991d7a18fc16587c4840b133c6cf82e108c60b24102425b8986061459386d7044e0cc41c7833d070e12da0ebc1d7020e0cac1bc80ff02d5075e25f840b0986075c0d7832b07e21b5436c84ff0d86096c6b684690b0e0c4c19e85d684b70cac223837902d705ac12d46d988de0e3c04286d709ce11a22ebc01b0bae0d3435746d7964e0bdc01446d5865611bc1c886d386f205ac11e46d1888a0de412f863e8d9f083c67d46cd97c6132c5d346cb95c2132c58446c994c2132c4e746c38d86132c5518d3915f11b0e5468d3915b1096e23783910b32096c03c46c1952a132c55546b78aba0b1a344c3690d111ac614785988d5f1e843c983490ef11ab63cf87eb06a21dda355c7670f3e0dac3f646a98992132c548469f8a7214f43bc469d8fde04c43bd463f9cae166226fc78d0a6e159c31f878d09be163c2c587928d2703e46a6468b846e0c7a32fc65f0992132c5d7468395521334549467b8ebe0db43c2466991221e5232fcc05099a2ec232ac35b1015194e1a883570f0d11362a5844d094d19464028d088af7134c2d082e90af63052326cbb309963022325c2eb1d723422324c53f1b25190e32184cb099a2fea083c649020e2eda324c4cb099a302a323c58b1b25190e5d584c9175119065d684cb17fd18f646184b30fb90e362878690826f00041c6813713c10b56296858505aa320231dc65d1c96064a052c0a5066118e625c8637895a233231acbe117a20aa460342dd85ba2cb41558aae87f3332c25988ba87e700041fc83f31219084613582108c67150c13085b88c6308ec03543c5849a092c5f943bd80020f141de8a548c5f1a74728462b846a00a21a2c3450635188631088548c4f14bc74546098a72019a1fac3f50c111176117831e87970894746408f811e0f2c22e43338666273a310c8e3111221cc31588da8c3b00041c28d6700261122309c1111a4d17f615d831a83f3152c0fc42f58cd22eb2123c17905e9023e0b6808e847f05541234059847e016221ec43d0bf918460b28648813f03cc04f460f89fa22ea304caeb156e06fc5644333947e06d44d3403386d600cc199460383c639cc08880288c03149429784368b930f6c169c0fd089d02ee06e80bb0b920b4a2ffc0f31dd517f6295852308650cee2d1833a8bf70ab41e180c88bf30f9c72345f591b612cc45e45f18aba3acc73544e19d1213822f5c04b0052083c1be846c8ba7067c2e945e99b4a077a216c4d909ae14ac291842c8bbf17842a985df1af903a65dc8ba70ac62ed2073c5e901d2039c5f045e9974e03ac5da45e78fb614e42e045e5897212b442645538aa606340d18a868aa72e1c0cb8a94834b154c0cc81a5170d154e5d6818d173506ae2f281ab0aa6066458845e58356154c58e45e397b230042b18bfc8327178c5c381931641178e0c6819f162d17866ee89cc8bbf273c0c689a681c3036c0708a6a88f3164c2d38c7d08f117760d2818d132917661f0823c86730fac19c45d78f1212ac3c9456b8ad60de2146c28d13a1174e0d18a768b6f16dc2e98a8103522c422e9c197032629ba142c28518dd17462c980ac8413012410483308b9f248c69c88f88b9b00b4666447f809638841d5847e8b9703f4709439d8a6e14f41ce45c18fba1e043ed879901421e2a2dfcc49063516c617b8da3025913760c985b0860b16fc167830486730f9c6b2833908011306085818484cf22241a5887284230cc4108826683df13742608b2281c7038c0f74305873a13f44114303860a0c0a2dfc85109fa213a17ac17b05ea00a20d5c1ab0aa6064c5bf4305860a2cbc17f8b248b771ffc4724015802a26c22dbc19f031a068c53640e381ce038a2d8c1a903562a1214fc5450541099e2a28267053d166e2cd8b4d159e070c5ce459b8b62)) (q (ReplayFast.packedGroup 6 0x2840e9808b0bf902ee0ab80e7095203a40ac83290c3607da035c16306de01ac1d58e9a809322d447087e5110e214c4388595015900b616c87d6800b0ddc0248005005a02ea06ccd57080d02ee6cc808185aa0772002c00507b603f42278e5507ce01240b480810392009405d83db01fa113c72a83e704ba009437c816906ea165c06c828108ba21f206cc40b07ce398c64484370342180461e81170c620614042850104f603645fb8be915f630045b68aa517f2053c2fd40d983422d7c5ed8a9d17a62ba45eb83c30056036467440bb9d4630bc30a822d0501023615682af1799020600283db02d203f40248d9900f208ec227840b1caa0f9c0d783750b2e07cc0f2814b04ba02040468a31147e283449f827b055a02ea046c2110d0a338c624808c817709dc05d40818b2e08ec7318c890c0230f40898229066209ac13d8bd918020c14040425d8a4634f421b4211845e38820f9c00502d203f41ed80491b3201e42278e55039a031c20d81f3096a08420f9c4d903e508461148c53066107460ee852d03ba161464040a5814a0caa040cb9b17b22fdc0408afa800b165c00241cb910e22fc6118852814310bc1e8842d004a391443e84f10866147c313400581420014016c6f91711001605086f906ea01240b48377000a312c2df8267167a30045f48bfd17b200b40aa83c919d502861ba8c1306ee01246cc837503fa05a425080790142178c0abc7d9024b237c25988be8143099c13d82151b1501262cb81cb06ea02841ed80fd186e3954227811b083a07440e7816906ee012208dc2f7050e0492024c3db089e012416484f307b60a1c03c811b18960c7c18d85bf05e6057c62886211532084468e84dd0bea12cc3078b3e8237199c18d85bf0119012616086290092311412e40a182d2165c1ba81cb03a212fc05082f706820cfc13a85b10a5214cc218847f02ad028625f81fd06ea07440e782d7059212840b4828700f202842df845d02ad028619583e70412046c21883eb0a52312c18f815f0c4231042598829109221ec050886a85af12fc0b4837703fa07442f8814b05010b266258266856b2a7c599818f17210a262c588ba850f1ca43a084b30d790a1646181731115089e2a2836482af21f434283068157055c0558bb2836326940d8897e83e70f842fe41dd850a30820ebcb9717ea06fc5b541bb8a060c3414d41b9805a00ac53a417f82fe06e45b881bd15fd06e60df81c1158105ae0b58141037e2b0a0dac2651b7505fe5688b9f03862d3a0b5c1c10281020604081c105ad056e021803d1609055e05581d682832c045d081bd16e504966bb834104ea0cc2087c3d907ad038618f83d70b3102be05781b50a2102be5d081bb15a502ae05581b916a102ae0da81b116e501f60d981b1157100d63f48035182600d4195807d164e33dc085809b02f631a204dc20f19f600a203ec32b006a02bc03e8cd5164e082404d80ab02163694349817f1a96022c69d809305ea0ad43b240ab88de321c27f8385071e305c3ed87c30f921e143c587d50b26114c2c6853f015634543b2817b0dad02ae26986a50d4619bc34382fb09c5026e01a8b270656021404d810b187612dc1118331005201b41be8e468137021401a8b270656089c03e85a3015e11bc055838f005204440bc8d7d19ea399404980e7175a2cf45b682f51bf9024e0b5828703b900d601a80af00fa06943ed809317362ffc5d6815b0f920fbc0b784af03e6043c2f98aa50bb6055c59e80e1013639ea070cb9b0bd20fba049c07d006a02bc0d287dd04ce09ec049809b9a1e04ac1098d8b01da16646b0856b042a141411c4093834a1e643b2836b07de2e8201ac181035e02bc03e803505f2024c13d8bff175a0504195815b03e60fc42f98cad0bb6049459e810b030a00e403d808501c2026c5524093806a0cac2a280250542042c0c280850126103c14442a1990e0c4a01accd502da02bc03e8267145a082401a81410fb61f0c3cc87730f921e2c229859304c20ba42c6862482832eb40cf82b5167a024604284c0806b099c1958a310a8a00d42a28ee1021630ec0c28ebb00da0244042814105920a8201acee108d2166474584e71b9200d215acbad03462a92145cec10b4d0a1e0b5835906b6203213dc27b05070a0c1ad835310250a0e413834f1111099e2868267024f14341a9835910c103b616d8378815f01f405784c30656049c1cf8209074203b414181ab1b4a076c70b852704b50a0e3ed87c30ee61f643c585430b26393a093c32b097e049c26142098c7a238a093c629184e0de417181271a12343c109828b05060b22093c15f035636942df831b03b60c7c0938427018e082212dca8d032e2dfa109c2131a1102be0578c1d0122130c0bc825b0655081620c8378815f0814057807d098607546258379097e0a1c61d8419059636ac2cc428789fe11bc3ed87dd0f861dcc3cc878b0f921f541c284530b2616342bd427b8fb619943b94205815e09ec25f82050656133c1c88379047a04ac369427b815e12fc19583e709ca10746358ee11a7602441c38e1f08d102be26180af0db20caa0eec78b06ae1dca0b5c8270fb60d54439415f8bce1f62076c15f01da0d5c65d415f90e621841a8880c81db209c1a48888816f0a2c1bc407d80fa03b405b810706f20b340b5864d0c8239c40d2846f08d2) (q (ReplayFast.packedGroup 6 0x1d044398593015a215416584be80cb152c29c806700ca357c27d80851dce364c34c85930cde21a44588d71108e206a032c835108a1634338404980ca00141f08049068e0a0c1338d0f042616646b08c4b021217b434b80ed039a0294729404980ca001404585991ac213ec110804911c6237c46d80e70a9616d433540498412022c02483e1189604fc6b08231045600142cc80650a1217b41ee83cb01020322045c04900ca001404588df10e2163447087e50aa2039c45a859909f60c8445486291b2a2092045c005011622dc2cc88db11c613ec19088ab019630ac0a58eff0a12081c1ee842e811714e404588b9111621d446e858d09aa165407b408b8a96022a024c065000a01242cc8d610d2e080c6c58d0906ea3b840f08e170aa5012603280490c42040c445885710ea098c2c6828501fd040e02480d90117039c29c8d93010b16342c5886e80cb0f8404280650d16357c607813b0a0a141c10381fd052d019600285990a0a040c032808b0411040e1f0834704ce3584687812b017a07f41eb406580ca044c445406580ca0a140b9802b118101960328103184a230a08dc8e1110e214c2e8887081ff14e40338eb10b71021600285990a0a02141f0868b046e04ec22c4085810a00142cc85050236141c0b683e109ae03fc08180250ab20dbc03c8383020a04442a383931d7615fc2334085800a1664282811b0a0e05b46b880ff1dc2009408183e106de01e411e81fd070603041bc81110c060d8c09680850cb9046e1f0834704ce343c625812b038e02f2081c06502063094089c02b1111040e25988e281ff22b446188c1117e21ec45d884901b2164c1b4853906a6162c66c40f78846114c46140a1984e368c04940058922028400280f70fb61f743e185930fb23af435186a10c9e16cc3e4832b08a611d41ca87d519960d1c08d827a81ef00140508491184e1f743e187db0fb23af435085b30d46193c2c987991c921e2c3e48477025e312a002c005041103a62d184f881cf164c2c888b281930a2c64c85931165020635084b30b660322015c113005615bc2c981f910f20da4422402b8226036429c84b30512364a002c0a1000a00ac0fa808081b3152c68f40d188a212cc435402b805612fc25084a3014200140fa80bd01a2022e045887b09662222045c113011605cc4608609109103460fa83f70aba00ec75180cb058e14c4296826d04e2083c6a8408b8226031c2c9808a817b09ec11e80bc814302843e187d901a205e40bd87c908a61f742a585930d7a05b424885a70a1e1a8c35086910c9e31e423a84a7072a0f8c3d383310faa1f6c6308b2681a302843e1802b1c321e643ee87db1d7a14e435085b31b02312c3c5406590aa019442240a1824a0824015816d018e152c0028e190946128425f80a10922036406883470b26169c351864f01ce1d04460888908a605e40bd8b2708ea0cac1ca833081cf0d6c2598729047a2072068c02b02da001470c84a3094212fc05080d081b300ac0b680051c32128c25084bf014202f4068c0c70b26152c2d386a10b660fe45c488888193332c45d40a18412028419680c904f60d4c3a0823c8193031c2c9828704be022e612808b10a902860638593017a0282063c8ad096622da05ec34706f102861968c25011621543148c4b06ca0de2045cc250a96169c35085b30c4612cc081867f0c522072035cc190d11019642b883f1d7e19fa031c39717d1013e6918c19066900b60d281930bc21452015c597000a00b4035802b1ce6013c1ed80ff047a097c24a866306323584624863b02bd013e015800500ca07840278c2700c6198a027c02d000a01940f080cb005601ac73980f1094208f424a83731c2e0c646b08c49009e057a032c02d085a00140158e7300ca0dcc191406b9ce601cc0354065805a001473980a0805b00ac01683db1b5100ee25184a104bd00b6016802b000a07846ff8c6f03be058c7398373094208f412f8e17007500b60158065011600b2032c02b06e6001473981e31856044403280bd119236347538662817b0dcc01281851c5202140ad80bd054e03b412f827b07762eb45fe8afb17d230045fc8aa502b2093c20680c8817b0dcc01d80bb894208f2032c02b06e6001473980f705be0b8c01d82d5064500ee13d8a2f14622ff40ab8c0102421584687819b0b8100b607881d30a9e0342015c597007600ac05d8447065500ae00281af005607842ff8064805700ec00283791ce6124405d843901e603e4224802b0b460b54610817b0a2a083c32e8d7f0f921f0c01687b68057078c08880d700de0de473980251dc20614714822302b600ac0638da7058202f418b852301b1031e29a80c68057294c5328a0d1226273c50f83c3049a00ac2ea40c79dc2031c2af82391d16358411340c789e613dc28c831701b102ee00281af00cb055c05d84a9049e0f145f2403b800a39cc07483db1c263bac01d81df03c2058c20d80c700f204fc1148330807700141bc80e91c263bac1ed8e73094601e4114803b05aa039a01dc3e707b60014012806503a6097401d40659ce60d1201dc025007600140e98603010a0684292858100ca08bc18c41a18a2a068422f84cf074a0d920d0cd530cba057a035c1631d5a01aa089c7d9116a072c47040e98946001473984a100f208ec0d780ba81cf12c461040a1804a) (ReplayFast.packedGroup 6 0x3400580151b7e142c0858eef0936101c034831103760864030806f0052113c33a8e190c9500560058015082a1e4200ac0df08f5002e3f4814f07b600041c285230a56146c26b84d9093621f400584070f22011c698400b8fd200340058d9d00ba0d84048400b8fd215f401687e90b2e00340b3814f07b6126c26b84d910fa054418781290032130c00282f9077a03e4291852d04fa0dcc1f88363146607d4163823b051a0054089800b03d624844de8137855a1792089c1ed01ba2482005c001026e002c089415180ca130a0a7c7e90936066400083850a56146c201881909ae053c00283f3095a226c44e88990e1213f4146414f8fd200340a781508333053c00681990bc1053e0a7800500020e141ff8188833300041c2810b0335053e3f4800d0332053c777843d098d066e1ff8dae82a314ac00083850a36066c2018150833715f4220802c83331fa400083850f3a0ffc712843c832b228c4fd414f829e123a0acc5dd130e06644dd4047808e06543f481090491053e0c681a311e505360a689b5029e259a0a6c14d02b225c20cacdc306e1064607e8c3681730ab405c40d5969206dc56540d381aa3a74069418f95ea2da40de8b948317137453a8197162906162e98b1f03522a3a0bec24b048a2f020bdc545088e39fa0afc15f056905e61d7848a82e7125c0bd802882bf057c0ca81a71625057e5398191150505562778696824f36940c1411b82ba055459d40eb81ba03ac57b410387a6122a079c527035a096a032c0650936019408f8da5024d016e079805a817b02f4081811a82b705140c14157807e00f455c414b8a0a15b209dcb991546063c59d4131961a2d240c78a7c824f115419e848a824b0a9459482ff166904865cb8b39031e2a82089c043007a2bc207bcbff08e62db2066cb9b167a063c55240c996622a740c78b8c81170594086406580ca0484089800480cb019404540c7895a22ba049c3690c5e3b6a032c0f7018e019400284b90ed6032409281270c6e156c2aa8ebd08761a943228657095a1cc43998093118e3b742b4827f09f60b340668820824f164c1d885e4824b12b443f40cd996a341c1ca80b30825031e032800501ee1f8c0028121018e0494064c0c90c7210ec1908ce709fa0f9446340c9895a232a063c121097e049400280cd0c7233b435286570c0a155421d839d0aca15a427d82cd095a208446380c9041a09bc2ad821f196a031c5e580bf079e113a066cced0d4a195c2aa84d706be34ac67a8b2705ee05ec2568735119a091c21d80930ad20b34195844b019a0cc428084f1109a0e8c6b38634824b1dac00241218972001208dc3530ca90196032808b8fc60012032c0f70116001431c80050236001475e86a10b6604840be84ad10421cc4399806510fe09fc46341218c72046c75e86a10b661a94302817d095a0326410835510420324426408b81ee001431c80050116046e25c8113895a21b2045c0051d7a1a842d986291b1a164c0be84ad011502f608180bd10c5040e1aa834b06b2205a045c08b10fd032e065813106b2204207fc53709c103de00280ed897212b446840e788a6113206cca8b033e068c5394027804e0ed2068ce9b1c420eac31540cd8ab608cc22540cb90ee0d5441740c9802e231a063c55b058d02f61a5834f101d02861108d6081370e0416540938a6e231a045c86d07622132024c35310bd00ae30387d4800b00ac3e480490116001435e818b06ba368c59382f702f6026a045c02b0fb6022c3b9854304f61f743e185930fb23b2c2c587d4811700ac02480050fb61f743e187d91d7a1a9433787d51b16082c66b8598809f0da4027404980561f6c3ee87c30b261e2c2c6808b0126028461387730a860122045c02b0fb61e2c3ee87c302da1f240458773071a307a045c02b011605ec05e80050d7a118a045c16d00561f6c3c5858d0f32049c174808b0c661dca045c02b0fba1f0c3ed878b0f320ba4093816d0b1a164c06387810c521edc3e4845307ca022c25340c78fba17443e1409380561f6c3ec8539012502f601580cc812700ac3ee87c30fb61e2c093858d0b26012676587d880570824015804905320d741f0832280930124063406581922322024c0bd00920494015826f0b26024c2a585a70d4a1a8433786730cae16cc0688873104e14f434080650be903261b98c668093049405e809301b2164c02485a70d4a1a8430285b301a221cc413801711a901260248854817b363401540a585d20672045c5a10a25021611b8d6081030e6c275404989662122015c209000a00ac0738049110e21e444483a90a963af435286a10ce616cc0be808510c10126092802b01ce00142a585a70d4a19cc02488db010202162cc8d6109f63a42040c02b0092236c45b80e70a96169c35286570ce619bc13388730c42019646a84fd108614dc1cc85671156209c16680cb0af10126073854b0b4e1a842d986a50ce600141a984b301a2152c2cc8d6109f6088427488bc80570124002802b110e21e437d88891d7a1a842d9817d10c216641758c4b0a0a31ec0e78883017a332a015c02b116a237c2c9835300ca358411b88d301b214fc32340658b261cf4438811b0b1a0b2c4698ec10c9100ae024800500ca16641758c4b1ac214141f08c7b039e08dc05e802b116e21542c985af118101961338065116e)))) (q (q (ReplayFast.packedGroup 6 0x3582020c49b01261604292851d07ce102c1f880fb088a016c02080d902ce101c03c8e171cea015421b8651098606bc0b3807900aa0be4619807b003a08ec70b8525061e165c1b983750976038c05c8325132227f44968a15031a0ab43c240b98c2e186465885c5017238fc4ce8a071272329469940b9926a280c51b80db0171038e4e989ad1386271c4db837b07120f3419240d9808215fc236404180b603ec22280930b460f9c1f883fd08ca010420f80d906ca011c51840d988ca0e92020c525081610dc26181af020a0be44778581094601e418a831305fa121c622804106ea038c0868185052616dc0f780d9078638441ef8c38821b038c2988525058a173c3c2815305ba253a082c1af0b460d940238065120a34e4498405b81f6111404985250a3a0f9c02d8c370d0a19d4619840681f7024c28e80fb07a21a141da8d2d1d4103ee28e843f0183385c73f4093888e14942d1809302c204141f78201134d024e292851d0936111c1f384c301820edc218405f87ba111c03c4057899604cc02b805e80cf0adc639402b821a024c1858378800f019c3ee800700561e6407d8e6d01be06b40c0836b132d03ee03387dd00561e64002819b098606041b58ba080cf019c015816e80cf001c2768e6d0335001e01587990fb61f6429c8267000e1e1403387dc800f001c3b987db0f1600ac13387d90fba11443488d71182207e2003c7dd00561e6413087db0f16099c3ec85390a96307c00381710d2213b40cd80c501f61f242cf87d680e7115408f80a71b49006622a849b023e327c05380191b4a0e44039817903ef14242cc402b8fb21f6c6c68773040e1e140fb81af18d200ac3c542079b1a1dcc3ed87d90a7209bc3ee854b189a1e2c60f86990d22195c608868103f332643eb41f789da32340cd41f58aaa10420f9c3f1065503ee07d87b683e3069c3e1409b813606b20f6c5570f09010e17b804283cb0d74072400786d6001a0d3c7c709561f020c9c1a7160e133456f411d8f0a20e4256883a80d701ac0f2408f8bbe064c08e808e83d70dac44241e998860dfc15141e7842a34220b1c06107a613bc2418ce28213058c08441ad835a1da20f2c55718bd078e68780f9189506b627684ab0ec501a60d6806882870f840a140c587c20312021c3e10085052e1f0814a83bb0f841a1403b87c200ea0e8c3e103a100d61f0803481cb0f8407240fb87c203ea0e5c3e1056507261f08e1483770f8414741b787c209e20dac3e104d106ce1f0825e83630f8411241ad87c2088a0d4c3e1041d00a61f0802880f30f8403c41a78996132456e41a58d521a0a0a0cb5115a6070c0a041a180a60c4a0bdcebd02f505c62a1806702e1067e2a68ed68227161c2bf8d0902260c520cec55d18c902265ba81bd160500de0448036827303bc330408f811e03e409c41438d0208dc607855b046609c41d682bd0576050c68d419b800a1d92099c18d026505561e3815d0b79009e1e9815509de009a0ccc29b0a0206d2068c3dd07ad02f60888d24813f027c74740b59c4a01a470b400f9962170c00780b4808f02f4023404b9d36012c068419586d60d3404e81230d221a8460d417b99321f920b9c4550936047c030848b061636920b8cd910efd05ae2c6834d1c920ba418441518a8616920a7c3e501cd05362bf8468808f011c357413996422ac40d98b16805b13d43d1802d110104a630387ca81ef03dc5fc400180021a6a045c00101150436000810c81d3000407441178002354a089c0010a29042e000833a8213000471540f98002079a072c0010645037e00080e4818700040f840538002014a05dc0011cb102c60008d7a8007000400140af800204e2053c00119e502260008088813f000408b40938002365a048c0011aa1020e0008d7c80d3000468240618002162202ec0011c5d011e329876f069a1db2021cb2702e500b60b88408803300042d18cf30219005600a80af170e07045704015815e2eca009c54b0aaa1ef2006c5570125002e0b6816a8013029c0bd40078a86030a000cdc5000e1fa40b4804701fa0f6c03c85850002094418c4001808e001c3f485cb06ee05a4005851b01fa00041c2852d0b0a15f4188800880170dd4003cdc50016161400380130622275c3f4800d02ce02ea009c00d1b4a1e42005c00706f1002614e85410019001e1b987e9001a00041c2832b0026002400a83f1008e0f6c30e840b0936001c0488ddb19e20172004c4db052a00b2003c00b0fd2165c03481e90872135c26c887d092200041c28009000e0182004c001070a010c77886be800f001c2968585190207a43f483db09ae136443e8597077a002c0008031070a148c00c80090212020c25d85d514423704509879b06d21e0a00cc007029a0062034c4d71b7a00142618a6280c3271423584250fbe164c268404780020e141ff832a805b0c3c10e4019800200c42fb85bb013e06c200ac195114609144ec400b80020e14291852b0b0a146c26b84d90fd2002c0b48015005a0f6c07e869500ca0c4c72a85c9080e126c094887d003210dc0c38c4a805b0054005858506ee00b402385031b8d011e3f48585002a00b4188800b00020e141ff80b11bc608542508e32805b002c1bb858500ca33f433b8318802b0dd4005c7e900020e14291852b0b0616142be851b09ae136c26c814f07b6) (ReplayFast.packedGroup 6 0x1dc409487ce811301fc00e81030c0e110a03cc2e105c601e463b85990022115404b80fd0bda0252040c48d012901f60888119096a387418f406783a6019a007c00f002101660e980bc80af015c00885a300b2015c00880031711015e06e84c300ae168c02cc1091711015e0c0816903fe03d407083ec80a3072c60e404189da0434087403d893201f406a4011802207c2009c101035a006c1b58013007a15d43b882610f9e1f4434f854b0b5100f600881f10026001c00d80410302094c0d6836b000e221435385ef068e343c1a88c4b1d0204bc07c81c50936132c4d140138026008e04c8006802700440f881010a96006c73681ad06d607ac352860b00261e1400881f11cda06040d683630036078c6258d610936265c51f8a15090a088451d817502ba28e415886b30d6a0f04168868e802739b41b182db03c6312c1bc8063027a3622008c1010b26014400d8023007a0b9c175807f0b1a0d3469f80110f0a0dac0d6862900260d342c68007095619c429c87ce807b008c2c98051003600f41b58369063606b43c2800305b618a41bc8013068e0d8c2d3800700fe1a842c685b31dce049201ec0230b26014400d85ab023a1a9403f860b06c63584110803d1896000c1bc82db03da022201ec4710036008c08e807f007a0142011c0510036008c03f8057035a0dac02c87d080af01fc2c9808106320c7c178812f1b4a000c04d878506d202b41a3837900ae0b8410d409b8fd6152c3148d710f7e1f9c190839b09f6090c23c408180fe0ba43f585930442026c1a38d3f01021e1204dc22100fe152c75e86a50c1602241bc81fb000612d42df8c5100ae357472d829b06d21e1413280b5058d022616682db0c5a1e12011c05106c60bac0f38d61013631ec18d800306560de4011854501120b8c0f4814b00f2166204dc471007b0d8c01e8c4a813304943f540818c521efc6b880810fcd022613282db06c6008c14f405180a21fbc3f58ebd0d4a19cc305866f0d8e1b1400e801b0fc209fc04c807f0fce358404282210f0a0da432d405180a2006c00e8089003102662ca83990a92028403f408986a205443488c110a86164c0b88099013a3af40bd809b0f79014600380890036007413085730fde1fac2a586c51d7a1b1c3f0827f00fe1a8431180510d3e16842b886a50a2e12943e84051866e0d1c1d04019800e1fbc25580510031049625587ce8247357c3f3401b8036001a08ec1230d420d342bb8c9d1835007600e8770816f02dc2f5410f835a043c3fe41038f9e1fac25787ac811312e4044832a820303ec00340fd897a056a070c46501c203d407e8401065503ee12c87ee81c3059433080030b7d037603280d18006312a054c1890009022605480068063166c1fa85630062022456a81bf093902260e181c116a500c61fa859b0ac6022401840bb8176261c0cb88f8817706340d188f4814b1f8c0d3404d834a01340c9408d8b220e64668867880b305d4052400b8016050201ece711a1d00c65d18b9d0ac62e3a007c00303f607f424d859918c603842c38102800707341bb80030582003c0e7808d0f0a3584032400386ea07340e381cf06ee07ec0fe813f062e304c018822b03ba00f402c831300c6068400184bb0b32034473c832a80c7149476640599b4e04146d28c511082011c031403d846e05140028317079e3adc0b08ce1077100c60fd8377039e071c18b800f039a07f4018822f03ba00f4189814b00b20f442cc405989e6149407b403d80ca04146d2878518a20c0c03182ad15e60bfc571403186fe342403281051b4a1e1418182ad00c60fec57981011561003e0e3803d00ca368c1ba81cd039e0ddc0d7803101760b0408e8b0117ba2fac5fb8bcf01f60374007834f0c1a0162018c03d00ca0be41ba81cd039e0ddc1758125062607741dd8030807b05140f88375039e2fac5fb803d05f20c046d28b40807b073c51f800706ea07341bb810505d606841898c09092600c651f8b0117ba2fac0298003007a03741258c09180600c419340378aba00da046c08d15ce0aa4576412584a20c4200cc0190f61043e25684ec821b12e40d6410580ca01fa07dc24b04822f3207bc06108c21662074c01503c206b2071c14501b7312c03240a98956006200ec0db0ef100663b887cf0a7a00643da87d30fa2001c3e5801d068e0d441ab879700fe393432c80b7164e3b8c2cc401d8fa2162c2a68ccb0ce21a643e086570936361476e40198fa61f3c0718ebd00321f040548183023e126c1d78da5193e0074175800281c71f2c3b887d10b16152c35286a10b66307c665807f068e051c175831109f613f46228e210f9900663e78ebd193222143e087cd003212f4641867a81b712ac00340d983e61eba065c1b5091502ee5e78bdd05562c02011c363004502e6065869c808301043564037817600da05bc46101d1024e1f4883280f31284251807880f701ec3fa836710c901ee02d83bf06d21fc202dc36b06da047202bc125074d01565b68b9b037e2fda020c04106a60d3c4164041902a0d6c4474023816e342200ec5a300aa011c1b280410afe147420583f1029a119c6d28057163605944ca812d004600746948e7f120a1a540cb81b7020a07c4342841f01ed015e4b98a2b0afe00d44dd8471091212f402b820113290156020857f0b3236ac77f8467021e)) (q (ReplayFast.packedGroup 6 0x10c63680c6803704fc0718005068e0074031801a803b00e470b80ba8033004c071806505d60dd40078319063631ec0ec81d5003a02ec17584bf0032166412a816300be0ce200ec06505d600340718005063604fc0ec8c7b0632004c1b98375001e0d1c25f801d186601c40378447003e045c22b8029003208d40fb401f80c610fc0138e0b00960ed200ec4bf003e028c04386b7002e166400c801b803612e425680a501da17940c6887f0b26013a00dc9bf136604dc491401985d6014c1d2401782961a5a009c0e30151004600480038b4600440018d8d05de005c5938c13183a09d400c8b89002600540da8e608033001c0f28064802f07440068b890c26168c0068b8901f2001c177800300c2197424084c28007005c00180db000d005e1ba8c1d1826004467e807d1a9500361ae800c802b36d41bc4013840a3462008cc951192001c0088273002631345c483751b4a00ea009c011098a130c2ae83730936067421a8059084e032a008cc4d001b0194003c023001a004c00885a3000e0d746d180351a1e312c06183788027001c736800d800e31a400940078012363400c8009002a01fc00684510d2230440038ebd00ba069a00ac7790036005400b87e1000e1fbc2a5807f0b1e083400e84fb01fe10ec3df8c9919061f9a00ec7ef00fe023409140178fde005400d854b0ef21a7c03f86a50cde195c3f0839902861f9a00ac01b00121fbc3bc800d00fe1e1400a86a50c0a005a00acd110029006e3f78779001a01fc3e38ebd0d4a181400d8785002f005c3f0401b80120394004801b035e0dd41b984c3003a09cc000855d086a06a4085401b8f8e010400d837306ea319c00ec0070f7e10ec3f787c71d7a1a9432287d1097e0f9407381f502da02cc074401b8fde322c01a816d0049003600483470036007405c800d0f8e3af4352860b0cae2324010402598ce1f440a787be8043001c3bc854b0d3e1e14039819f0a7615a43df87af08720f9c010836d008200d417b8c1d18b2304c1bc80af1ad9008618e865a803b3634004401b80120d1c0284015991a0102006c07f06ae00246c6801c80170604000c00d001600040478040801b0744005800c8027004c004400d8022037c004400180020dd460940018012000400580f908b5002e2d1857f001200340058333008100362d1816107de269a005c6950d7604ac2344001802a003400080090082002c07781390d720a8200ac375001900062d1804118de32542908529001a0004005400f86c60d7c004400d8156077c0204009801a0604006804100360024007833301060052007c009003600340078da5008200840418076804301042bf84c3098a126c24584270cd9003e006811f0985002600d80090b6e369400d800d008201dc00d80090176006c0048553001e00241b9801b001a16dc261802b02e601d403684270041003e00d800f00120034020802d1b4a009401e402d803606ac004402581e60564041401b8036003c1ba8b9b14620024006804117ee01540e08da515f6020c066401b801a33f4642802506ea00b400d81910d2a0a4418d8587093e130a016c00f001a01044ca8a2300b600b200dc00f00120dd400d808b0315006e006800f06ea0094011801b190a33f41bb804101ea020c0e481870292055c2d6859d008e063c0bf80eb078e092c03d805b19d61734017875b02d61c0a012c375001a00246428cfd06ee003c02080250d2a0b4c148841f02ca15e40c780370262070c0df8aca804b003400780090046006c1bb8041004a03bc09c81ff030e05240eb8031027606e41e38131007e057c67580c8806303bc0c380831c7215fc24584c2804b003400780090046006c1bb80410582369c01281ff0cc2061c0a481570b5a1674018817f01d600cc01b8ed31081011e5b28b91037a2bba01bc3771b4e018c6948037098900ce1e382a7033206e40af8217049605540198a98804b00341bb82c100c60024007802300360a9c03680d701ea066410b808b024204ec06481b902be2a641e3817d023600940ab81550067316c30f823f1a69009608a809080370ddc02080570d7211f407785970061003e1338009095a003c024886c801f0d641a5887e8013008c0068011003601fc01280070112003c26280470656047c0048660804b02240068181000e006c03f82e9002201040128047069a3a042628eed00d61e1419580b10936268c2658986804b001c00d800f808203ec17481951d0200ca006c065020a006c03c8347000e00340078784801b0ba4006400f80f20194008814501260d9418d8011018a051424d84bd03e6003c1b982770b02161c17882f3010201a40268071017e0ecc01281da809b004415381450936003c61b804d057e025a026c007035e076c04f804c80d30994161806904421ec477487aa801b003407d407980ca00d403c409380ca02260088127023d01e6007837880e71e141678778808720bc167885c804701cc02184b3004500866d280cf01a6008434583b280e71f3c02184b9117d010e3f5863711bd00ee309865c806b0ddc03c80350022115419580070936166423383910d1a363c6d486431cda011a01ac043006a126c0398ca11dbd00d6021802108ae0bdc5938035007602dc049403b806a022401d8784811301e402180d908ae029c044403586ee00d2044c07f0112) (q (ReplayFast.packedGroup 3 0x140328379001a342468782eb1cda35846258c7b097e080c0ec813f03aa06c40078013037610c41e981b3004d004e0ac80f6801f149415c80f6801b0de4684825705d6358463d8203001a078402280f1056e128400b8598801b312c6848d6104060bac63d8379026a019c1d08e530bb2005428284a10b310016006800500060024175800f0636358426284c30902045c09e84851df21474292852f0656095402f80c10861003600280030015001600c8013001a038c002806505d60dcc1ba800f00460c6418d8c7b0036045c1ce8c45074a044c07b81070d9a13ec12a843900be0f74284808502ee159433e8c110972) (ReplayFast.packedGroup 1 0x1c008800301a2004400180051a1e059463486110d2a060400084c308aa045c28e852f080a0caa001c005001a000c004800b0302130c0ac80de801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19915 : (runProg 6 (evenMask 217) (s19915,get4 s19915 0) p19915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h46 h47 h64 h78 h91 h95 h96 h106 h109 h114 h120 h124 h128
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u92 := (R u124 (R u96 (R u91 Z1427 91) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s19915 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5040 u112 112) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z6462,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1972 u110 110),(R Z7766 u47 47),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3500⟩,⟨⟨(R u1 Z186 1),(R (R Z5565 u109 109) u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1101,Z6764,Z1101,Z1101⟩,Z2228,Z3829⟩,⟨⟨Z387,(R Z5986 u92 92),Z387,Z387⟩,⟨Z1300,(R (R Z7006 u47 47) u95 95),Z1300,Z1300⟩,Z2679,(R Z4414 u126 126)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z6224 u47 47),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u65 Z1700 65),(R Z7298 u95 95),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2941 121),(R (R Z4777 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5170 u109 109) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R Z6526 u92 92),Z917,Z917⟩,Z2013,Z3589⟩,⟨⟨Z254,(R (R Z5691 u112 112) u126 126),Z254,Z254⟩,⟨Z1126,Z6842,Z1126,Z1126⟩,(R u124 (R u106 Z2282 106) 124),Z3882⟩,⟨⟨(R Z462 u42 42),Z6042,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z7079 u47 47),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,(R u117 Z2741 117),(R Z4606 u120 120)⟩,⟨⟨Z666,Z6274,Z666,Z666⟩,⟨Z1789,(R (R Z7367 u47 47) u95 95),Z1789,Z1789⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4824 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5266 u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),(R Z6594 u95 95),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2053,Z3651⟩,⟨⟨Z316,(R (R (R Z5821 u109 109) u112 112) u126 126),Z316,Z316⟩,⟨(R Z1176 u95 95),Z6912,(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R (R Z2449 u109 109) u112 112),(R Z4031 u78 78)⟩,⟨⟨Z532,Z6094,Z532,Z532⟩,⟨(R Z1497 u95 95),(R (R Z7142 u47 47) u95 95),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u53 Z2760 53),(R (R Z4668 u112 112) u126 126)⟩,⟨⟨Z719,Z6318,Z719,Z719⟩,⟨(R u4 Z1827 4),(R Z7512 u92 92),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z3355,(R (R Z4868 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5333 u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1032 53),(R Z6680 u47 47),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u106 Z2166 106),Z3741⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1219 96),(R Z6943 u47 47),(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2582,(R Z4238 u120 120)⟩,⟨⟨(R u68 Z577 68),Z6162,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1531,(R Z7229 u95 95),Z1531,Z1531⟩,Z2871,(R Z4737 u78 78)⟩,⟨⟨(R Z755 u95 95),Z6374,(R Z755 u95 95),(R Z755 u95 95)⟩,⟨Z1871,(R Z7675 u47 47),Z1871,Z1871⟩,Z3418,(R (R (R Z4892 u78 78) u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5069 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z851 65),Z6470,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1976 u110 110),(R (R Z7788 u47 47) u95 95),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3536⟩,⟨⟨(R u65 Z208 65),(R (R Z5570 u112 112) u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1113,Z6781,Z1113,Z1113⟩,(R Z2238 u123 123),Z3854⟩,⟨⟨(R u65 Z415 65),Z5998,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1313,(R Z7028 u47 47),Z1313,Z1313⟩,(R (R Z2715 u114 114) u120 120),(R Z4484 u109 109)⟩,⟨⟨Z654,Z6238,Z654,Z654⟩,⟨Z1735,Z7310,Z1735,Z1735⟩,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z4791 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5179 u114 114) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z945 91),Z6546,(R u91 Z945 91),(R u91 Z945 91)⟩,Z2022,Z3595⟩,⟨⟨(R Z275 u78 78),(R (R Z5734 u112 112) u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1134,Z6869,Z1134,Z1134⟩,(R u46 Z2350 46),Z3886⟩,⟨⟨(R u106 Z476 106),Z6054,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R Z7086 u95 95),(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,(R u117 Z2745 117),(R (R Z4624 u109 109) u112 112)⟩,⟨⟨(R u46 Z670 46),Z6286,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1802,Z7447,Z1802,Z1802⟩,(R Z3233 u64 64),(R (R Z4843 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5285 u109 109) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),(R Z6618 u47 47),(R u4 Z986 4),(R u4 Z986 4)⟩,(R (R Z2077 u112 112) u120 120),Z3691⟩,⟨⟨Z323,(R (R Z5828 u109 109) u120 120),Z323,Z323⟩,⟨(R Z1180 u95 95),Z6920,(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R u46 Z2465 46),(R (R Z4046 u78 78) u127 127)⟩,⟨⟨Z546,Z6114,Z546,Z546⟩,⟨Z1505,Z7178,Z1505,Z1505⟩,(R u53 Z2807 53),(R (R Z4679 u114 114) u120 120)⟩,⟨⟨Z733,Z6326,Z733,Z733⟩,⟨(R u4 Z1837 4),(R Z7543 u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z3373,(R (R (R Z4876 u78 78) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5383 u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1058 117),Z6719,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R (R u106 Z2185 106) u110 110) u122 122),Z3775⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),Z6972,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2635,Z4258⟩,⟨⟨(R u68 Z590 68),Z6176,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1568,(R Z7248 u95 95),Z1568,Z1568⟩,(R Z2883 u64 64),(R (R Z4749 u78 78) u126 126)⟩,⟨⟨Z762,Z6394,Z762,Z762⟩,⟨(R u117 Z1903 117),(R (R Z7694 u47 47) u92 92),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3427,(R (R Z4897 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5087 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z891,(R Z6494 u92 92),Z891,Z891⟩,(R Z2001 u47 47),Z3550⟩,⟨⟨(R u65 Z218 65),(R (R Z5586 u126 126) u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1117,Z6787,Z1117,Z1117⟩,Z2242,Z3873⟩,⟨⟨(R u65 Z424 65),(R Z6018 u47 47),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1336 u92 92) u122 122),Z7053,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,(R u53 Z2729 53),(R Z4506 u126 126)⟩,⟨⟨Z658,(R Z6252 u92 92),Z658,Z658⟩,⟨(R u106 Z1749 106),(R Z7343 u92 92),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u57 Z3010 57),(R (R Z4795 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5194,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z954 91),(R Z6560 u47 47),(R u91 Z954 91),(R u91 Z954 91)⟩,Z2026,Z3620⟩,⟨⟨(R Z280 u78 78),(R (R Z5796 u112 112) u114 114),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1151,(R Z6898 u47 47),Z1151,Z1151⟩,(R u46 Z2357 46),(R Z4008 u78 78)⟩,⟨⟨(R Z514 u27 27),Z6064,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1469,Z7108,Z1469,Z1469⟩,(R u117 Z2750 117),(R (R Z4641 u109 109) u126 126)⟩,⟨⟨Z706,Z6302,Z706,Z706⟩,⟨Z1813,(R Z7456 u95 95),Z1813,Z1813⟩,Z3319,(R (R Z4848 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5293 u112 112),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z999 68),(R Z6642 u47 47),(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R Z2082 u112 112) u120 120),Z3725⟩,⟨⟨Z330,(R (R (R Z5837 u109 109) u126 126) u127 127),Z330,Z330⟩,⟨Z1192,Z6927,Z1192,Z1192⟩,(R (R Z2479 u47 47) u64 64),Z4154⟩,⟨⟨(R u4 Z555 4),(R Z6126 u92 92),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1509,(R Z7185 u47 47),Z1509,Z1509⟩,(R u53 Z2817 53),(R Z4695 u120 120)⟩,⟨⟨Z740,Z6342,Z740,Z740⟩,⟨(R u68 Z1853 68),(R Z7620 u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z3384,(R (R (R Z4881 u78 78) u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5399 u112 112) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1065 117),Z6736,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2189,Z3787⟩,⟨⟨(R u68 Z366 68),Z5962,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6985 u92 92),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2658,(R Z4290 u114 114)⟩,⟨⟨Z603,(R Z6190 u92 92),Z603,Z603⟩,⟨(R u96 Z1646 96),(R Z7260 u95 95),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u57 Z2916 57),(R (R Z4760 u78 78) u109 109)⟩,⟨⟨Z780,Z6418,Z780,Z780⟩,⟨Z1924,(R (R Z7720 u47 47) u92 92),Z1924,Z1924⟩,Z3469,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5114 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z913 u114 114),(R Z6510 u92 92),(R Z913 u114 114),(R Z913 u114 114)⟩,Z2008,Z3582⟩,⟨⟨Z249,(R (R Z5681 u109 109) u114 114),Z249,Z249⟩,⟨Z1122,Z6796,Z1122,Z1122⟩,(R (R Z2268 u42 42) u60 60),Z3877⟩,⟨⟨(R u65 Z431 65),Z6034,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z7070,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩,(R u117 Z2737 117),(R Z4590 u109 109)⟩,⟨⟨(R u46 Z662 46),Z6262,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1773,Z7357,Z1773,Z1773⟩,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R (R Z4819 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5227 u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z966,(R Z6576 u95 95),Z966,Z966⟩,Z2030,Z3639⟩,⟨⟨Z304,(R (R Z5801 u112 112) u127 127),Z304,Z304⟩,⟨Z1162,Z6907,Z1162,Z1162⟩,(R u46 Z2364 46),(R (R Z4021 u78 78) u112 112)⟩,⟨⟨Z523,Z6076,Z523,Z523⟩,⟨Z1473,Z7131,Z1473,Z1473⟩,(R u53 Z2755 53),(R (R Z4650 u112 112) u114 114)⟩,⟨⟨Z711,Z6310,Z711,Z711⟩,⟨Z1817,(R Z7486 u47 47),Z1817,Z1817⟩,Z3341,(R (R Z4853 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5298 u114 114),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1012 68),(R Z6662 u47 47),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u121 (R u106 Z2119 106) 121),Z3733⟩,⟨⟨(R u4 Z335 4),(R (R Z5843 u112 112) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1208 u32 32),Z6936,(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u121 (R u117 Z2550 117) 121),(R Z4175 u120 120)⟩,⟨⟨(R u4 Z563 4),Z6142,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1519,(R Z7199 u47 47),Z1519,Z1519⟩,(R u117 Z2844 117),(R (R Z4719 u120 120) u127 127)⟩,⟨⟨Z749,(R Z6358 u92 92),Z749,Z749⟩,⟨(R u68 Z1860 68),(R Z7649 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3412,(R (R (R Z4885 u78 78) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5552 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1087,(R Z6745 u47 47),Z1087,Z1087⟩,(R Z2214 u47 47),Z3806⟩,⟨⟨(R u68 Z373 68),Z5972,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,Z6996,Z1288,Z1288⟩,(R Z2665 u123 123),Z4377⟩,⟨⟨Z637,Z6206,Z637,Z637⟩,⟨(R u96 (R (R Z1653 u92 92) u95 95) 96),(R Z7275 u47 47),(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u96 (R (R Z1653 u92 92) u95 95) 96)⟩,(R u57 Z2928 57),(R (R Z4766 u78 78) u126 126)⟩,⟨⟨(R Z784 u32 32),Z6442,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u46 Z1942 46),(R Z7751 u47 47),(R u46 Z1942 46),(R u46 Z1942 46)⟩,Z3473,(R Z4978 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5042 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z6464,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1973,(R (R Z7773 u47 47) u95 95),Z1973,Z1973⟩,Z3505⟩,⟨⟨(R u65 Z202 65),(R (R Z5566 u112 112) u114 114),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1103,(R Z6768 u92 92),Z1103,Z1103⟩,Z2230,Z3830⟩,⟨⟨(R u1 Z389 1),Z5990,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1302,(R Z7007 u95 95),Z1302,Z1302⟩,(R Z2691 u60 60),(R Z4417 u127 127)⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z6226,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1706,Z7301,Z1706,Z1706⟩,(R u121 Z2942 121),(R (R Z4778 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5173 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u27 27),(R Z6536 u95 95),(R Z938 u27 27),(R Z938 u27 27)⟩,Z2014,Z3591⟩,⟨⟨Z258,(R (R Z5707 u126 126) u127 127),Z258,Z258⟩,⟨Z1127,Z6843,Z1127,Z1127⟩,(R u124 (R u106 Z2284 106) 124),Z3883⟩,⟨⟨(R Z464 u42 42),Z6044,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1415 u27 27) u32 32),Z7080,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R u117 Z2742 117),(R Z4607 u120 120)⟩,⟨⟨(R u46 Z667 46),Z6276,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1794,(R Z7368 u95 95),Z1794,Z1794⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4825 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5267 u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),Z6602,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2056,Z3683⟩,⟨⟨Z317,(R (R (R Z5822 u109 109) u112 112) u127 127),Z317,Z317⟩,⟨(R Z1177 u95 95),(R Z6914 u47 47),(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R Z4035 u78 78) u120 120)⟩,⟨⟨(R u91 Z535 91),Z6102,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1498,(R Z7149 u47 47),Z1498,Z1498⟩,(R u53 Z2762 53),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨Z722,Z6320,Z722,Z722⟩,⟨(R u4 Z1828 4),(R (R Z7513 u92 92) u95 95),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z3357,(R (R Z4869 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5338 u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1038 53),(R Z6702 u47 47),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u106 Z2171 106),Z3756⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1222 96),(R Z6956 u47 47),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2585,(R Z4239 u120 120)⟩,⟨⟨(R u68 Z581 68),Z6170,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1537 96),(R Z7235 u47 47),(R u96 Z1537 96),(R u96 Z1537 96)⟩,Z2878,(R (R Z4743 u78 78) u109 109)⟩,⟨⟨(R Z756 u95 95),Z6378,(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u53 Z1879 53),(R Z7679 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3422,(R (R (R Z4893 u78 78) u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5074,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z864,(R Z6482 u47 47),Z864,Z864⟩,⟨Z1977,(R Z7834 u47 47),Z1977,Z1977⟩,Z3540⟩,⟨⟨(R u65 Z212 65),(R (R Z5571 u112 112) u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1114,(R Z6782 u92 92),Z1114,Z1114⟩,(R Z2239 u123 123),Z3861⟩,⟨⟨(R u65 Z418 65),Z6002,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1320,Z7038,Z1320,Z1320⟩,(R u53 Z2721 53),(R Z4486 u112 112)⟩,⟨⟨Z655,Z6242,Z655,Z655⟩,⟨(R Z1736 u42 42),(R Z7317 u47 47),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u57 Z2951 57),(R (R Z4792 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5181 u114 114) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z948 91),Z6552,(R u91 Z948 91),(R u91 Z948 91)⟩,Z2023,Z3596⟩,⟨⟨(R Z276 u78 78),(R (R Z5736 u112 112) u126 126),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1135,(R Z6875 u47 47),Z1135,Z1135⟩,(R u46 Z2351 46),Z3911⟩,⟨⟨(R u106 Z482 106),(R Z6058 u92 92),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z7092 u47 47),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,(R u117 Z2747 117),(R (R Z4626 u109 109) u114 114)⟩,⟨⟨(R u46 Z671 46),Z6294,(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1803,Z7448,Z1803,Z1803⟩,(R (R Z3234 u47 47) u64 64),(R Z4844 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5286 u109 109) u114 114),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),Z6622,(R u4 Z987 4),(R u4 Z987 4)⟩,(R Z2079 u120 120),Z3694⟩,⟨⟨Z327,(R (R Z5830 u109 109) u126 126),Z327,Z327⟩,⟨(R Z1181 u95 95),Z6922,(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u46 Z2467 46),(R Z4114 u126 126)⟩,⟨⟨(R u4 Z548 4),Z6118,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1506,(R Z7179 u95 95),Z1506,Z1506⟩,(R u53 Z2808 53),(R (R Z4686 u114 114) u126 126)⟩,⟨⟨Z735,Z6330,Z735,Z735⟩,⟨(R u4 Z1838 4),(R Z7554 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z3375,(R (R (R Z4877 u78 78) u109 109) u114 114)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5390 u109 109) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1059 117),Z6721,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R (R u106 Z2186 106) u122 122),Z3776⟩,⟨⟨(R u4 Z353 4),Z5954,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6973 u95 95),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2639,Z4278⟩,⟨⟨(R Z595 u92 92),Z6178,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1569,Z7251,Z1569,Z1569⟩,(R Z2884 u64 64),(R (R Z4750 u78 78) u127 127)⟩,⟨⟨Z771,Z6402,Z771,Z771⟩,⟨(R u117 Z1907 117),(R (R (R Z7702 u47 47) u92 92) u95 95),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z3428,(R (R (R Z4899 u78 78) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5108 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z895,(R (R Z6498 u92 92) u95 95),Z895,Z895⟩,(R Z2002 u47 47),Z3566⟩,⟨⟨(R u65 Z219 65),(R Z5655 u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1118,Z6788,Z1118,Z1118⟩,Z2247,Z3874⟩,⟨⟨(R u65 Z427 65),(R Z6020 u47 47),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z7057 u92 92),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,(R u53 Z2732 53),(R Z4510 u127 127)⟩,⟨⟨(R u46 Z659 46),Z6254,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1761 u114 114),(R (R Z7350 u47 47) u92 92),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u57 Z3011 57),(R (R Z4797 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5200 u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z956,Z6562,Z956,Z956⟩,Z2027,Z3632⟩,⟨⟨Z281,(R Z5797 u112 112),Z281,Z281⟩,⟨Z1155,Z6901,Z1155,Z1155⟩,(R u46 Z2358 46),(R (R Z4017 u78 78) u109 109)⟩,⟨⟨Z515,Z6070,Z515,Z515⟩,⟨Z1470,(R Z7118 u92 92),Z1470,Z1470⟩,(R u117 Z2751 117),(R (R Z4643 u109 109) u126 126)⟩,⟨⟨Z707,Z6304,Z707,Z707⟩,⟨Z1814,(R (R Z7458 u47 47) u95 95),Z1814,Z1814⟩,Z3331,(R Z4850 u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5294 u112 112) u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R Z6644 u47 47),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u57 Z2095 57),Z3727⟩,⟨⟨Z332,(R (R (R Z5839 u112 112) u114 114) u120 120),Z332,Z332⟩,⟨(R Z1203 u32 32),(R Z6929 u47 47),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u57 (R u53 Z2512 53) 57),(R Z4167 u114 114)⟩,⟨⟨(R u4 Z557 4),Z6130,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1510,Z7186,Z1510,Z1510⟩,(R u53 Z2818 53),(R Z4702 u126 126)⟩,⟨⟨Z742,Z6344,Z742,Z742⟩,⟨(R u68 Z1854 68),(R Z7633 u92 92),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z3385,(R (R (R Z4882 u78 78) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5401 u112 112) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),(R Z6737 u92 92),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2198,Z3789⟩,⟨⟨(R u68 Z367 68),Z5966,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z6989 u47 47) u92 92),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R Z2660 u123 123),(R Z4298 u120 120)⟩,⟨⟨Z609,Z6196,Z609,Z609⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z7262 u47 47) u95 95),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,(R u57 Z2918 57),(R (R Z4761 u78 78) u112 112)⟩,⟨⟨(R Z781 u32 32),Z6422,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u46 Z1935 46),(R (R Z7730 u47 47) u92 92),(R u46 Z1935 46),(R u46 Z1935 46)⟩,Z3470,Z4938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5158 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z914 u114 114),(R Z6514 u92 92),(R Z914 u114 114),(R Z914 u114 114)⟩,Z2010,Z3583⟩,⟨⟨Z250,(R Z5682 u109 109),Z250,Z250⟩,⟨Z1123,(R Z6803 u47 47),Z1123,Z1123⟩,(R u124 (R u106 Z2271 106) 124),Z3879⟩,⟨⟨Z436,Z6036,Z436,Z436⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R Z7071 u92 92),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩,(R u117 Z2738 117),(R Z4594 u112 112)⟩,⟨⟨Z663,Z6266,Z663,Z663⟩,⟨Z1782,(R Z7359 u47 47),Z1782,Z1782⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4820 u78 78) u114 114)⟩⟩,⟨⟨⟨Z88,(R Z5228 u112 112),Z88,Z88⟩,⟨Z970,(R Z6584 u95 95),Z970,Z970⟩,Z2038,Z3641⟩,⟨⟨Z306,(R (R (R Z5817 u109 109) u112 112) u114 114),Z306,Z306⟩,⟨Z1165,(R Z6908 u95 95),Z1165,Z1165⟩,(R u46 Z2368 46),(R (R Z4023 u78 78) u112 112)⟩,⟨⟨(R u91 Z525 91),Z6078,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1479,Z7132,Z1479,Z1479⟩,(R u53 Z2756 53),(R Z4654 u112 112)⟩,⟨⟨Z713,Z6312,Z713,Z713⟩,⟨Z1818,(R Z7501 u92 92),Z1818,Z1818⟩,Z3351,(R Z4854 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5305 u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),(R Z6664 u47 47),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u121 Z2123 121),Z3735⟩,⟨⟨(R u4 Z339 4),(R (R Z5845 u112 112) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1210 96),(R Z6937 u95 95),(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u121 (R u117 Z2551 117) 121),(R Z4182 u126 126)⟩,⟨⟨(R u4 Z564 4),Z6146,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1520,(R Z7212 u47 47),Z1520,Z1520⟩,(R u117 Z2845 117),(R (R Z4729 u126 126) u127 127)⟩,⟨⟨(R Z752 u95 95),Z6362,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u68 Z1862 68),Z7650,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z3413,(R (R (R Z4887 u78 78) u112 112) u126 126)⟩⟩,⟨⟨⟨Z175,(R (R Z5559 u109 109) u112 112),Z175,Z175⟩,⟨Z1088,Z6746,Z1088,Z1088⟩,Z2220,Z3823⟩,⟨⟨(R u68 Z377 68),Z5974,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1293,(R Z6998 u47 47),Z1293,Z1293⟩,Z2666,(R Z4396 u112 112)⟩,⟨⟨Z639,Z6210,Z639,Z639⟩,⟨(R u1 Z1663 1),(R Z7280 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2929 57),(R (R Z4767 u78 78) u127 127)⟩,⟨⟨(R u96 Z790 96),(R Z6450 u92 92),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1962,Z7754,Z1962,Z1962⟩,Z3475,(R (R Z5029 u109 109) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5056 u126 126) u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z845 65),Z6466,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1974 u110 110),(R Z7782 u95 95),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3531⟩,⟨⟨(R u65 Z206 65),(R Z5567 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1104,Z6769,Z1104,Z1104⟩,Z2233,Z3833⟩,⟨⟨(R u1 Z392 1),Z5992,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1305,(R Z7019 u47 47),Z1305,Z1305⟩,(R u124 Z2700 124),(R Z4418 u127 127)⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z6234,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1712,Z7302,Z1712,Z1712⟩,(R u121 Z2943 121),(R (R Z4782 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5174 u112 112) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,Z6538,Z940,Z940⟩,Z2016,Z3593⟩,⟨⟨Z264,(R (R Z5725 u109 109) u112 112),Z264,Z264⟩,⟨Z1128,(R Z6845 u47 47),Z1128,Z1128⟩,(R u46 Z2304 46),Z3884⟩,⟨⟨(R Z466 u42 42),Z6046,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R (R (R Z1416 u27 27) u32 32) u60 60),Z7083,(R (R (R Z1416 u27 27) u32 32) u60 60),(R (R (R Z1416 u27 27) u32 32) u60 60)⟩,(R u117 Z2743 117),(R Z4614 u126 126)⟩,⟨⟨(R u46 Z668 46),(R Z6282 u47 47),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1797,Z7383,Z1797,Z1797⟩,(R Z3180 u64 64),(R (R Z4841 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5278 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),Z6606,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2057,Z3684⟩,⟨⟨Z321,(R (R Z5823 u109 109) u114 114),Z321,Z321⟩,⟨Z1178,Z6915,Z1178,Z1178⟩,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R Z4041 u78 78) u126 126)⟩,⟨⟨(R u91 Z538 91),Z6106,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R Z1499 u95 95),Z7173,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u117 Z2789 117),(R Z4674 u114 114)⟩,⟨⟨(R Z728 u47 47),Z6322,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u4 Z1834 4),(R Z7522 u95 95),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z3359,(R Z4871 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5339 u127 127),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1053 117),(R Z6704 u47 47),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u106 Z2177 106),Z3758⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5862 u114 114) u126 126) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1231 u120 120),Z6964,(R Z1231 u120 120),(R Z1231 u120 120)⟩,Z2623,(R Z4246 u126 126)⟩,⟨⟨(R u68 Z583 68),Z6172,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z7238 u92 92),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,(R Z2880 u64 64),(R (R Z4744 u78 78) u112 112)⟩,⟨⟨(R Z757 u95 95),Z6382,(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u53 Z1885 53),(R Z7685 u47 47),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3424,(R (R Z4894 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5081 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,(R Z6484 u47 47),Z882,Z882⟩,Z1984,Z3545⟩,⟨⟨(R u65 Z213 65),(R Z5572 u114 114),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1115,Z6783,Z1115,Z1115⟩,(R Z2240 u123 123),Z3866⟩,⟨⟨(R u65 Z421 65),Z6006,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,Z7043,Z1322,Z1322⟩,(R u53 Z2725 53),(R Z4498 u120 120)⟩,⟨⟨(R u46 Z656 46),Z6246,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1738 u42 42),Z7333,(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u57 Z2953 57),(R (R Z4793 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5188 u120 120) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z950,(R Z6557 u47 47),Z950,Z950⟩,Z2024,Z3611⟩,⟨⟨Z277,(R (R Z5789 u109 109) u112 112),Z277,Z277⟩,⟨Z1137,Z6888,Z1137,Z1137⟩,(R u46 Z2352 46),(R Z3971 u127 127)⟩,⟨⟨(R Z487 u78 78),(R Z6060 u92 92),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1447,(R Z7098 u95 95),Z1447,Z1447⟩,(R u117 Z2748 117),(R Z4630 u109 109)⟩,⟨⟨(R u46 Z672 46),Z6296,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1805,(R Z7450 u47 47),Z1805,Z1805⟩,(R (R Z3235 u47 47) u64 64),(R (R Z4845 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5290 u109 109) u126 126),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z989 4),Z6630,(R u4 Z989 4),(R u4 Z989 4)⟩,(R (R Z2080 u112 112) u120 120),Z3696⟩,⟨⟨Z328,(R (R (R Z5833 u109 109) u120 120) u126 126),Z328,Z328⟩,⟨Z1182,(R Z6923 u95 95),Z1182,Z1182⟩,(R u46 Z2469 46),Z4126⟩,⟨⟨(R u4 Z551 4),Z6122,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1507,Z7182,Z1507,Z1507⟩,(R u53 Z2809 53),(R (R Z4690 u114 114) u127 127)⟩,⟨⟨Z736,(R Z6338 u47 47),Z736,Z736⟩,⟨(R u68 Z1848 68),(R Z7575 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z3376,(R (R Z4878 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5395 u109 109) u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1062 117),Z6732,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3778⟩,⟨⟨(R u68 Z361 68),Z5958,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R Z6979 u47 47),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2646,(R Z4282 u109 109)⟩,⟨⟨Z599,Z6182,Z599,Z599⟩,⟨Z1573,(R Z7254 u47 47),Z1573,Z1573⟩,(R Z2885 u64 64),(R Z4752 u78 78)⟩,⟨⟨Z773,Z6410,Z773,Z773⟩,⟨(R u117 Z1909 117),(R (R Z7709 u47 47) u92 92),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3430,(R (R (R Z4900 u78 78) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5111 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z901,(R (R Z6500 u92 92) u95 95),Z901,Z901⟩,(R Z2003 u47 47),Z3570⟩,⟨⟨Z225,(R Z5661 u126 126),Z225,Z225⟩,⟨Z1119,(R Z6790 u47 47),Z1119,Z1119⟩,(R Z2264 u42 42),Z3875⟩,⟨⟨(R u65 Z428 65),Z6022,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1338 u92 92) u122 122),Z7058,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R u53 Z2735 53),Z4520⟩,⟨⟨Z660,Z6256,Z660,Z660⟩,⟨Z1765,(R Z7353 u95 95),Z1765,Z1765⟩,(R u57 Z3013 57),(R (R Z4798 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5201 u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z958 91),(R Z6570 u95 95),(R u91 Z958 91),(R u91 Z958 91)⟩,Z2028,Z3633⟩,⟨⟨Z302,(R (R Z5798 u112 112) u120 120),Z302,Z302⟩,⟨Z1158,Z6902,Z1158,Z1158⟩,(R u46 Z2362 46),(R (R Z4019 u78 78) u109 109)⟩,⟨⟨(R Z517 u27 27),Z6072,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1471,(R (R Z7119 u92 92) u95 95),Z1471,Z1471⟩,(R u117 Z2752 117),(R (R Z4644 u109 109) u126 126)⟩,⟨⟨Z708,(R Z6306 u92 92),Z708,Z708⟩,⟨Z1815,(R Z7476 u47 47),Z1815,Z1815⟩,Z3333,(R (R Z4851 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5296 u112 112) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),Z6646,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u121 (R u106 Z2112 106) 121),Z3729⟩,⟨⟨Z333,(R (R (R Z5841 u112 112) u114 114) u126 126),Z333,Z333⟩,⟨(R Z1206 u32 32),Z6930,(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R u57 (R u53 Z2518 53) 57),Z4171⟩,⟨⟨(R u4 Z560 4),(R Z6134 u95 95),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1517,Z7192,Z1517,Z1517⟩,(R u53 Z2820 53),(R (R Z4714 u120 120) u126 126)⟩,⟨⟨Z744,Z6350,Z744,Z744⟩,⟨(R u68 Z1857 68),(R (R Z7640 u47 47) u92 92),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z3388,(R (R (R Z4883 u78 78) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5402 u112 112) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),Z6738,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2210 u47 47),Z3799⟩,⟨⟨(R u68 Z371 68),Z5968,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R Z6992 u95 95),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2661 u123 123),(R Z4306 u126 126)⟩,⟨⟨Z615,(R Z6198 u95 95),Z615,Z615⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z7263 u95 95),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,(R u57 Z2921 57),(R (R Z4762 u78 78) u114 114)⟩,⟨⟨(R Z782 u32 32),Z6426,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1937,(R Z7735 u95 95),Z1937,Z1937⟩,Z3471,(R Z4951 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5165 u109 109) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z915 u114 114),(R (R Z6522 u47 47) u92 92),(R Z915 u114 114),(R Z915 u114 114)⟩,Z2011,Z3585⟩,⟨⟨Z251,(R (R Z5683 u109 109) u120 120),Z251,Z251⟩,⟨Z1124,Z6819,Z1124,Z1124⟩,(R u124 Z2276 124),Z3880⟩,⟨⟨Z440,Z6038,Z440,Z440⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z7072,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,(R u117 Z2739 117),(R Z4598 u114 114)⟩,⟨⟨Z664,Z6268,Z664,Z664⟩,⟨Z1787,(R Z7364 u95 95),Z1787,Z1787⟩,(R u57 (R u53 Z3116 53) 57),(R Z4821 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5260 u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z6590 u47 47) u95 95),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2044,Z3644⟩,⟨⟨Z310,(R (R Z5818 u109 109) u112 112),Z310,Z310⟩,⟨Z1167,Z6910,Z1167,Z1167⟩,Z2445,(R (R Z4024 u78 78) u112 112)⟩,⟨⟨(R u91 Z529 91),(R Z6090 u47 47),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1495 u95 95),(R Z7134 u47 47),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u53 Z2757 53),(R (R Z4660 u112 112) u120 120)⟩,⟨⟨Z716,(R Z6314 u95 95),Z716,Z716⟩,⟨(R u4 Z1822 4),Z7502,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z3352,(R (R Z4855 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5312 u126 126) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1018 u92 92),Z6666,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u121 Z2125 121),Z3737⟩,⟨⟨(R u4 Z340 4),(R (R Z5846 u112 112) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1213 96),Z6940,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2576,(R Z4186 u127 127)⟩,⟨⟨(R u4 Z566 4),(R Z6158 u47 47),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1527 96),(R Z7224 u47 47),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u117 Z2848 117),(R (R Z4730 u126 126) u127 127)⟩,⟨⟨Z753,(R Z6366 u95 95),Z753,Z753⟩,⟨(R u68 Z1863 68),(R (R Z7657 u47 47) u95 95),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3415,(R (R (R Z4888 u78 78) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5561 u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1090,Z6754,Z1090,Z1090⟩,Z2222,Z3826⟩,⟨⟨(R u68 Z378 68),Z5978,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1296,(R Z7003 u95 95),Z1296,Z1296⟩,Z2667,(R Z4406 u120 120)⟩,⟨⟨(R Z646 u78 78),Z6214,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1689 65),(R Z7290 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2939 121),(R Z4773 u78 78)⟩,⟨⟨(R u96 Z792 96),(R Z6452 u92 92),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1963,(R Z7756 u47 47),Z1963,Z1963⟩,Z3491,(R (R Z5034 u109 109) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5065 u109 109),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z849 65),Z6468,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1975 u110 110),(R (R Z7784 u47 47) u95 95),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3534⟩,⟨⟨(R u65 Z207 65),(R (R Z5568 u112 112) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1105,(R Z6776 u47 47),Z1105,Z1105⟩,(R Z2236 u123 123),Z3837⟩,⟨⟨(R u1 Z398 1),(R Z5994 u95 95),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1310,Z7022,Z1310,Z1310⟩,(R u124 Z2701 124),(R Z4482 u109 109)⟩,⟨⟨Z653,Z6236,Z653,Z653⟩,⟨(R Z1734 u42 42),(R Z7304 u47 47),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u121 Z2944 121),(R Z4785 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5176 u112 112) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u27 27),Z6542,(R Z941 u27 27),(R Z941 u27 27)⟩,Z2021,Z3594⟩,⟨⟨Z270,(R (R Z5730 u109 109) u126 126),Z270,Z270⟩,⟨Z1129,(R Z6860 u47 47),Z1129,Z1129⟩,(R Z2321 u47 47),Z3885⟩,⟨⟨(R u106 Z470 106),Z6050,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R Z1418 u27 27) u60 60),Z7085,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,(R u117 Z2744 117),(R (R Z4622 u109 109) u112 112)⟩,⟨⟨Z669,(R Z6284 u47 47),Z669,Z669⟩,⟨Z1799,(R Z7431 u47 47),Z1799,Z1799⟩,(R (R Z3232 u47 47) u64 64),(R (R Z4842 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5283 u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),Z6610,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2060,Z3689⟩,⟨⟨Z322,(R (R (R Z5826 u109 109) u114 114) u126 126),Z322,Z322⟩,⟨(R Z1179 u95 95),Z6917,(R Z1179 u95 95),(R Z1179 u95 95)⟩,(R (R Z2452 u112 112) u127 127),(R (R Z4043 u78 78) u126 126)⟩,⟨⟨Z541,Z6110,Z541,Z541⟩,⟨Z1500,Z7176,Z1500,Z1500⟩,(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R Z4678 u114 114) u120 120)⟩,⟨⟨Z732,Z6324,Z732,Z732⟩,⟨(R u4 Z1836 4),(R Z7528 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z3372,(R (R Z4874 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5368,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1056 117),Z6716,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R (R (R u106 Z2183 106) u110 110) u122 122),Z3763⟩,⟨⟨(R u4 Z351 4),(R (R Z5868 u126 126) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,(R Z6968 u47 47),Z1235,Z1235⟩,Z2634,(R Z4250 u127 127)⟩,⟨⟨(R u68 Z587 68),Z6174,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1567,(R (R Z7245 u47 47) u92 92),Z1567,Z1567⟩,(R Z2881 u64 64),(R (R Z4747 u78 78) u120 120)⟩,⟨⟨Z758,(R Z6390 u47 47),Z758,Z758⟩,⟨(R u117 Z1900 117),(R (R Z7688 u92 92) u95 95),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3425,(R (R Z4896 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5086 u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z885,Z6486,Z885,Z885⟩,(R Z1998 u47 47),Z3546⟩,⟨⟨(R u65 Z214 65),(R (R Z5582 u120 120) u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1116,Z6786,Z1116,Z1116⟩,(R Z2241 u123 123),Z3868⟩,⟨⟨(R u65 Z422 65),Z6010,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1331,(R Z7050 u47 47),Z1331,Z1331⟩,(R u53 Z2728 53),(R Z4499 u120 120)⟩,⟨⟨Z657,(R Z6250 u92 92),Z657,Z657⟩,⟨(R u106 Z1743 106),(R Z7334 u95 95),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u57 Z2955 57),(R Z4794 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5192 u126 126) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z952 91),(R Z6558 u47 47),(R u91 Z952 91),(R u91 Z952 91)⟩,Z2025,Z3613⟩,⟨⟨(R Z279 u78 78),(R (R Z5794 u109 109) u126 126),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1146,(R Z6892 u95 95),Z1146,Z1146⟩,(R u46 Z2356 46),(R Z3994 u78 78)⟩,⟨⟨Z493,Z6062,Z493,Z493⟩,⟨Z1450,(R Z7107 u92 92),Z1450,Z1450⟩,(R u117 Z2749 117),(R (R Z4634 u109 109) u120 120)⟩,⟨⟨Z705,Z6298,Z705,Z705⟩,⟨Z1808,(R Z7455 u95 95),Z1808,Z1808⟩,(R Z3237 u47 47),(R (R Z4847 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z5292 u112 112) u114 114),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z990 4),Z6634,(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R Z2081 u112 112) u120 120),Z3719⟩,⟨⟨Z329,(R (R (R Z5834 u109 109) u120 120) u127 127),Z329,Z329⟩,⟨Z1186,Z6926,Z1186,Z1186⟩,Z2472,Z4134⟩,⟨⟨(R u4 Z554 4),Z6124,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1508,Z7183,Z1508,Z1508⟩,(R u53 Z2810 53),(R Z4694 u120 120)⟩,⟨⟨Z738,(R Z6340 u47 47),Z738,Z738⟩,⟨(R u68 Z1851 68),(R (R Z7602 u47 47) u95 95),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z3382,(R (R (R Z4879 u78 78) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5397 u112 112) u114 114),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1064 117),Z6733,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3780⟩,⟨⟨(R u68 Z365 68),Z5960,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6982 u92 92),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2649,(R Z4286 u112 112)⟩,⟨⟨Z602,Z6186,Z602,Z602⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z7259 u95 95),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,(R u57 Z2914 57),(R Z4754 u78 78)⟩,⟨⟨(R Z779 u32 32),(R Z6414 u95 95),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u117 Z1913 117),(R Z7718 u92 92),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z3465,(R (R (R Z4903 u78 78) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5113 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z911,(R Z6502 u92 92),Z911,Z911⟩,Z2007,Z3581⟩,⟨⟨Z228,(R (R Z5680 u109 109) u112 112),Z228,Z228⟩,⟨Z1121,Z6791,Z1121,Z1121⟩,(R (R Z2266 u42 42) u60 60),Z3876⟩,⟨⟨(R u65 Z430 65),Z6030,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1381 91),(R Z7065 u47 47),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u53 Z2736 53),(R Z4539 u120 120)⟩,⟨⟨(R u46 Z661 46),(R Z6260 u95 95),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1771,Z7356,Z1771,Z1771⟩,(R u128 (R u124 Z3095 124) 128),(R (R Z4818 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5207 u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z961 91),(R Z6572 u95 95),(R u91 Z961 91),(R u91 Z961 91)⟩,Z2029,Z3637⟩,⟨⟨Z303,(R (R Z5800 u112 112) u126 126),Z303,Z303⟩,⟨Z1161,Z6905,Z1161,Z1161⟩,(R u46 Z2363 46),(R (R Z4020 u78 78) u109 109)⟩,⟨⟨(R Z518 u27 27),Z6074,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1472,(R Z7128 u95 95),Z1472,Z1472⟩,(R u53 Z2754 53),(R (R Z4646 u109 109) u127 127)⟩,⟨⟨Z710,(R Z6308 u92 92),Z710,Z710⟩,⟨Z1816,(R Z7480 u47 47),Z1816,Z1816⟩,Z3337,(R (R Z4852 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5297 u112 112) u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),Z6654,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u121 (R u106 Z2117 106) 121),Z3732⟩,⟨⟨Z334,(R (R (R Z5842 u112 112) u114 114) u127 127),Z334,Z334⟩,⟨(R Z1207 u32 32),Z6934,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u121 (R u117 Z2544 117) 121),(R Z4174 u120 120)⟩,⟨⟨(R u4 Z561 4),Z6138,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1518,(R Z7193 u95 95),Z1518,Z1518⟩,(R u53 Z2821 53),(R (R Z4718 u120 120) u127 127)⟩,⟨⟨Z746,Z6354,Z746,Z746⟩,⟨(R u68 Z1859 68),Z7645,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z3390,(R (R Z4884 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5417 u126 126) u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1076,Z6741,Z1076,Z1076⟩,(R Z2212 u47 47),Z3801⟩,⟨⟨(R u68 Z372 68),Z5970,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),Z6995,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2663 u123 123),(R Z4310 u127 127)⟩,⟨⟨Z619,Z6202,Z619,Z619⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z7269 u47 47),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u57 Z2922 57),(R (R Z4764 u78 78) u120 120)⟩,⟨⟨(R Z783 u32 32),(R Z6438 u47 47),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u46 Z1939 46),(R (R Z7738 u47 47) u95 95),(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z3472,(R Z4972 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5166 u109 109) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z916 u114 114),(R (R Z6524 u47 47) u92 92),(R Z916 u114 114),(R Z916 u114 114)⟩,Z2012,Z3586⟩,⟨⟨Z253,(R (R Z5685 u109 109) u126 126),Z253,Z253⟩,⟨Z1125,(R Z6829 u92 92),Z1125,Z1125⟩,(R u124 Z2278 124),Z3881⟩,⟨⟨Z461,Z6040,Z461,Z461⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z7075,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩,(R u117 Z2740 117),Z4602⟩,⟨⟨(R u46 Z665 46),Z6270,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1788,(R Z7365 u95 95),Z1788,Z1788⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4822 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5261 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z6592 u47 47) u95 95),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2052,Z3647⟩,⟨⟨Z315,(R (R (R Z5819 u109 109) u112 112) u120 120),Z315,Z315⟩,⟨Z1174,Z6911,Z1174,Z1174⟩,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R Z4027 u78 78) u114 114)⟩,⟨⟨(R u91 Z531 91),(R Z6092 u47 47),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1496 u95 95),Z7135,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u53 Z2758 53),(R (R Z4666 u112 112) u126 126)⟩,⟨⟨Z717,(R Z6316 u95 95),Z717,Z717⟩,⟨(R u4 Z1825 4),(R Z7509 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z3353,(R (R Z4857 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5332 u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),(R Z6678 u47 47),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u106 Z2164 106),Z3739⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5848 u112 112) u120 120) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1216 96),Z6941,(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2581,(R Z4187 u127 127)⟩,⟨⟨(R u68 Z574 68),(R Z6160 u47 47),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1528 96),Z7228,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R (R Z2857 u120 120) u127 127),(R Z4734 u78 78)⟩,⟨⟨(R Z754 u95 95),Z6370,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u68 Z1864 68),(R Z7664 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z3417,(R (R (R Z4890 u78 78) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5564 u109 109) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1098,(R Z6761 u47 47),Z1098,Z1098⟩,Z2224,Z3827⟩,⟨⟨(R u68 Z379 68),Z5982,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1299,(R Z7004 u95 95),Z1299,Z1299⟩,Z2678,(R Z4407 u120 120)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z6222 u47 47),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u65 Z1698 65),Z7297,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2940 121),(R (R Z4776 u78 78) u109 109)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z6458 u95 95),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R Z1971 u110 110),(R Z7760 u47 47),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3498,(R (R Z5035 u109 109) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19915 ok19915)
