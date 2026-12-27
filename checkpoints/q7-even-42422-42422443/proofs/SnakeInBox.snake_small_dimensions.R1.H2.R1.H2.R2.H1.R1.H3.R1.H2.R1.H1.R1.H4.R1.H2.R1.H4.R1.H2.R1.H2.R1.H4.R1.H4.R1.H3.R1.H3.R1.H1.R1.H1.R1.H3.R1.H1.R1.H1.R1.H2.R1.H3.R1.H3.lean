import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s32300 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112162266251269) (lf 90117) (lf 90117)) (node (lf 15906250917) (lf 15302295652) (lf 15906250917) (lf 15906250917)) (node (lf 62127843434573) (lf 1022425979681292348) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443547829) (lf 891809487940616224) (lf 16443547829) (lf 16443547829))) (node (node (lf 11476770955) (lf 11677319196) (lf 11476770955) (lf 11476770955)) (node (lf 1098981675319459988) (lf 13825163342) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1549291054346960968) (lf 990876589812301836) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3260675) (lf 1153025969352065062) (lf 3260675) (lf 3260675))) (node (node (lf 10182981046450943836164) (lf 102266662273082) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1441185969645944864) (lf 138553766936676) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 134705812644037) (lf 6936768483318561112078) (lf 134705812644037) (lf 134705812644037)) (node (lf 3440955) (lf 936856480941473860) (lf 3440955) (lf 3440955))) (node (node (lf 1335331) (lf 7896134300734210031662) (lf 1335331) (lf 1335331)) (node (lf 8560262142083443769540) (lf 1022424877619511318) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941733) (lf 140752253517844) (lf 1941733) (lf 1941733)) (lf 3457387))) (node (node (node (lf 1204363) (lf 963883575726948357) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 102262098264122) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573265) (lf 140752723673156) (lf 123709085573265) (lf 123709085573265)) (node (lf 1007675) (lf 120959030247456) (lf 1007675) (lf 1007675))) (node (node (lf 1171471) (lf 112156226453532) (lf 1171471) (lf 1171471)) (node (lf 105016045559979) (lf 737364) (lf 105016045559979) (lf 105016045559979)) (node (lf 138553499295948) (lf 7674638245168773726220) (lf 138553499295948) (lf 138553499295948)) (node (lf 3244301) (lf 8560136023695180660784) (lf 3244301) (lf 3244301))) (node (node (lf 963853893275631750) (lf 117658348077140) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 97926681115943860034904068) (lf 1022420478901846028) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108608413863) (lf 972855591146553358) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227975) (lf 1153040265822011472) (lf 3227975) (lf 3227975))) (node (node (lf 125905424130211) (lf 123156980039726) (lf 125905424130211) (lf 125905424130211)) (node (lf 12249124497688531386380) (lf 1022435873004388378) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911055) (lf 990895282181341206) (lf 16040911055) (lf 16040911055)) (lf 3449251))) (node (node (node (lf 188423) (lf 737285) (lf 188423) (lf 188423)) (node (lf 131404458746023) (lf 1144016568390123578) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430134419) (lf 15235514462) (lf 14430134419) (lf 14430134419)) (node (lf 139104664395965) (lf 1044949469739221024) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214731791) (lf 688156) (lf 2214731791) (lf 2214731791)) (node (lf 139100906021045) (lf 1144031961552732246) (lf 139100906021045) (lf 139100906021045)) (node (lf 12913153249393756520526) (lf 990900779068473356) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3211543) (lf 120958090985520) (lf 3211543) (lf 3211543))) (node (node (lf 837756402512576650) (lf 138549069316186) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 118211393167559) (lf 1022408384407977998) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108407095464) (lf 855765297221861396) (lf 128108407095464) (lf 128108407095464)) (lf 3424599)) (node (node (lf 1035920284480454790) (lf 963882482523619404) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306960629901) (lf 16846127136) (lf 130306960629901) (lf 130306960629901)) (node (lf 958563) (lf 1044919782924877850) (lf 958563) (lf 958563)) (lf 3539327))) (node (node (node (lf 1253509) (lf 16912523388) (lf 1253509) (lf 1253509)) (node (lf 12550840499) (lf 9298185946023162839116) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 6936642381429482881036) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445881521099734106302) (lf 1153025969217847332) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1204243) (lf 1135032458745249820) (lf 1204243) (lf 1204243)) (node (lf 140200551866543) (lf 1144039658134208602) (lf 140200551866543) (lf 140200551866543)) (node (lf 140752589652176) (lf 8559955861018387841038) (lf 140752589652176) (lf 140752589652176)) (node (lf 3195173) (lf 140752253845564) (lf 3195173) (lf 3195173))) (node (node (lf 10478020867438799962132) (lf 837768498414829614) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 5436416069) (lf 1022413882368851988) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 846758100114833428) (lf 1958091) (lf 1958091)) (lf 3408225)) (node (node (lf 1433771) (lf 138550545711188) (lf 1433771) (lf 1433771)) (node (lf 100949364644899552838074382) (lf 1022425978204897318) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023651) (lf 936833391197290522) (lf 2023651) (lf 2023651)) (lf 1105948)))) (node (node (node (node (lf 548871) (lf 117659824472069) (lf 548871) (lf 548871)) (node (lf 12684927117) (lf 139650057355376) (lf 12684927117) (lf 12684927117)) (node (lf 62127843434513) (lf 138003474776124) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523800663) (lf 1044931877552914464) (lf 8523800663) (lf 8523800663))) (node (node (lf 13624270987) (lf 123157382692892) (lf 13624270987) (lf 13624270987)) (node (lf 4228276263) (lf 125358150811726) (lf 4228276263) (lf 4228276263)) (node (lf 1008925627905540248) (lf 846753699786391564) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3482023) (lf 1153035864956862502) (lf 3482023) (lf 3482023))) (node (node (lf 83572884127876) (lf 102265185271866) (lf 83572884127876) (lf 83572884127876)) (node (lf 13624713411) (lf 139653412798566) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 1153018271159943182) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3350935) (lf 1044956072983199812) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 9298086850338686091310) (lf 11476967587) (lf 11476967587)) (node (lf 6107553867) (lf 124809334931478) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 990876590483390486) (lf 1957999) (lf 1957999)) (lf 3408241))) (node (node (node (lf 1597587) (lf 6040485893) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122137102) (lf 963872582355566650) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8265082710607389065360) (lf 124807858077766) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2072701) (lf 936856480001851424) (lf 2072701) (lf 2072701))) (node (node (lf 9961593105863934074886) (lf 1144026463994478620) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 105015911276699) (lf 125351842578516) (lf 105015911276699) (lf 105015911276699)) (node (lf 16913244364) (lf 7674692288364302270476) (lf 16913244364) (lf 16913244364)) (node (lf 3162383) (lf 990896383437815856) (lf 3162383) (lf 3162383))) (node (node (lf 14563877013) (lf 139648580960340) (lf 14563877013) (lf 14563877013)) (node (lf 1026930679425286276) (lf 1022431474018287628) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 1153049057485979662) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375437) (lf 140751447769168) (lf 3375437) (lf 3375437))) (node (node (lf 15369412773) (lf 126455514972206) (lf 15369412773) (lf 15369412773)) (node (lf 114912724082829) (lf 1044959918455324698) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040714415) (lf 990906277297782806) (lf 16040714415) (lf 16040714415)) (lf 3391869))) (node (node (node (lf 1237127) (lf 15033475168) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651726) (lf 113263388508236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308436063486623764) (lf 17181925596) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9445872513899808129212) (lf 1044953867785797664) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3288473613) (lf 14362001436) (lf 3288473613) (lf 3288473613)) (node (lf 1564735) (lf 9371972927815693402198) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 990910674673270796) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162395) (lf 1153049059767681072) (lf 3162395) (lf 3162395))) (node (node (lf 102264984453258) (lf 1135030262003892320) (lf 102264984453258) (lf 102264984453258)) (node (lf 127008023044291) (lf 1022425976594284558) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 120956211429396) (lf 892971) (lf 892971)) (lf 3277145)) (node (node (lf 11879653543) (lf 113261777944654) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132620) (lf 17181925408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 6936768489915630878746) (lf 974931) (lf 974931)) (lf 12080685084))) (node (node (node (lf 1384593) (lf 1144052852743716988) (lf 1384593) (lf 1384593)) (node (lf 12550824083) (lf 1135019264605814860) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270019068102) (lf 7969660049559096819724) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141304359002337) (lf 140748494979108) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10134659219) (lf 917532) (lf 10134659219) (lf 10134659219)) (node (lf 139650796044462) (lf 139646433362010) (lf 139650796044462) (lf 139650796044462)) (node (lf 827491) (lf 1153003977508569102) (lf 827491) (lf 827491)) (node (lf 3326245) (lf 7969930293024530235454) (lf 3326245) (lf 3326245))) (node (node (lf 105014032031895) (lf 98967724179502) (lf 105014032031895) (lf 105014032031895)) (node (lf 7047094345) (lf 1022431474555158548) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 990896381558767636) (lf 2056395) (lf 2056395)) (lf 3375461)) (node (node (lf 11745452195) (lf 1035945574119817302) (lf 11745452195) (lf 11745452195)) (node (lf 114912858267791) (lf 1044959919260631078) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056403) (lf 140752253567002) (lf 2056403) (lf 2056403)) (lf 1294341)))) (node (node (node (node (lf 548899) (lf 1474693) (lf 548899) (lf 548899)) (node (lf 846773498378748044) (lf 918836586081779770) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 62128917192777) (lf 1022424880303865918) (lf 62128917192777) (lf 62128917192777)) (node (lf 974935) (lf 891816085010481184) (lf 974935) (lf 974935))) (node (node (lf 1155085) (lf 1474588) (lf 1155085) (lf 1155085)) (node (lf 34638710399003) (lf 1135020364117442638) (lf 34638710399003) (lf 34638710399003)) (node (lf 123159866572952) (lf 120955674558476) (lf 123159866572952) (lf 123159866572952)) (node (lf 3178761) (lf 140748629196838) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 1035940075085283404) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 1022395190134030348) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 7305793436785970806798) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522881) (lf 8560226107782356140102) (lf 3522881) (lf 3522881))) (node (node (lf 12013887651) (lf 95665028497454) (lf 12013887651) (lf 12013887651)) (node (lf 13758980235) (lf 124804904779802) (lf 13758980235) (lf 13758980235)) (node (lf 7584210991) (lf 120956345647126) (lf 7584210991) (lf 7584210991)) (lf 3506545))) (node (node (node (lf 172037) (lf 688133) (lf 172037) (lf 172037)) (node (lf 105015240155303) (lf 102262098313274) (lf 105015240155303) (lf 105015240155303)) (node (lf 1008921229187940496) (lf 124809335406672) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1711436586065690684) (lf 936857579513495584) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 113810124955787) (lf 1008919572671741980) (lf 113810124955787) (lf 113810124955787)) (node (lf 9224218816401005428890) (lf 917588) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701915) (lf 8560136003903971360780) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 990899681972748336) (lf 3326223) (lf 3326223))) (node (node (lf 50029725442067) (lf 1035945572643422294) (lf 50029725442067) (lf 50029725442067)) (node (lf 47834058006599) (lf 124803965763596) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243941) (lf 693635708623208468) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457359) (lf 1153049062452035672) (lf 3457359) (lf 3457359))) (node (node (lf 6912598055) (lf 139649654702126) (lf 6912598055) (lf 6912598055)) (node (lf 121510062301381) (lf 124806381305888) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454063665) (lf 140747555454998) (lf 62129454063665) (lf 62129454063665)) (lf 3506557))) (node (node (node (lf 598023) (lf 15301640197) (lf 598023) (lf 598023)) (node (lf 7583703087) (lf 1144026463994544204) (lf 7583703087) (lf 7583703087)) (node (lf 52232775720983) (lf 140754334580840) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902529086) (lf 17181671456) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5436219409) (lf 7516930076) (lf 5436219409) (lf 5436219409)) (node (lf 516143) (lf 1144031961552912470) (lf 516143) (lf 516143)) (node (lf 1585320401457315872) (lf 1044956069225103372) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440925) (lf 1153030368875036732) (lf 3440925) (lf 3440925))) (node (node (lf 33537319477275) (lf 126454441312358) (lf 33537319477275) (lf 33537319477275)) (node (lf 8486466154191170060422) (lf 1044959917650018318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 7231862348601457147924) (lf 614443) (lf 614443)) (lf 3440987)) (node (node (lf 15637815465) (lf 13825900622) (lf 15637815465) (lf 15637815465)) (node (lf 44535523139599) (lf 1022424878559035428) (lf 44535523139599) (lf 44535523139599)) (node (lf 679987) (lf 7674692296060883664922) (lf 679987) (lf 679987)) (lf 112155286536199))) (node (node (node (lf 1646761) (lf 113260301500444) (lf 1646761) (lf 1646761)) (node (lf 99517816152213) (lf 1144027563506171982) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270018969750) (lf 1153002877862707212) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304291885280) (lf 8560081975002093977638) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 10403111059) (lf 98967724736558) (lf 10403111059) (lf 10403111059)) (node (lf 516157) (lf 125359358771296) (lf 516157) (lf 516157)) (node (lf 1859779) (lf 936826793187606542) (lf 1859779) (lf 1859779)) (node (lf 3359023) (lf 140752253861950) (lf 3359023) (lf 3359023))) (node (node (lf 87421510402190) (lf 7896044228741662457902) (lf 87421510402190) (lf 87421510402190)) (node (lf 14564270279) (lf 1044959918052671508) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 891794096388620308) (lf 7584194661) (lf 7584194661)) (lf 3408231)) (node (node (lf 11879669925) (lf 1144031965176905814) (lf 11879669925) (lf 11879669925)) (node (lf 1071971074416656582) (lf 1022424879364341808) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1728691) (lf 140748494503968) (lf 1728691) (lf 1728691)) (lf 98967724531758)))) (node (node (node (node (lf 1335429) (lf 12483338298) (lf 1335429) (lf 1335429)) (node (lf 1062952877562298508) (lf 927843785336537146) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 101553901350691461298454544) (lf 1022435875822960708) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 139654554501334) (lf 103360401735712) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 9887797112474236461060) (lf 12482723868) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 94905178124558541550600218) (lf 117653784674388) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696389844702937114) (lf 990882087370522636) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293449) (lf 7674692308155511570480) (lf 3293449) (lf 3293449))) (node (node (lf 118208171548823) (lf 1008919576832639054) (lf 118208171548823) (lf 118208171548823)) (node (lf 55531042086981) (lf 124803965255692) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 990900779202691086) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260741) (lf 140752253927494) (lf 3260741) (lf 3260741))) (node (node (lf 1315106069256880132) (lf 9298122879135705120814) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1679437) (lf 1022421579353014298) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 990883187553255446) (lf 8523735119) (lf 8523735119)) (lf 3473779))) (node (node (node (lf 1220741) (lf 14362001413) (lf 1220741) (lf 1220741)) (node (lf 131403519221903) (lf 8486529196882861523002) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 124809335472216) (lf 6107619411) (lf 6107619411)) (node (lf 141304224653533) (lf 140750776483872) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7600842263877932630150) (lf 117653516222492) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8389107771) (lf 1026938369496268886) (lf 8389107771) (lf 8389107771)) (node (lf 52232909938767) (lf 7674728317161321299980) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277077) (lf 990906279042613296) (lf 3277077) (lf 3277077))) (node (node (lf 10404224881745549475850) (lf 123155906297946) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 98531217785703672605851654) (lf 1022398488803180558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542600) (lf 990876590349172756) (lf 128108541542600) (lf 128108541542600)) (node (lf 3342673) (lf 140753058463838) (lf 3342673) (lf 3342673))) (node (node (lf 127005338443943) (lf 102266661896250) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510062301325) (lf 124807857881120) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312605488510795824) (lf 936833390257373210) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3408255))) (node (node (node (lf 1253511) (lf 15435874309) (lf 1253511) (lf 1253511)) (node (lf 97318457376912) (lf 1144026463994593356) (lf 97318457376912) (lf 97318457376912)) (node (lf 103367511432038389123694614) (lf 7969633027961332547596) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304358953199) (lf 7010555471708161441828) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11879456909) (lf 123152819290140) (lf 11879456909) (lf 11879456909)) (node (lf 8523341883) (lf 1026943867054456922) (lf 8523341883) (lf 8523341883)) (node (lf 141302345474257) (lf 7674512145478718750734) (lf 141302345474257) (lf 141302345474257)) (node (lf 3244321) (lf 972880879913992252) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 138549069316208) (lf 18143888187405) (lf 18143888187405)) (node (lf 4899528773) (lf 1022401787740766228) (lf 4899528773) (lf 4899528773)) (node (lf 2056429) (lf 1153018271562596372) (lf 2056429) (lf 2056429)) (lf 3244383)) (node (node (lf 3959808043) (lf 12080332884) (lf 3959808043) (lf 3959808043)) (node (lf 43435743043599) (lf 124805576376356) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007267) (lf 990896381961420826) (lf 2007267) (lf 2007267)) (lf 123151744991237))) (node (node (node (lf 1812045835) (lf 123155906297884) (lf 1812045835) (lf 1812045835)) (node (lf 1098981675319574692) (lf 117661569302606) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332287348809) (lf 693631310576697356) (lf 53332287348809) (lf 53332287348809)) (node (lf 3187075) (lf 1153024869840420902) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 95668115505198) (lf 14161240211) (lf 14161240211)) (node (lf 499761) (lf 138553498501216) (lf 499761) (lf 499761)) (node (lf 107598678076773038304280644) (lf 140747018076174) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522863) (lf 990900782826569796) (lf 3522863) (lf 3522863))) (node (node (lf 2214830097) (lf 7896125293534955274286) (lf 2214830097) (lf 2214830097)) (node (lf 15638012101) (lf 124804636344342) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 1153035863748902932) (lf 7315693645) (lf 7315693645)) (lf 3309929)) (node (node (lf 11476967565) (lf 139650057355354) (lf 11476967565) (lf 11476967565)) (node (lf 1071971074416623758) (lf 1044959919931719728) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389566549) (lf 1044926379994693664) (lf 8389566549) (lf 8389566549)) (lf 95666437832750))))) (node (node (node (node (node (lf 548869) (lf 112162266251271) (lf 548869) (lf 548869)) (node (lf 12685025421) (lf 15436513382) (lf 12685025421) (lf 12685025421)) (node (lf 53331750412361) (lf 1022431477239513148) (lf 53331750412361) (lf 53331750412361)) (node (lf 138554908639412) (lf 936845484885409824) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 13624254603) (lf 102266661453852) (lf 13624254603) (lf 13624254603)) (node (lf 516135) (lf 1135020364117262414) (lf 516135) (lf 516135)) (node (lf 123709622509769) (lf 8559982881516640485388) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326211) (lf 990899681301659686) (lf 3326211) (lf 3326211))) (node (node (lf 1243039678052057092) (lf 12080889946) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1597507) (lf 139653278580836) (lf 1597507) (lf 1597507)) (node (lf 134705812644005) (lf 7010555459613533536270) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473723) (lf 8560226106682844512324) (lf 3473723) (lf 3473723))) (node (node (lf 2617548835) (lf 927837186790375470) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1022425977131155478) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 140747421237268) (lf 16980484301) (lf 16980484301)) (lf 3539307))) (node (node (node (lf 1335435) (lf 13825064965) (lf 1335435) (lf 1335435)) (node (lf 91276186993368266130636814) (lf 12482936890) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123709085556937) (lf 1022431477910601798) (lf 123709085556937) (lf 123709085556937)) (node (lf 2072827) (lf 104459913379872) (lf 2072827) (lf 2072827))) (node (node (lf 9961448974183116652550) (lf 1008918473160097820) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105016045559963) (lf 138546787336276) (lf 105016045559963) (lf 105016045559963)) (node (lf 15034196172) (lf 990888684440387596) (lf 15034196172) (lf 15034196172)) (node (lf 3260685) (lf 1153024870511509552) (lf 3260685) (lf 3260685))) (node (node (lf 963857191877664902) (lf 10603937876) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 125907840311491) (lf 1022421578413490188) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 1153040261392826382) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260743) (lf 120960238469200) (lf 3260743) (lf 3260743))) (node (node (lf 12148056227) (lf 8486529190285791756334) (lf 12148056227) (lf 12148056227)) (node (lf 12249124496039062568972) (lf 124809334964250) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911023) (lf 1153024868766679062) (lf 16040911023) (lf 16040911023)) (lf 3187075))) (node (node (node (lf 319495) (lf 139646433181701) (lf 319495) (lf 319495)) (node (lf 131404458745999) (lf 138550948364346) (lf 131404458745999) (lf 131404458745999)) (node (lf 117661905731730) (lf 127558584336488) (lf 117661905731730) (lf 117661905731730)) (node (lf 139104127525053) (lf 140751447654432) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3288473615) (lf 138546787287068) (lf 3288473615) (lf 3288473615)) (node (lf 16980091067) (lf 123159664394326) (lf 16980091067) (lf 16980091067)) (node (lf 12913288357932668993614) (lf 1153030365653811212) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3227927) (lf 1044956071641022512) (lf 3227927) (lf 3227927))) (node (node (lf 86871821664394) (lf 139648580960346) (lf 86871821664394) (lf 86871821664394)) (node (lf 127008023060679) (lf 1022413881966198798) (lf 127008023060679) (lf 127008023060679)) (node (lf 909421) (lf 882786895388737556) (lf 909421) (lf 909421)) (lf 3178841)) (node (node (lf 1035923583082487942) (lf 1008918478797406284) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8707854109071898132676) (lf 15234482208) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958547) (lf 140747823382554) (lf 958547) (lf 958547)) (lf 10603429895))) (node (node (node (lf 1384581) (lf 17046683653) (lf 1384581) (lf 1384581)) (node (lf 12148170915) (lf 1035940071998275660) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415255) (lf 7010429357724455305228) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153061709118619838) (lf 1153029267752779812) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1543675923) (lf 1144039658134208540) (lf 1543675923) (lf 1543675923)) (node (lf 140200551866527) (lf 15435874394) (lf 140200551866527) (lf 140200551866527)) (node (lf 140752589619408) (lf 1153002877996924942) (lf 140752589619408) (lf 140752589619408)) (node (lf 3227941) (lf 140750105591868) (lf 3227941) (lf 3227941))) (node (node (lf 10478020867438799962124) (lf 918833291707645998) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5973286981) (lf 1022420479438716948) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 8560136008302017871892) (lf 1958059) (lf 1958059)) (lf 3473761)) (node (node (lf 1400995) (lf 139650057355348) (lf 1400995) (lf 1400995)) (node (lf 114912858300615) (lf 1022435873809694758) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023635) (lf 1153035864151556122) (lf 2023635) (lf 2023635)) (lf 139646432673797)))) (node (node (node (node (lf 155659) (lf 117659824472071) (lf 155659) (lf 155659)) (node (lf 15906349221) (lf 16912908412) (lf 15906349221) (lf 15906349221)) (node (lf 62127843418185) (lf 1044959920737026108) (lf 62127843418185) (lf 62127843418185)) (node (lf 1040503) (lf 140749299908640) (lf 1040503) (lf 1040503))) (node (node (lf 11476885643) (lf 125356405981212) (lf 11476885643) (lf 11476885643)) (node (lf 4228177943) (lf 126457662455886) (lf 4228177943) (lf 4228177943)) (node (lf 123159866687640) (lf 855760899175350284) (lf 123159866687640) (lf 123159866687640)) (node (lf 3514795) (lf 1153040263003439142) (lf 3514795) (lf 3514795))) (node (node (lf 810731505810817156) (lf 12483543098) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 14161584323) (lf 16912449648) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 990895281644470286) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375425) (lf 140752253911108) (lf 3375425) (lf 3375425))) (node (node (lf 12013838499) (lf 9371873826633658515502) (lf 12013838499) (lf 12013838499)) (node (lf 6107521091) (lf 124804636852246) (lf 6107521091) (lf 6107521091)) (node (lf 7584211047) (lf 747680004065984534) (lf 7584211047) (lf 7584211047)) (lf 3441009))) (node (node (node (lf 1597603) (lf 6040485895) (lf 1597603) (lf 1597603)) (node (lf 91277957943849737030778894) (lf 117660227125306) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 941365585509941392) (lf 1044959921408114758) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1711436586065756268) (lf 120959432949792) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 113810124972175) (lf 113255335444508) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015911211163) (lf 15301640276) (lf 105015911211163) (lf 105015911211163)) (node (lf 138553499295948) (lf 7969840193544191967244) (lf 138553499295948) (lf 138553499295948)) (node (lf 3211535) (lf 855780692532379696) (lf 3211535) (lf 3211535))) (node (node (lf 118757524684948) (lf 117658348109910) (lf 118757524684948) (lf 118757524684948)) (node (lf 1026932878448541828) (lf 1022435872064864268) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076843046387410583718) (lf 675621310113693716) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457357) (lf 1153049061915164752) (lf 3457357) (lf 3457357))) (node (node (lf 8412526037914533249156) (lf 9298194936729743179822) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121509793849541) (lf 140754333941786) (lf 121509793849541) (lf 121509793849541)) (node (lf 1144045712428351662) (lf 1153035863883120662) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3416479))) (node (node (node (lf 1368199) (lf 15033171975) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715618958) (lf 9371873843126332932172) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308434414017740820) (lf 127558583386206) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9335178535360133824700) (lf 140751984590880) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5435957261) (lf 1144031961552699420) (lf 5435957261) (lf 5435957261)) (node (lf 516155) (lf 126458199326806) (lf 516155) (lf 516155)) (node (lf 53332689952801) (lf 972854491634925580) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244315) (lf 7674701321951836094524) (lf 3244315) (lf 3244315))) (node (node (lf 837756402512576650) (lf 1144037461258649696) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 127008023109831) (lf 1022435872199081998) (lf 127008023109831) (lf 127008023109831)) (node (lf 909387) (lf 81370168950804) (lf 909387) (lf 909387)) (lf 3342681)) (node (node (lf 15637749927) (lf 963883582035247182) (lf 15637749927) (lf 15637749927)) (node (lf 8707854107422429315212) (lf 1022408385884373028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 990888685379911706) (lf 974899) (lf 974899)) (lf 12080701468))) (node (node (node (lf 1646737) (lf 12080889884) (lf 1646737) (lf 1646737)) (node (lf 837768498751226002) (lf 138552156323916) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 972895731106496662) (lf 990873291277369356) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304291885280) (lf 6936768496512700645414) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 10403094675) (lf 16912449564) (lf 10403094675) (lf 10403094675)) (node (lf 139650796044446) (lf 16912449626) (lf 139650796044446) (lf 139650796044446)) (node (lf 843875) (lf 792711602964267022) (lf 843875) (lf 843875)) (node (lf 3162407) (lf 990906279982137406) (lf 3162407) (lf 3162407))) (node (node (lf 105014032031887) (lf 98967724359726) (lf 105014032031887) (lf 105014032031887)) (node (lf 7047159881) (lf 1022435872601735188) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 1153025968144105492) (lf 1663147) (lf 1663147)) (lf 3457381)) (node (node (lf 12550791339) (lf 117659824685142) (lf 12550791339) (lf 12550791339)) (node (lf 131405666967695) (lf 140752723427366) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056371) (lf 140747823890458) (lf 2056371) (lf 2056371)) (lf 1294469)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1474567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877965000868) (lf 112162668904506) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 62128917192721) (lf 124809335259198) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114783975) (lf 936852081955274784) (lf 17114783975) (lf 17114783975))) (node (node (lf 9887580933094851559428) (lf 138550545711132) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33539064422427) (lf 138552290541646) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232909840411) (lf 76972122439692) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 7010609521500759752752) (lf 3211529) (lf 3211529))) (node (node (lf 1252047976952643590) (lf 13691502668) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 8338874188302428700867) (lf 1022398488668962828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 7674728318260832927758) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 1153035867104346182) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 11677630510) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893198019) (lf 1022407285701640218) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 1044917583901622294) (lf 8523735143) (lf 8523735143)) (lf 3359091))) (node (node (node (lf 303109) (lf 1089620) (lf 303109) (lf 303109)) (node (lf 97318524477583) (lf 12482986042) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 124808529166416) (lf 1728595) (lf 1728595)) (node (lf 14020088513050675347516) (lf 120959567183904) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 113811198828687) (lf 113257214492700) (lf 113811198828687) (lf 113811198828687)) (node (lf 9224227823600260169882) (lf 139646433362004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690001999) (lf 1153024868095590412) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178773) (lf 1153029268558086192) (lf 3178773) (lf 3178773))) (node (node (lf 50029725442059) (lf 117658348290134) (lf 50029725442059) (lf 50029725442059)) (node (lf 47834057990211) (lf 1044959917515800588) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129454243913) (lf 6493947549655459119124) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490127) (lf 127558113624158) (lf 3490127) (lf 3490127))) (node (node (lf 10847144907794593103878) (lf 102266661666874) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323589) (lf 124807186710560) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510992464) (lf 1153049058022850582) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539325))) (node (node (node (lf 598033) (lf 15301910628) (lf 598033) (lf 598033)) (node (lf 7583703057) (lf 117661435084876) (lf 7583703057) (lf 7583703057)) (node (lf 48934106488855) (lf 639588115048153100) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902398014) (lf 17180639264) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 9731956877) (lf 737308) (lf 9731956877) (lf 9731956877)) (node (lf 1040447) (lf 138552827412566) (lf 1040447) (lf 1040447)) (node (lf 1585320401457250336) (lf 140752253452300) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490077) (lf 7969930291925018607676) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 15436333158) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489772093574) (lf 140752723230734) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 109412288176133264657432618) (lf 990882087907393556) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473755)) (node (node (lf 1044931881915957412) (lf 1135020367875637326) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 52232238784583) (lf 1022425978070679588) (lf 52232238784583) (lf 52232238784583)) (node (lf 111830139851395718072385586) (lf 7969840201240773361690) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 113254932381701))) (node (node (node (lf 7379454317793767374980) (lf 10603888668) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915996881045) (lf 963883575995449422) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108003719927611542) (lf 675616912067182604) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249059040) (lf 1153018272770555942) (lf 17249059040) (lf 17249059040))) (node (node (lf 12013723795) (lf 837765198806204462) (lf 12013723795) (lf 12013723795)) (node (lf 516145) (lf 1035951067114553440) (lf 516145) (lf 516145)) (node (lf 1859747) (lf 972855590743441422) (lf 1859747) (lf 1859747)) (node (lf 3408175) (lf 140750239809598) (lf 3408175) (lf 3408175))) (node (node (lf 104464276209814) (lf 837765194242801710) (lf 104464276209814) (lf 104464276209814)) (node (lf 15638012103) (lf 140752723279892) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 1153030366190682132) (lf 8389533805) (lf 8389533805)) (lf 3424615)) (node (node (lf 12685025451) (lf 123157382692954) (lf 12685025451) (lf 12685025451)) (node (lf 936862535504150670) (lf 1022431476434206768) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9224480056518695862450) (lf 891803990382395424) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 837765197128482862)))) (node (node (node (node (lf 1138823) (lf 12482723847) (lf 1138823) (lf 1138823)) (node (lf 1062952877964951692) (lf 113262180548666) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 101553901350691461164236816) (lf 124809335308356) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1024123) (lf 1044938474622779424) (lf 1024123) (lf 1024123))) (node (node (lf 13758472331) (lf 1144016568389681180) (lf 13758472331) (lf 13758472331)) (node (lf 94905178115550791936065562) (lf 14362001492) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696388194831515674) (lf 990883186882166796) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326217) (lf 7969840213335401267248) (lf 3326217) (lf 3326217))) (node (node (lf 118208171532435) (lf 113260301779022) (lf 118208171532435) (lf 118208171532435)) (node (lf 97926090784102505085681668) (lf 1022407284762116108) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563297027211302) (lf 1153030365788028942) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342661) (lf 140750776680518) (lf 3342661) (lf 3342661))) (node (node (lf 1315106069256880132) (lf 11677679662) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535388872717) (lf 1022424877887946778) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 6936768487716607623190) (lf 8523735087) (lf 8523735087)) (lf 3506547))) (node (node (node (lf 1351813) (lf 14362386518) (lf 1351813) (lf 1351813)) (node (lf 105015105904807) (lf 125356808634426) (lf 105015105904807) (lf 105015105904807)) (node (lf 6107586627) (lf 124809066037336) (lf 6107586627) (lf 6107586627)) (node (lf 141304224653501) (lf 972891874627551264) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7600842271574581174406) (lf 123151745450012) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 68723570860061) (lf 117655261102166) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364451415) (lf 990899679556829196) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293461) (lf 8560226095687728234544) (lf 3293461) (lf 3293461))) (node (node (lf 10404368996933625331722) (lf 125354929586266) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 98531217821732469624815622) (lf 1022401787338113038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542568) (lf 1153006176934510612) (lf 128108541542568) (lf 128108541542568)) (lf 3375445)) (node (node (lf 127005338427555) (lf 12483723322) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323533) (lf 124808529051680) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488242360368) (lf 972862187813208090) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3441023))) (node (node (node (lf 1384583) (lf 1135033558861054054) (lf 1384583) (lf 1384583)) (node (lf 1466419) (lf 123158993305676) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 5682263784414951669772) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304358953151) (lf 990888686051000356) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14026940557) (lf 15033171996) (lf 14026940557) (lf 14026940557)) (node (lf 69823216705583) (lf 15033172058) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345441489) (lf 7969660050658608447502) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277089) (lf 1153040264479834172) (lf 3277089) (lf 3277089))) (node (node (lf 33537319477269) (lf 16912728188) (lf 33537319477269) (lf 33537319477269)) (node (lf 5436416071) (lf 124804502126612) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 7010609506107596963860) (lf 1941707) (lf 1941707)) (lf 3318163)) (node (node (lf 3154468875) (lf 126455917625428) (lf 3154468875) (lf 3154468875)) (node (lf 52232104501263) (lf 1044959919126413348) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007251) (lf 1153025968546758682) (lf 2007251) (lf 2007251)) (lf 123151744991239))) (node (node (node (lf 1812062219) (lf 126454441230364) (lf 1812062219) (lf 1812062219)) (node (lf 1098981675319574676) (lf 9298122896727891165262) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12691792317210438565960) (lf 6936669403027247153164) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195139) (lf 7674701309857208188966) (lf 3195139) (lf 3195139))) (node (node (lf 7748434236364146507923) (lf 1035923582410866734) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499745) (lf 139653010145376) (lf 499745) (lf 499745)) (node (lf 107598678076773038304280612) (lf 1153011674090078222) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424567) (lf 891820484667686980) (lf 3424567) (lf 3424567))) (node (node (lf 6509830173) (lf 918829987535618094) (lf 6509830173) (lf 6509830173)) (node (lf 14564335817) (lf 1022407285433204758) (lf 14564335817) (lf 14564335817)) (node (lf 8389501005) (lf 972858889681436692) (lf 8389501005) (lf 8389501005)) (lf 3342697)) (node (node (lf 12684976269) (lf 15033860192) (lf 12684976269) (lf 12684976269)) (node (lf 1071970524325265550) (lf 140752723509296) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852564565) (lf 140748628738080) (lf 7852564565) (lf 7852564565)) (lf 1026916381478387758))))) (node (node (node (node (node (lf 90119) (lf 12080283653) (lf 90119) (lf 90119)) (node (lf 15906349233) (lf 1144040761269928038) (lf 15906349233) (lf 15906349233)) (node (lf 62127843434569) (lf 1022435875286089788) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 120958090608672) (lf 2023543) (lf 2023543))) (node (node (lf 10403045515) (lf 112162266251292) (lf 10403045515) (lf 10403045515)) (node (lf 516119) (lf 1144027563506221134) (lf 516119) (lf 516119)) (node (lf 123709622509721) (lf 1153006176397639692) (lf 123709622509721) (lf 123709622509721)) (node (lf 3416479) (lf 8560181054193896308774) (lf 3416479) (lf 3416479))) (node (node (lf 1243039678521843716) (lf 1474718) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 4765294659) (lf 15435956326) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 7674638246268285353998) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506491) (lf 1153035866970128452) (lf 3506491) (lf 3506491))) (node (node (lf 2885984291) (lf 927837188266770478) (lf 2885984291) (lf 2885984291)) (node (lf 5302231115) (lf 1022431474689376278) (lf 5302231115) (lf 5302231115)) (node (lf 2072813) (lf 1153049057888632852) (lf 2072813) (lf 2072813)) (lf 3285391))) (node (node (node (lf 1597579) (lf 13825515598) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122169894) (lf 1144016568389894202) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085556881) (lf 1022435875957178438) (lf 123709085556881) (lf 123709085556881)) (node (lf 2089211) (lf 1044939574134423584) (lf 2089211) (lf 2089211))) (node (node (lf 9961593089371192508422) (lf 13690830876) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103916399648923) (lf 139646433181780) (lf 103916399648923) (lf 103916399648923)) (node (lf 16913268957) (lf 1153018271025725452) (lf 16913268957) (lf 16913268957)) (node (lf 3293453) (lf 7305766433879904206896) (lf 3293453) (lf 3293453))) (node (node (lf 10268893333) (lf 10604118100) (lf 10268893333) (lf 10268893333)) (node (lf 918844288368394372) (lf 1022424876948422668) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805189808295) (lf 140752253468686) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293511) (lf 1044956073788506192) (lf 3293511) (lf 3293511))) (node (node (lf 15369281699) (lf 125356003328046) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082885) (lf 138003474497562) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718415) (lf 8560181045397803286550) (lf 17114718415) (lf 17114718415)) (lf 3219847))) (node (node (node (lf 581639) (lf 139646433181703) (lf 581639) (lf 581639)) (node (lf 8781505959783715651750) (lf 139650460008506) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 17181671523) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445872513900345131228) (lf 120960775290912) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5435957263) (lf 139646433132572) (lf 5435957263) (lf 5435957263)) (node (lf 16980091061) (lf 8486529212276024311894) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 990906276626694156) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 140752253747248) (lf 3277079) (lf 3277079))) (node (node (lf 102265185853586) (lf 123155906429024) (lf 102265185853586) (lf 102265185853586)) (node (lf 118211393151171) (lf 1022420479036063758) (lf 118211393151171) (lf 118211393151171)) (node (lf 893027) (lf 936830091722489876) (lf 893027) (lf 893027)) (lf 3211609)) (node (node (lf 1035923583015338118) (lf 13691682892) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8117504253868195217548) (lf 127558583386144) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958515) (lf 6936723453919357091866) (lf 958515) (lf 958515)) (lf 10604306460))) (node (node (node (lf 1646725) (lf 17046741118) (lf 1646725) (lf 1646725)) (node (lf 12148170899) (lf 126457528238156) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 7231790286609372577804) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061709118554302) (lf 1153035864822644772) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1812111379) (lf 126451354222620) (lf 1812111379) (lf 1812111379)) (node (lf 140200551768223) (lf 917594) (lf 140200551768223) (lf 140200551768223)) (node (lf 1153045214430691536) (lf 6124994650483552600078) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3260709) (lf 1153049060572987452) (lf 3260709) (lf 3260709))) (node (node (lf 10478020865789331144716) (lf 98967724130350) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7047028805) (lf 1022424877485293588) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 1153024868632461332) (lf 1859787) (lf 1859787)) (lf 3490145)) (node (node (lf 1532075) (lf 117659824504918) (lf 1532075) (lf 1532075)) (node (lf 114912858300559) (lf 124809335062566) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023603) (lf 120956614590490) (lf 2023603) (lf 2023603)) (lf 139646432673799)))) (node (node (node (node (lf 286731) (lf 125356405981191) (lf 286731) (lf 286731)) (node (lf 15906152589) (lf 17047126142) (lf 15906152589) (lf 15906152589)) (node (lf 62128917192781) (lf 140752723607612) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798679) (lf 855787287454646304) (lf 7986798679) (lf 7986798679))) (node (node (lf 13624369291) (lf 126455917625372) (lf 13624369291) (lf 13624369291)) (node (lf 11437512784544167936022) (lf 9298194954321929224270) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 119311374549144) (lf 936825693675978764) (lf 119311374549144) (lf 119311374549144)) (node (lf 3547567) (lf 120957419896870) (lf 3547567) (lf 3547567))) (node (node (lf 98966046916740) (lf 1135009371282964538) (lf 98966046916740) (lf 98966046916740)) (node (lf 13624729795) (lf 17046683760) (lf 13624729795) (lf 13624729795)) (node (lf 8707908163813707907236) (lf 1153024868229808142) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3408193) (lf 1153049061109858372) (lf 3408193) (lf 3408193))) (node (node (lf 11476983971) (lf 963865983540953134) (lf 11476983971) (lf 11476983971)) (node (lf 13893214411) (lf 1044959918186889238) (lf 13893214411) (lf 13893214411)) (node (lf 8523751535) (lf 792716001010778134) (lf 8523751535) (lf 8523751535)) (lf 3457393))) (node (node (node (lf 7158066364012550996100) (lf 125353251864660) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155307) (lf 9298122885732774887482) (lf 105015240155307) (lf 105015240155307)) (node (lf 1008921229322190992) (lf 140752723689542) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 14020088513050675347516) (lf 1044942872669356064) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 113811198713999) (lf 963883575726948380) (lf 113811198713999) (lf 113811198713999)) (node (lf 9224227824150620029098) (lf 1144039658134208596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690034775) (lf 990895281510252556) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 8560145030894435418160) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 1008923974879150166) (lf 1269787) (lf 1269787)) (node (lf 1026932878649892996) (lf 124809334849548) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870067985174806694) (lf 990874391325884436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490125) (lf 140752254074968) (lf 3490125) (lf 3490125))) (node (node (lf 1368103) (lf 11677859886) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 124805575901216) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 1153040261929697302) (lf 62129856913489) (lf 62129856913489)) (lf 3441021))) (node (node (node (lf 1630343) (lf 15033491552) (lf 1630343) (lf 1630343)) (node (lf 8781505959233624260750) (lf 13690896460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 17181728862) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 14764720160) (lf 2089087) (lf 2089087))) (node (node (lf 3288604689) (lf 123151745499164) (lf 3288604689) (lf 3288604689)) (node (lf 4228341807) (lf 14362214486) (lf 4228341807) (lf 4228341807)) (node (lf 53332287299617) (lf 1153040261258608652) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277083) (lf 855787289602146364) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 1035953269224816740) (lf 18143888236565) (lf 18143888236565)) (node (lf 7896134315035445444742) (lf 124809334865934) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 1044916484389994516) (lf 909355) (lf 909355)) (lf 3359067)) (node (node (lf 11879653541) (lf 113261777993806) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898083468) (lf 1022420480512458788) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 1153018271965249562) (lf 811091) (lf 811091)) (lf 102263507337244))) (node (node (node (lf 1384601) (lf 102265185058844) (lf 1384601) (lf 1384601)) (node (lf 103915996995749) (lf 139651667968076) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108004270019068054) (lf 666609716973174796) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17249059068) (lf 7010555472807673069606) (lf 17249059068) (lf 17249059068))) (node (node (lf 12013707411) (lf 17046683676) (lf 12013707411) (lf 12013707411)) (node (lf 1144019321196232862) (lf 17046683738) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876195) (lf 846754799298019342) (lf 1876195) (lf 1876195)) (node (lf 3211559) (lf 1153035866567475262) (lf 3211559) (lf 3211559))) (node (node (lf 105014031999119) (lf 12081020974) (lf 105014031999119) (lf 105014031999119)) (node (lf 13490512069) (lf 124809334915092) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 990899680093700116) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3506533)) (node (node (lf 12550758563) (lf 14362771542) (lf 12550758563) (lf 12550758563)) (node (lf 113813078204559) (lf 1022420481317765168) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859795) (lf 1153049058291286042) (lf 1859795) (lf 1859795)) (lf 1294343)))) (node (node (node (node (lf 1138821) (lf 1474695) (lf 1138821) (lf 1138821)) (node (lf 1062946280492531852) (lf 7896134307331279798330) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 101553310987325458780586000) (lf 1022425980218163268) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783959) (lf 972880879511109664) (lf 17114783959) (lf 17114783959))) (node (node (lf 81000833945388945089052676) (lf 102260219002908) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 94905178124558541550665770) (lf 139651802185806) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696389844703002698) (lf 1044912086343483404) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227913) (lf 7231970450385677025328) (lf 3227913) (lf 3227913))) (node (node (lf 87421443301523) (lf 963883580558852174) (lf 87421443301523) (lf 87421443301523)) (node (lf 1613893) (lf 1022399588180606988) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 882783598598979598) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178821) (lf 972886377472131142) (lf 3178821) (lf 3178821))) (node (node (lf 1351717) (lf 1144009971320127534) (lf 1351717) (lf 1351717)) (node (lf 13893197963) (lf 1022408385213284378) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 140747554947094) (lf 7449927759) (lf 7449927759)) (lf 3391859))) (node (node (node (lf 565253) (lf 688135) (lf 565253) (lf 565253)) (node (lf 105015240155279) (lf 1135009369000984634) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 1044959922079203408) (lf 5839167571) (lf 5839167571)) (node (lf 141304224719069) (lf 108857959956512) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6420178585566483398790) (lf 13825064988) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548349) (lf 16912449620) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 990896381021896716) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195157) (lf 891809489551409200) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 14362591318) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687948871) (lf 140752723214348) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227529) (lf 6936669407425293664276) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244369) (lf 17181671518) (lf 3244369) (lf 3244369))) (node (node (lf 96218610196643) (lf 963872586918969402) (lf 96218610196643) (lf 96218610196643)) (node (lf 114912724033677) (lf 124807320944672) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992432) (lf 792718200034033690) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3359103))) (node (node (node (lf 1188989885118201860) (lf 15301640199) (lf 1188989885118201860) (lf 1188989885118201860)) (node (lf 11879702697) (lf 9371909871923351961676) (lf 11879702697) (lf 11879702697)) (node (lf 52232641372183) (lf 6493893502061884063756) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544365527102) (lf 140753058463776) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11879456911) (lf 138546787336220) (lf 11879456911) (lf 11879456911)) (node (lf 8523341871) (lf 139652339056726) (lf 8523341871) (lf 8523341871)) (node (lf 123709890961617) (lf 140746884366348) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178785) (lf 936852082894962748) (lf 3178785) (lf 3178785))) (node (node (lf 33537051025429) (lf 1144040759793533030) (lf 33537051025429) (lf 33537051025429)) (node (lf 8486466157489704943750) (lf 140754333843470) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958125) (lf 6936768486617095995412) (lf 1958125) (lf 1958125)) (lf 3490139)) (node (node (lf 1400875) (lf 1144027567130394702) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 1022431475628900388) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023669) (lf 990895282449776666) (lf 2023669) (lf 2023669)) (lf 5637373959))) (node (node (node (lf 1138699) (lf 117658348077084) (lf 1138699) (lf 1138699)) (node (lf 134702322458773) (lf 8412679181188222074958) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 990874390789013516) (lf 1777753) (lf 1777753)) (node (lf 17249042656) (lf 7010609516003201613862) (lf 17249042656) (lf 17249042656))) (node (node (lf 14161207443) (lf 918829992099020846) (lf 14161207443) (lf 14161207443)) (node (lf 516129) (lf 126458870415456) (lf 516129) (lf 516129)) (node (lf 1876069) (lf 120955808776206) (lf 1876069) (lf 1876069)) (node (lf 3440943) (lf 1153049060707205182) (lf 3440943) (lf 3440943))) (node (node (lf 104464276209806) (lf 837765195719196718) (lf 104464276209806) (lf 104464276209806)) (node (lf 14027399365) (lf 140754333892628) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 990906277163565076) (lf 7584194637) (lf 7584194637)) (lf 3457383)) (node (node (lf 11879669901) (lf 12080513114) (lf 11879669901) (lf 11879669901)) (node (lf 8781587041621250719886) (lf 124809335144496) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007157) (lf 936839987327189024) (lf 2007157) (lf 2007157)) (lf 918829990421299246)))) (node (node (node (node (lf 1204359) (lf 13690830853) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 9298086856935755857978) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 124807723860036) (lf 123709085573325) (lf 123709085573325)) (node (lf 1040507) (lf 140750105313312) (lf 1040507) (lf 1040507))) (node (node (lf 13758505101) (lf 927853678659469340) (lf 13758505101) (lf 13758505101)) (node (lf 94905178124557991190806554) (lf 126450683035732) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825607806998102042) (lf 6936768482219049484300) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178765) (lf 990895283926171696) (lf 3178765) (lf 3178765))) (node (node (lf 711652314142883974) (lf 13825720398) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 97926681079912863791333380) (lf 1022408384273760268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 990906276760911886) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162439) (lf 1153049061244076102) (lf 3162439) (lf 3162439))) (node (node (lf 160535408844804) (lf 1135002771931217966) (lf 160535408844804) (lf 160535408844804)) (node (lf 12249124497688531386436) (lf 1022425977399590938) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449731119) (lf 990888685111476246) (lf 7449731119) (lf 7449731119)) (lf 3539315))) (node (node (node (lf 1613957) (lf 14362001415) (lf 1613957) (lf 1613957)) (node (lf 105015105904783) (lf 126456320278586) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107586579) (lf 1044959922616074328) (lf 6107586579) (lf 6107586579)) (node (lf 141304224522429) (lf 120960238354464) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1187857) (lf 125351037141020) (lf 1187857) (lf 1187857)) (node (lf 8389107741) (lf 14362034262) (lf 8389107741) (lf 8389107741)) (node (lf 69825364451407) (lf 8560172032700990390284) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326229) (lf 1153035865627951152) (lf 3326229) (lf 3326229))) (node (node (lf 102815008776339) (lf 10604118106) (lf 102815008776339) (lf 102815008776339)) (node (lf 98531217821735768226848774) (lf 124804099473422) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1049465172316979368) (lf 792714901499150356) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424597)) (node (node (lf 783718705347707014) (lf 1135009372759359546) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121509793800333) (lf 124809065988128) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312604388730732592) (lf 120956614082586) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3473791))) (node (node (node (lf 1646727) (lf 138547391594608) (lf 1646727) (lf 1646727)) (node (lf 483379) (lf 1026932872743518284) (lf 483379) (lf 483379)) (node (lf 119311441748119) (lf 666609712812425228) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304358887615) (lf 1153018272636338212) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14027202705) (lf 1144037459110920220) (lf 14027202705) (lf 14027202705)) (node (lf 8523341871) (lf 1035953265466703962) (lf 8523341871) (lf 8523341871)) (node (lf 123709823844560) (lf 990873291411587086) (lf 123709823844560) (lf 123709823844560)) (node (lf 3326241) (lf 120958896291900) (lf 3326241) (lf 3326241))) (node (node (lf 33537319477261) (lf 17046945918) (lf 33537319477261) (lf 33537319477261)) (node (lf 5973286983) (lf 1022407285298987028) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 7674692292762348781588) (lf 1941675) (lf 1941675)) (lf 3342687)) (node (node (lf 3959775267) (lf 12080513108) (lf 3959775267) (lf 3959775267)) (node (lf 100949364644900102929465414) (lf 1022420480646676518) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007219) (lf 990899680496353306) (lf 2007219) (lf 2007219)) (lf 229381))) (node (node (node (lf 9597722763) (lf 1294364) (lf 9597722763) (lf 9597722763)) (node (lf 1098977826827436180) (lf 1026933971449757774) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1549287205854937160) (lf 7674539165976971395084) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3219847) (lf 990896382766727206) (lf 3219847) (lf 3219847))) (node (node (lf 1220629) (lf 95668115734574) (lf 1220629) (lf 1220629)) (node (lf 4094042145) (lf 126459138850916) (lf 4094042145) (lf 4094042145)) (node (lf 107598678076771388835266596) (lf 7305658328797149446158) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359035) (lf 8560181070686570725444) (lf 3359035) (lf 3359035))) (node (node (lf 6509830161) (lf 112161863598126) (lf 6509830161) (lf 6509830161)) (node (lf 15638077641) (lf 1022408384944848918) (lf 15638077641) (lf 15638077641)) (node (lf 16980484325) (lf 120956211937300) (lf 16980484325) (lf 16980484325)) (lf 3359083)) (node (node (lf 12685025445) (lf 1135030263480287328) (lf 12685025445) (lf 12685025445)) (node (lf 1712209) (lf 140754334122032) (lf 1712209) (lf 1712209)) (node (lf 16980549861) (lf 846773490995822624) (lf 16980549861) (lf 16980549861)) (lf 1135002771930857477))))) (node (node (node (node (node (lf 155655) (lf 12080283655) (lf 155655) (lf 155655)) (node (lf 15906250893) (lf 1474672) (lf 15906250893) (lf 15906250893)) (node (lf 62128917192783) (lf 124809335242812) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800679) (lf 96763331870752) (lf 8523800679) (lf 8523800679))) (node (node (lf 11476787339) (lf 12080283676) (lf 11476787339) (lf 11476787339)) (node (lf 319511) (lf 123159127523406) (lf 319511) (lf 319511)) (node (lf 123159866687688) (lf 792710503452639244) (lf 123159866687688) (lf 123159866687688)) (node (lf 3449251) (lf 990906278371524646) (lf 3449251) (lf 3449251))) (node (node (lf 810731505810817156) (lf 139650057617534) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 13356277955) (lf 138553901154406) (lf 13356277955) (lf 13356277955)) (node (lf 134705543946405) (lf 990888684574605326) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522875) (lf 8560262135479863541828) (lf 3522875) (lf 3522875))) (node (node (lf 11208532131) (lf 113261375242286) (lf 11208532131) (lf 11208532131)) (node (lf 6107537483) (lf 1022435872735952918) (lf 6107537483) (lf 6107537483)) (node (lf 1941709) (lf 693636808134836246) (lf 1941709) (lf 1941709)) (lf 3375473))) (node (node (node (lf 1335443) (lf 13825064967) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169870) (lf 963872580879171642) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1008921229322191048) (lf 124809335324742) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056379) (lf 140750239547424) (lf 2056379) (lf 2056379))) (node (node (lf 81605370723237347941498886) (lf 1135019264605519900) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103916399583387) (lf 15033172052) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553499295948) (lf 7010609501709550452748) (lf 138553499295948) (lf 138553499295948)) (node (lf 3326221) (lf 7674701315354766327856) (lf 3326221) (lf 3326221))) (node (node (lf 14563877015) (lf 1294420) (lf 14563877015) (lf 14563877015)) (node (lf 8412634141899923931268) (lf 1022425976460066828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 140747018584078) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342663) (lf 140752254009424) (lf 3342663) (lf 3342663))) (node (node (lf 12148088997) (lf 1035923579323858990) (lf 12148088997) (lf 12148088997)) (node (lf 121510062301387) (lf 124804905287706) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718383) (lf 1153030366324899862) (lf 17114718383) (lf 17114718383)) (lf 3375485))) (node (node (node (lf 1171591) (lf 1026943867054456839) (lf 1171591) (lf 1171591)) (node (lf 8781442908838841073806) (lf 9372080998813587701818) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308436063486623812) (lf 17181728988) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9445872513900345131196) (lf 118753564753952) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2214731789) (lf 117653784674332) (lf 2214731789) (lf 2214731789)) (node (lf 138551150198964) (lf 125358687682646) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332690018385) (lf 1153035863212032012) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326231) (lf 140749300285488) (lf 3326231) (lf 3326231))) (node (node (lf 102265185853578) (lf 15033679968) (lf 102265185853578) (lf 102265185853578)) (node (lf 127007486173379) (lf 1022424877082640398) (lf 127007486173379) (lf 127007486173379)) (node (lf 893003) (lf 972858889278324756) (lf 893003) (lf 893003)) (lf 3227993)) (node (node (lf 11342766245) (lf 1144026467618766924) (lf 11342766245) (lf 11342766245)) (node (lf 8707800064226900869260) (lf 17181728800) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 990883187821690906) (lf 974947) (lf 974947)) (lf 95666437472284))) (node (node (node (lf 1253521) (lf 17046683655) (lf 1253521) (lf 1253521)) (node (lf 12550824099) (lf 13691125836) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 7674512144379207122956) (lf 135804116066455) (lf 135804116066455)) (node (lf 1148555360443678910) (lf 1153040262869221412) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1812127763) (lf 15435874332) (lf 1812127763) (lf 1812127763)) (node (lf 105015844126878) (lf 138546787516506) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859683) (lf 7305586271203111387150) (lf 1859683) (lf 1859683)) (node (lf 3309861) (lf 7674728344649111994430) (lf 3309861) (lf 3309861))) (node (node (lf 87421577519247) (lf 963869287981432878) (lf 87421577519247) (lf 87421577519247)) (node (lf 5973352521) (lf 1022425976996937748) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 7674701299961603538964) (lf 1859755) (lf 1859755)) (lf 3514795)) (node (node (lf 1400971) (lf 1008923976355545174) (lf 1400971) (lf 1400971)) (node (lf 131405666967751) (lf 124805710594086) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056419) (lf 1044956070164627482) (lf 2056419) (lf 2056419)) (lf 117658348478550)))) (node (node (node (node (lf 548875) (lf 1474565) (lf 548875) (lf 548875)) (node (lf 15906349197) (lf 1144052855897833596) (lf 15906349197) (lf 15906349197)) (node (lf 62127843418129) (lf 140754334220348) (lf 62127843418129) (lf 62127843418129)) (node (lf 974951) (lf 882808885621522464) (lf 974951) (lf 974951))) (node (node (lf 7453250302387237781643) (lf 12080513052) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1531963) (lf 13825343566) (lf 1531963) (lf 1531963)) (node (lf 1008925627905540248) (lf 972854491231813644) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3383707) (lf 140752253665318) (lf 3383707) (lf 3383707))) (node (node (lf 98966248267908) (lf 1144016570537721914) (lf 98966248267908) (lf 98966248267908)) (node (lf 14161600707) (lf 139654889193596) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 1153025967741452302) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473729) (lf 990906280519008326) (lf 3473729) (lf 3473729))) (node (node (lf 12013854883) (lf 95663552102446) (lf 12013854883) (lf 12013854883)) (node (lf 13758980291) (lf 140752723296278) (lf 13758980291) (lf 13758980291)) (node (lf 7584211023) (lf 936831191234117654) (lf 7584211023) (lf 7584211023)) (lf 3482023))) (node (node (node (lf 106501) (lf 8926396500) (lf 106501) (lf 106501)) (node (lf 97318524510351) (lf 9371909862027747311674) (lf 97318524510351) (lf 97318524510351)) (node (lf 1008921229322158224) (lf 1022435876628267088) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1711436586065756220) (lf 140750642249760) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 96217938911371) (lf 113255738097692) (lf 96217938911371) (lf 96217938911371)) (node (lf 9224227824150619963546) (lf 15435874388) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034767) (lf 846753702068322316) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260687) (lf 1153025970023153712) (lf 3260687) (lf 3260687))) (node (node (lf 32437539397651) (lf 1026938373388664918) (lf 32437539397651) (lf 32437539397651)) (node (lf 1630279) (lf 138003474382860) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1153003977911222292) (lf 1908841) (lf 1908841)) (node (lf 3440975) (lf 140751984640088) (lf 3440975) (lf 3440975))) (node (node (lf 3154436131) (lf 138550143057966) (lf 3154436131) (lf 3154436131)) (node (lf 121509793849485) (lf 124805710135328) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722695761) (lf 140752253534230) (lf 62129722695761) (lf 62129722695761)) (lf 3473789))) (node (node (node (lf 139271) (lf 1035953267547095140) (lf 139271) (lf 139271)) (node (lf 1450033) (lf 1135019264605585484) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 140753059471464) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544902529118) (lf 127558113624096) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5436088337) (lf 125351037190172) (lf 5436088337) (lf 5436088337)) (node (lf 8523341883) (lf 1135024762163953750) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401457315920) (lf 120955675066380) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375389) (lf 1153029269363392572) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236557) (lf 15302115428) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486430125394151096454) (lf 124804099981326) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811051) (lf 140747420729364) (lf 811051) (lf 811051)) (lf 3391835)) (node (node (lf 15637749925) (lf 1008919578309034062) (lf 15637749925) (lf 15637749925)) (node (lf 1695823) (lf 1022421580024102948) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 7010609509406131847194) (lf 811059) (lf 811059)) (lf 112155286536197))) (node (node (node (lf 1646745) (lf 112160789856284) (lf 1646745) (lf 1646745)) (node (lf 103915996995733) (lf 13825114190) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076770979996205891734) (lf 8559955859918876213260) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304291885280) (lf 990888686185218086) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 14161191059) (lf 1144052852273938460) (lf 14161191059) (lf 14161191059)) (node (lf 139650795946142) (lf 1144052852273938522) (lf 139650795946142) (lf 139650795946142)) (node (lf 1892579) (lf 891790796242812942) (lf 1892579) (lf 1892579)) (node (lf 3309863) (lf 1044956072580546622) (lf 3309863) (lf 3309863))) (node (node (lf 855771350710796430) (lf 1144013273076580398) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14027399367) (lf 124804502634516) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 1153029266679037972) (lf 1941613) (lf 1941613)) (lf 3359079)) (node (node (lf 12550758539) (lf 1135024765922148438) (lf 12550758539) (lf 12550758539)) (node (lf 131405532684431) (lf 1130506872374657072) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859763) (lf 120957285204000) (lf 1859763) (lf 1859763)) (lf 1294471)))) (node (node (node (node (lf 1204357) (lf 12482723845) (lf 1204357) (lf 1204357)) (node (lf 1062952877965000844) (lf 927843783860142138) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 101553901283135817486237712) (lf 1022431477776384068) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577781975) (lf 120958896013344) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887797105876965343236) (lf 102262098051100) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 94905178124558541550665754) (lf 9372081009808703979598) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696389844703002650) (lf 140746883858444) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260681) (lf 7305757426680649449520) (lf 3260681) (lf 3260681))) (node (node (lf 118207768879251) (lf 113260301598798) (lf 118207768879251) (lf 118207768879251)) (node (lf 46734412161093) (lf 1022401787203895308) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798918) (lf 1153029266276384782) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195205) (lf 1153040265150922822) (lf 3195205) (lf 3195205))) (node (node (lf 160531180961796) (lf 117659421818926) (lf 160531180961796) (lf 160531180961796)) (node (lf 927853687049044106) (lf 1022420479841370138) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449927727) (lf 7305658333195195957270) (lf 7449927727) (lf 7449927727)) (lf 3424627))) (node (node (node (lf 1155205) (lf 1035945571099918422) (lf 1155205) (lf 1155205)) (node (lf 131404458762415) (lf 123157785346106) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107603027) (lf 140752723771472) (lf 6107603027) (lf 6107603027)) (node (lf 141304224719037) (lf 1044943972181000224) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7600770206283894702214) (lf 1144027563506122780) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094124061) (lf 17046683732) (lf 4094124061) (lf 4094124061)) (node (lf 69825498701903) (lf 1153025967607234572) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227925) (lf 1153030368069730352) (lf 3227925) (lf 3227925))) (node (node (lf 50031738707979) (lf 1144031963700510806) (lf 50031738707979) (lf 50031738707979)) (node (lf 98530627489893313900199942) (lf 140754333827084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621353597059760200) (lf 7674539170375017906196) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3260753) (lf 140753059414120) (lf 3260753) (lf 3260753))) (node (node (lf 127004935774371) (lf 102266661716026) (lf 127004935774371) (lf 127004935774371)) (node (lf 130306960662733) (lf 124807723647008) (lf 130306960662733) (lf 130306960662733)) (node (lf 111225344864161882050265136) (lf 846761396367786010) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3383707))) (node (node (node (lf 1187975) (lf 1135032459349426276) (lf 1187975) (lf 1187975)) (node (lf 11879702673) (lf 13690945612) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038939215151174) (lf 7674485122781442850828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 115457101795695841518534718) (lf 6936768495413189017636) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14026940559) (lf 139646433181724) (lf 14026940559) (lf 14026940559)) (node (lf 4228341807) (lf 9372081014206750490710) (lf 4228341807) (lf 4228341807)) (node (lf 141302345474265) (lf 1153049057351761932) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211553) (lf 1153035866433257532) (lf 3211553) (lf 3211553))) (node (node (lf 33537051025421) (lf 1294448) (lf 33537051025421) (lf 33537051025421)) (node (lf 1646665) (lf 1022399588717477908) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 990888684977258516) (lf 1941731) (lf 1941731)) (lf 3539291)) (node (node (lf 3154468899) (lf 117659824472148) (lf 3154468899) (lf 3154468899)) (node (lf 52232238784527) (lf 124809335046180) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056437) (lf 1153024869035114522) (lf 2056437) (lf 2056437)) (lf 117656804573212))) (node (node (node (lf 1006739467) (lf 10603937820) (lf 1006739467) (lf 1006739467)) (node (lf 846776247694688404) (lf 963883577471844430) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332287348821) (lf 1153003977374351372) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 990895283255083046) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 927837191353778222) (lf 12013756563) (lf 12013756563)) (node (lf 4228259873) (lf 15033303136) (lf 4228259873) (lf 4228259873)) (node (lf 57731139018789) (lf 78071634067470) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457327) (lf 7674737355146901635140) (lf 3457327) (lf 3457327))) (node (node (lf 104464276177038) (lf 102266258800686) (lf 104464276177038) (lf 104464276177038)) (node (lf 14564270277) (lf 1022401787874983958) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 936830092662407188) (lf 8389501029) (lf 8389501029)) (lf 3539303)) (node (node (lf 12684976293) (lf 1474650) (lf 12684976293) (lf 12684976293)) (node (lf 1071971074416656526) (lf 138003474677808) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389566565) (lf 120957419438112) (lf 8389566565) (lf 8389566565)) (lf 95666437783598)))) (node (node (node (node (lf 1335431) (lf 13691297868) (lf 1335431) (lf 1335431)) (node (lf 26941189349391) (lf 102260621869114) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085573321) (lf 1044959921273897028) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007707) (lf 936853181466918944) (lf 1007707) (lf 1007707))) (node (node (lf 918813498284261508) (lf 963882476215304220) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105016045559987) (lf 7516930132) (lf 105016045559987) (lf 105016045559987)) (node (lf 139103322218701) (lf 7231916387398939181068) (lf 139103322218701) (lf 139103322218701)) (node (lf 3195149) (lf 846773493277622320) (lf 3195149) (lf 3195149))) (node (node (lf 7895918115861830975622) (lf 1144027565653999694) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97926681115941660810297348) (lf 1022413881831981068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805324288199) (lf 1153035863346249742) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211591) (lf 972891875030270032) (lf 3211591) (lf 3211591))) (node (node (lf 11342749859) (lf 1144009971320176686) (lf 11342749859) (lf 11342749859)) (node (lf 100344827885064449117683724) (lf 1022431474957811738) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718439) (lf 1153018271696814102) (lf 17114718439) (lf 17114718439)) (lf 3252619))) (node (node (node (lf 122887) (lf 14362402902) (lf 122887) (lf 122887)) (node (lf 105015105872015) (lf 12483166266) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134467) (lf 140752723837016) (lf 14430134467) (lf 14430134467)) (node (lf 139104664527037) (lf 114355518177312) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1140973581) (lf 7516880924) (lf 1140973581) (lf 1140973581)) (node (lf 12685107381) (lf 1135024762163773526) (lf 12685107381) (lf 12685107381)) (node (lf 69825364418639) (lf 1153029266142167052) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162391) (lf 1153040263674527792) (lf 3162391) (lf 3162391))) (node (node (lf 102815008776331) (lf 1294426) (lf 102815008776331) (lf 102815008776331)) (node (lf 113812943986883) (lf 1022407284896333838) (lf 113812943986883) (lf 113812943986883)) (node (lf 128108541313192) (lf 846758097832902676) (lf 128108541313192) (lf 128108541313192)) (lf 3490133)) (node (node (lf 8486285992611741450374) (lf 1144016572014116922) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130305886822541) (lf 15235514400) (lf 130305886822541) (lf 130305886822541)) (node (lf 974965) (lf 84668703834138) (lf 974965) (lf 974965)) (lf 3506559))) (node (node (node (lf 1187973) (lf 16912449541) (lf 1187973) (lf 1187973)) (node (lf 3959840787) (lf 125358016593996) (lf 3959840787) (lf 3959840787)) (node (lf 135804250415303) (lf 6051198665889813790732) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153061709118619886) (lf 1153024869706203172) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 936845489248256140) (lf 15301640220) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015911243935) (lf 15301640282) (lf 105015911243935) (lf 105015911243935)) (node (lf 140752589652184) (lf 666610816484802574) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178789) (lf 1044956072446328892) (lf 3178789) (lf 3178789))) (node (node (lf 33537050976269) (lf 1144052854421438588) (lf 33537050976269) (lf 33537050976269)) (node (lf 7047028807) (lf 1022408384810631188) (lf 7047028807) (lf 7047028807)) (node (lf 1958115) (lf 990895282047123476) (lf 1958115) (lf 1958115)) (lf 3375457)) (node (node (lf 3959775243) (lf 1474644) (lf 3959775243) (lf 3959775243)) (node (lf 100949364644900102929465358) (lf 1022424878693253158) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056439) (lf 990906277566218266) (lf 2056439) (lf 2056439)) (lf 229383))) (node (node (node (lf 10403029131) (lf 95663149137948) (lf 10403029131) (lf 10403029131)) (node (lf 9002857884217955877012) (lf 113257214591054) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549291054346977352) (lf 7969687071156861091852) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3227907) (lf 855775194974240806) (lf 3227907) (lf 3227907))) (node (node (lf 1243008891726479364) (lf 11678236718) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 401441) (lf 15301738596) (lf 401441) (lf 401441)) (node (lf 130307766132933) (lf 1153012773601722382) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391803) (lf 1153030369411907652) (lf 3391803) (lf 3391803))) (node (node (lf 1297089471455658000) (lf 927837186387722286) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 15638143177) (lf 1022420479572934678) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 1044956069761974292) (lf 15906676941) (lf 15906676941)) (lf 3391851)) (node (node (lf 11879620749) (lf 1144037462735044704) (lf 11879620749) (lf 11879620749)) (node (lf 53331750412365) (lf 1022424880169648188) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980549813) (lf 855780690384781344) (lf 16980549813) (lf 16980549813)) (lf 1135002772535476270))))))
set_option maxRecDepth 524288 in
private def p32300 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27127a0c81510220d1c016813f1209396615a82c31e82282a344c60b0d111bde2da87a90f561e22344c2d504a208747f6858d0c9a18740d68813101e19443da87bd0d1e1a243c386f7044a08a40ea854903ae16d42dc8369018a3964370c1970cfb1b8433e8e618d26015272cce591cc2072412c866d01b2161416182189fdb163430e81ad1026203c164890505be25b4128860b0ca21ed43de868f0d121e1c37b8225045215240ed85b50b720da406280a50cf31aa433c86918d2201527f5cf3b0f0d3fa62c38fa09fcf0e1c30e8fe58f721a143a787b50d1e1e9c31585c309293f162c68fc18c3a19427ddc55b071a0e4c192850c8df31be44824f418ae618c237ccfc10166144c40a86f91e82189c7dd81eb055a06dc681824f1f893f7e27685fd0afa142a7e5c61d05a619427e2c2b50c0e13ac2c6861d036e06b41618a0b0ae618c43d387a90d1e1a143b787890a3616e419783fd07f132de7138d6b02b232da7e0c513102a1be40e14fbb85be070a37cc6070a2613ac2c6861d036e06b440a881100d207240e586f91a06071401184f3031a19443dd86870ee614642988a010b0208541ec850d075a027a681c0b303d60b7c12446f9839206dc16482dd12da02cc0f5824887b313b42c08fa0836f0f645068d03036e0b744b641b79f960f64506860b036e282c0e381cb0b1206b40dc85a9140627445038fe31f8a193c34287bb0f521a1c3b986f89a0715542af8fcb0396071c0db8a0b1a060f64506860b0c3616242b18e2d056a19443178ea59f761ed2681c5f50bee142c50046f98ae6186c2c4855f0aaa13ac28c85311402142c2fa862a87b306dc5058fcb038e072403880690b12158c2aa81ad102a16942d3859f13a2281c4b68a030ae60714011802b01720d3c16883d913761be437fc2e312091be650385a712da16944e882511a063a941ed8eaa87b3183c30d81d904ba08ac14a82b5042508ae27586ff0e061a1434486f30ee21e04115851b07b2154a346c68d0df106de40a81b71f8228342d3859f03893f067ef860b05a606dc40a8fc1038a3f8c2d489d09fbf182c16985a11f823f267f189d09f8318747e581c703963f2450084e90b1206b432b87bb0f7a1a1c34487730dee3f044b681b91406281c7ef85189f833f0450341b7836e281a7f1c4bd13ed06de7e581b512da0b440db8a030c1e071c0e58fc9140213a42c481ad1fbe3f0428c8fe18dea3f763d087729f833f2c2c485630aaa06b471682c31f813f4e0ec82249f973f2c4fb8fd312da06ec2d485a713a228341c484bd1fb93f0e7e185189fbf14bc2988fc914013f765018fc50d0a1d3c79f89de9fa7205410e8fd3141a167c0e14fd9866a146a7e9c21d13ee20547e984bd1fb13f6e27585890ac219443da87bb0f7a1a3c34386890f0e1dcc37b851b044a08a4197854901420fcc1fe85b89fa7087440a8fd31fb327442d081c29fa727dc1c48fcb0c163f4c10e81870ac6155410982191faf036412c4fd393ee16247e94fd58aa61d4c3c787809fa7224415a864f0f6a1ee434786850f4e1d3c7e88a0b058626ec09a8f609fa3187c24a85c30c5d3f3e12e8294843f15242a885b9043e0f7a7e6c1d904ba0a727e4c55f0aaa3f22327c61d0c9d3f2e40a8fb69f8718747e14fc58c0e18742c48fc49f9317f42854fc78e9a1edc3944fc58f72193a7e1c7730d0e1eec3274fc19376076412882249f7f125c3188fbd8e9a3eee3db87a69f731e3c37b4fb7837a168c0e046978f0a1a5a7dac307069d0a0601d81c7030e06aa13bc2770bba0a027d9c04b039208c40de4fb18d6a3ebe3d286d69f5b03bc07685f29f5709841564fa986de0f9c2154e498bca17c42344e3b9f5239241b48e3a9f530dac1b38e409f4f0d741b38e309f3314841b98f988a4713bc291856c9f4b09ec13b8601039e14f27d1c04d061a0e341a64e2d8392071c1094e299c5238b41b08e409c530da41b28e289f43189c0f2856c9f3f16847cec38d0ad93e660258f98820f03ac0834f9b85ce169c1754f99838200ac1a84f97809a0dcc0394f959caa16c47214f93809614947c980f9061e00b27c9c4ef1f1e17cc7c8c62705d53e3e27786250c2617ca7c6c09f1f17161c1094f89854605027c3c7a50dc13e0e0e38f829f0b003400081969f07012c0c381c09f0308c47bfc04b0392070a7bec00f000a00047bdc055066e1a4438ec7a30e3918ce34787a70c653de614d85d109353dde0f2821904260ac403f80d9013d3dd6311857d0bfa191a2a2c5450c661e9c34786fd0f260a542a785d28a8b15142a485d3052a1e5c3d087009ee703a40864f7180ce12227b7c43508ee115a7b6c17b09a13dae2d483fa9ed31edc37e4f679ea6133a7b2c7b70ebd10b634287b8884f109c035842c9ec70ffc2694f618c3a0b6c2cd81d90caa3d3414c4f5f8c4e0b0c2c286469ebb05cc11a81709eb713a418c85fb074613f4048819504313d6623b84ce8a1313b42844f578d861e7c3564f558c3a16641c4864f0b921252388c68d0e213d4e79d875e9ea318c42a482949e9f187430586529e930a5c2e28f489e9b1ee47a5c7ab0dfd3d2614c85490c593d1e1bc853e9e8b18743a6874f0d1e1a143d387b90c56150c3274f438c4e07941564f4184ce070279fc61f1e7b10dc24a4f3b8f6e1ed229dc68b0f7d14e629c80710a75) (ReplayFast.packedGroup 6 0x9444fb81b10c3e12bc4fd8669141615cc31882d11cfa1e9c26c868f1cf61bc41eb8228834318747f189d1034216842d48a03140e25b4303825103620b747ed41a1920a06847f786270d0e0acc7f189d1204e27b415682b50c3a2054408813f027a27dc7fe84b10ada27ec0da89c50b0610742bf8a0b07e2281c500832f06961634274901514061e9c30385310d1e1dbc28b41b58c4e3fbc34382b31fc627440d0813f027a27dc40888151ffa15b42b7812d0c3a0e1c0da83fb07e202cc1fe896d140e277c2cd8251086e126c3a6868f0f0e16e20dac6271fde1a1c159902713da3f8c4e881a1027e04f44fb84b113f6204440a8ffd065e0d2c50181b507ee02cc4b685930c0e13ac30e82dd2032146a0dac627056604f409f82ad036a0fa40bb41b5902220547fe856d0ade059c08c83fb07ee0d041a2834b08ce1194210802d140617cc03985f50c7e06d4505896d05ba40920d0cfef0c4e1a1c7f189d1204e27b41568565071a27dc4e284b1120a27ec0d083e308e2118414044719fde1a1c7f189d1204e27b44fb8905096227ec0d083ed02ed06d60da824c85030d2c501862708ce119427184dd0be618f42fa8a0b0af60b4c81241a19022205431382b3027a40a42b28561034211ac0b3811907f2107c2108a0700e60a04126819312da073416e901904a239b2235c4710bc611aa0d0c9f70c4e0acc4088815027a40a41c1812d0c3a11d4242848313be10dc24d874d0e9e1a3c342873b0f723a040d0845d02ee02cc4b68fbb8b36187430582dd0ca13a0630b8463140605dc059896d05ba408a0d0c9f7086e0e344e285650ac2205440885f308e617d40b3844707f20c642108a0100e606847dd81928d0f2054408826704d21a1c8148fc88d0f3f2448286870be2409c4f6826904ce17947f78815102204fc01689f7068a12c4724847313f6059c80083fb07e625b40db85a109aa0b7450181b11cf91a1e81389ed0c1609a41338fef0c3a2054408890513ee12c44fd8687005a0d147248175016625b416e8e8120420fc2740c2dd0bde0fac26d9019140e0a0474046879fde241481389ed0bde205405882d320021a1c4b6500184ce16a468183fb049a07241a581c09fdf3fbc80e85e50be2099c1349001204e27b2800c90505be25b42cd860b0592187440a881113ee12f44e8902920560cbc1a58a0309d606c428dc51b20021942815c60b05921874239816d20420fea814c395072600b27f7d02713da3fbc7e45027897627da7f7cfef1209409630e862b1d4a408e30e86070b2619427f7c2c9102a204409f82df02d604f44b68ffd0d0d1dce0e8853c8d0f182c2cd861d0c4e19443da87bb0d1e1a1c3c387731fde40862d08a07140609440d88fda9fdf40647f783f9065e0d2c501901f89d6146a7f7c3fd140e3fbc12885b8a03306b40d890191405407631382b1120a0b2416f896d056a166c305861d0ca21ed434787a7202a0b0c505501b89de168480cc34b0c2e14b280bc38d1fd1405631785f913bd404e1708660a01f072c0e3850a9f77159403881cb038e3eea801c4ef09e606fa3bec68f0efa154a3bfc553044a1dfc3d586f29fe31a2c3aa4fe78af63e4e25e861d09ce18ac3d3868f0e9a1ed47aa44e7897a0e242cc861d0b7e170c327842d09290f663d5874e85030a0415a8f93141615cc2c6861d0c621e9c34787b51fea27dc2738187038e0a040fe81b7102a12f44e889051a0606f2140c1b709ce0a040c3881107b2079431388151fce27441ca8393005a09a47f882b09fcf3e4c50581b709ce0a040c3881107b2079440a900f200609a43059011138a27dc2b9858d097a3f9c32750038c4e400c156500f830e071c40a81bca0130af44484f9389ce0a040c38811038e16040db83d903ca19343138815058617f47ba864b037a3e4c4e89009201e09a42ba89c520230e441c7802c9f27189c1ca8393005a09a415682b105be08fc33981c109b23e4c1fc500f902a139c0c381c7050207940db83d9058617f40de85810c4e192c1c1858d0c3a182c80682af059208c432882170f6a02441d7868f138a1ca420083a0a01b0e0c30e812d13ee12f424c900b8c9e10b6216874ea013079431382ad056208c416f808d042e0ebc1cb8ff78052050a7f2c5f30d13023418880f90059139e0f286890b1a187427389c5080215d41c289f7097a3fdc34787870f4e16e4127900514163f9432785bf0c55401616185850425139e4fb868907123f8c2c3858d0c4e06dc0d688151022139c2b68391071e3fd43da87b90d1e1a143d3874f200a084c10c8e2d01b240240c782690059402631382ad200f08c412c5005856a0b0c7e88a0aa0070b7c4824fc38a621462273c58d09ce13b42778a011406181c2988fc2a0033f743dd4fff8b92193a7fec4f109e600b27fdc609097e193a7fcc7af0e571e3c3954ff78f6a3fd6305864e9fe7127c2c186489fdb0ff41fb4f418b1a1be630e860b0ca11a264e886f9140613bc2c6861d0c4e06dc344896d03d6182c16986510f6a1a3c3d38fef1e82093c72c82130b0216145008a0b05f217dc3164f41836e189c4e886f9140613bc344896d03d63fbc30e858d05a6182c32887b50d1e1e9c3c381bb1fda16d42978ff31fea0ab415785e51e82149a7fac61d1cb13fce313826905663fc609e89049fdf15bc2ba856d071a)) (q (ReplayFast.packedGroup 6 0x40e63d2869ea06f1a7c3d286c0a06b12ec25e8a74833301540cc8f870d2540ce240869780aa1a5c3a450318d2a1e7c39a502f808e0932371c79f0dc51d5606b8072828f182425d8439092e1d543b387050f7e0a642a68656828b051c0108144a05b12f453d501d9e7e17e42a3862aa0270a64383849c8e2718942d390128e0f1c1c3898756a0031894309859f0cc13ffe2698f659eca1d3232ac1dd032d18fe30f84b1059e19520d0c63f034226ea3a0c7a10e8118fe31f858514153de631081351ef11ed638987068c7f18fc5068fff0f4e1edc3da860b140e163480e463fa00218fa3bac78f0ee918fe31f85590aaa197c12e8e8113da181433282c90b0228042fb86210a8a10e44fb4fcf8c420b647e7463f940e18fc3da87b70f4e06844dd85851ffe282a813c55b0aaa409a31fc63f141a40ae1698f40a04f0fc426d846aa0430b644dd46518c3a19442e58294a03b187416c86508c7f18fc4fb50199ed21e9a80ac24f0489400615d88908c7f18fc4dd858514163ffc3d687a70f421edc3cb86fd05722414800900d8c420b2c7e750018a9e07644b6858105ca28042fb86210ab2155433386050c2a27b412e84390ba53ffe310856f0c5617dc2c08a009fdf10e425684949fb7189c32385dd05593f662988c429fa31eac3b04f3d89d63f6273dc6070b26193a39dc0d5016d1bfe19a85168d9314c42da468f871a0f0a28dc7a30d9106de34b8054836b073c29f41a18c7e189c0d081b5141a1bfc33241b59e7a25b473d82b5036a282c4fb861f0b361cec75290148343162473d82b5036a282c4fb861f034240543d3874f0d1e1cec3a68a0d036e146a79ec1b5141627dc7e88a070ae63cf27e8ce7b056a06d450589f70c3e18fc7e48a0d202a281c3d3858d0d1e1ed439d4fc98c4e0b843324fbf8a4214f27adc74f0c9d3cf62d385a9141a3e4c4e84e7b9cf62242766c58d0c9d146e30f851a9cf706d4505863f03421da615e8ee2836b27dc31f81b503423b3424f8e7b138a277c3a683870d1e1ca43b482c31eea28042bc81e50b0a3d6a3c0c7810aa53b3631f81a11e693a0630a865e9cff186c30486528c7f18fc4fb46858d0a1ea2736c4010b7118fe31f8e6d0cd91d3e30f87b50f721a3c34287a70e9e3f442a386308c7f0b0c2c281b5140e18fc09681a10c3e39b4506858d0e761ee4342874f1cf639f6313864b0bba07941584e7b8c3e127c4e289df070e3cf273ac1eb0ad939b60db863e8ecb189c0f582e10b4e199c2f282b2836f04b40f281b7120918fe30f81b5034218fc15a8765141a19a45038a0b0ae618c43d3868f0e9a146a3b2c64d0ec9396605983f68c7f224448281a10c7e1d94505881505c60af44b682d11d99205631381eb05c2169c15685e50ccd1dbe3db874c8ecb068431f8a0b03de187c50687650e9a1a3c3d3873b0a86402431847658c3e126424b854b1ffd18fe30f81b5034219a45068a070b1a18fc39dc1a10e7506d60da89048de3187432a468b8b3219520f7c61b0f6a1ee434786850f4e1d3c0f7448b8d161d920f7c499092e151c2e1862a836b27ec0d081ef070615842b581b509161bc4505866f0c3606dc238812d0c2a27dc44889ed02f612643a6868f0ebe134423b89de8de30b0c2b585610c4e205440882af055a04f42f2826708e240a450689d10c16166480646878b1a3fd2245c1b503de158431386650edd06d60f789fb03420b2417182df141a25b430e860b0ca61ed4347870b091619bc72c81b5056a0c041288a068917068416482e3141a187430586530f6a1a3c3af82df12da166c2b586270586122c158868713ed122e0d088151022099c1349011205227144e883ff036a134a0f7c6f103de04fc24546f183ca1bc42454e599dc60bec7294db19d220a1c6d8476f941a068472c448b93f6122c3b74e5985a63bca3b7c1a1036a394a245c673036f068431382e30566179423881b70b4e167c4b6848b14051bc60f289fb13ee187c0d08627102a2044096813d1ffa22443788a0d05c61dbc2b684710cca15bc2f28615055a27b415a863b08723efc505476f8c3e06842d289d1140e0e2420384990e9a1a3c3af817b09a51bc64fb81a10c4e1934378876f0ada06dc505864d0342281c33585731d223e4c4e885a90b4225b40d88a028edf161c33584a71e691bc6378858d140d1bc616186f08e770b4c32a46f193ee1a1c4b682df025a187c0d08627102a0ab4305864f0f721a143a78497093210e41c489ed13a202cc8004687825a187c0d0860b05ba195c31fc7b90d0a1d3c28dc497086e277a245c1b105a239fa243c48700de122a238c62705c6199a0dac17b112106860f289f70a360e0c23881b513da068450686270c3e10e448282e30cce179415982ad140e04b424d8fbd1cb1146e23881b513da0684506862713ee187c21c890505c6199c2f085e505660ab4503812d1fd239644e287a7070e1a3c3a6849a88e306d44f681a1141a16944e884b913ed06d60da8904850302841fb41b58342283430a862705c6199c3318589036e16942d3859f13a2281c4b68a03036a06c44fb84af13f619a450582d10ae6186c0d08a0d05c6189c14082af056a094431887a70d1e05d437880a104510a0617182a5201239d20dac1a1141a185431382e30cce167c50185a712da281c2d289d10cc606dc2c482ad056a) (ReplayFast.packedGroup 6 0xf6424a50af86361c6c02a50ad8afa17f432250ab83d6093284bc57d212d42a604280b48497108427141e98492092c0f481c0a14f07ac15650a59f5a042a851d06b1d8d41262bc9048a143107424f84e0a13f06a413c509d9f7a18b23d0c3d90d0a1e8284dc67b0d55426635f8690a12f17f428450958b061912849c41d071a0fc2848c3870f09423e2d38e80a11b169c3324f659eca1342845c4f9088e1cfc3b650898af618aa841cfbd0c55420606b80baa0e71cc43a950578b4a3a02828c3870929413e1c48494a0930c6427c504183a214fa397c5a50cbd115e397874108ad40fe06a80ba87e715841f9501d9d16145478b5013860e0d427f7c6770d213f361c38f3e845716741154f8d808a420a7c4c02f209d3de63109012843f167410f4f778c4e3dda7aac61b0a893d4630d8f509e93011c84047b784ae41ca3d2c01b207d1e8e1c38f78828f18840a347a18c3640723cfc0371f191e7630d8f488dff183437f479b897a3d523ccc62720a11bf60ad86fc8f270104820478f809641223c6c61d20ad195601986548f0b187c7f7478185ae3f323b3c07f1f110a66310829889f313a427c40ff806203fa28bc4eb0a2d066e019819a832f00cc0cb431d806a0c7218dc03506350c7e01a831e812f00bc04b4093805e024a04ac02f0129026601780988227010408941038062040a051c03f0145029e01f80a6815300fc05441b3808606ca082c03102090c8601a8320833b00cc0ce41018062040219cc04506710cee022833a866f011419b433d808a0cf2329c61d0ca5146627585188d331edc34c46818f0a1a0238cc7850e311b963c286e48d471e1435146af8f0a1aba39bc7850e6d1c8e3c287228cff1e7c33f46c38f3e1b0a35bc79f0d6d1c863cf87208e7f1d9c39f472d8ece1cb2369c7670da51dee3c787808ebb1e3c3c6473d8f421cf2384c7090eb91c6e384871a8ef31c243bd474b8e121d2a39cc7090e711c9e38487268eb71d6c3bc46ef8eb61bba373c75b0dcd19ee3d2867a8e2f1e9438b46778f4619da375c7a30dd5174e3ce85d28f071e6c2e9469b8f32174a34cc7930ba5154e3c1855280ab1a6c02a46838d320152009c68300251a0634080128cff19fc009467b8cf6004a843c3190af217ec1d180910432065427e4fc38b1613ac7e1468b8c3a1a2a14ac62105290a76310829c852f188414b429b8c420a6a315c61b0c5518c630d86308caf187432b44998c3e126224ec61f0939125630f8494892f187c24b449b8c3e126a27dc4e909f513f627484fca0e30134838506f808e41ba7d7c0491f5d1cee023873a9f93169c7e44e818c4a3a027dbc04b1f6d403e276900e9f6b01347da500583ca4012681c5a91a053fce3118ff29ff716647fd4fab8c4e3eaa7ccc1cb1f31041e01c8106837b012c0de41bf809606fa0e0c04b0381071602581c486a301341a84355809a0d521a7c04d069d0d36026834c86a701341a946638c4a198a330c6250cc1199631286648cbf189432f46678c4a199a0e1c04b03850ace31382b2813f00dc04f419389e6064a189c4f10625043601c810c821300e408440b9808e02e2296c4ef0a593dce01c8f72823f012408f412180920482091c049024502ee02380ba816b011c05a40b7808e02da085c03902150476024811c821f00e4087450b89da142a287c4ed0a1d14ae277852a8a5313bc294452789de149a0d5c03b03550c9e01e8326864b00f4192432b807a0caa194c03d06510cb601e832c855b189c15642af8c4e0aba158c62705611436276850c8a2313b4288464b8c46192a324c6230c91191e31186468c8b188c3225075808e41d200fc03b003d400e0259002a10b14fc76446778cee004a841c0d106b61062840c0b520ff021c044856c9b0f26bc1288b0a9a570d44278830f0be531ce6398d2b02a6361a83ec43f088200b283dc5670aca023c7fe50799cd60a1c6cd50779c3a0bfc751473386220e5c01084428a7718742cc83df0cae14ec399507581ae0f94837507383c2035c06d82471f060852838c3e3061a0d3a837c089016d25064a484b1128141b6026846aa0d70bfc72950699b9a053c652503f804a0e5481f4d69996a35a40ac8e20a0cf05340ac8c809ae335f40ac8cce803f016c00f81aa99bf35dc66f83d51ae1419600d801d028518ce30d86329fa313ac2cb860f20c91ea67e887a8a0cb06c428c50639fc20892830c5f70aee18b630d862ca0bf0e2479f505d83b24032317c61b0c5d416e0f9856ca0b3353c64b81531b85415e21c84bb092d1cc63c78730991312ec3274c7b8dfa32240a98db68dfb05340ac8c7a8c6718cc37e505588b617ca829cfb90e051a4e3498054a0a308bc11a82b2a09f01543498098a09b3da4385474d8e9a1edc3af84ce8ed73f1c1ce46a98f1e1daa052c03f0f461aa405242ed8c4a189c11a82eca09700fc05246958f3e1a5402a46dd8e7205fc38486dc88331064818d03100a9412611881bea08f11840bb50458e861afe3d186be8f571dd43a947958f561e542e9502d82fe40b436147458e8a1ad63d286b48d2740e4349504397fa0bfc5e4504181c6044a7c8c6251f213ebe093811c8d3f3ebc34f503f86a20fea37dc7a10df51e5e3d087970ba51d1e356879f0e8d40f636a903b8f461aa2816c79f0db12a0e541902d157d2a0e25d84bf1505))) (q (q (ReplayFast.packedGroup 6 0x33348ce4e8b80da4502733c2871bf533366f884c502f6132c26482fb0c4a33348c98b531a3e348c6928e671a1933363128b35198e33346698cb31ccf03741bd8431085e0e9c1db85a520b537c631284c51efe37c464b8b3505f6132c6598cc7040a07cc8de83e50b4a15b26f8c0d51efe09640e481cd1cce05ec6f88dfb0dc61a8404b807500f202e405a8dc30b4a05ac3324e6781aa3dfc12c81c9039a02643508e671be237ec371c6e322a9399e06a8f7f04b201c48428f45098a132c2648e671d153dfe2d382350cc93a2e820842f06a63cac789804506be3e22733c02f01aa3d142d28665046a3dfc12c807100da07440e68099091e399c3508e8b1e62060c3718043033614d434a51e3a10a131470584c9090e3afa052c02f00ee00fc1b589970d2212cc05251e1889e145456551df8b4e0b9433251dd8aaa15841e451db8b0e448a8ecc5311595475e79491d38b623ce20ccc0330a6614c40cc46e183061b828e4c6bf0f2542168428251211e415c8e491d2a3ab01dc04b869d2076028a8e9ce53133612bc4c351d180e201a421751c985fe42128e0c5310639421684790571e8a13148e08427237a0e6476391bf1d7e0dec2178069017a035c06d8e0b1a1232940bd8077012a1a7481d904b01460f6c75b834f005606fc84251c1a11e415c7a291c12392104c72151c9a0ae423c7a291c123a247242068e42a3a3101c72151c9a11e47247a290572382390c20891d104b2036406a919d992e467467c51d1839a07246f88dfb239f00cc8e6c18300861b828e5c0e9021147267a29057211e470470546f78ae61bda8e0d1c123873b1c2658ebca38305f40bd91c304b201c403681d1039a07248e284cb1e56399474482fb0066010c76b82032382331c05c802500ea0d3c0498f130d42471e1af8694a38b05f40bd8f291d22103420882fb00863e24771820319a9470e035806701b203548e08f2919aa349c203840d233b01dc8ce904aa383113426584c9198e347c790807701261a8434e86c32076412c1ed8f13069e11840148dab0f2604246bc508584a213142138399237a39cc02191bf1d7e0dec2178069017a035c06d8e0b1a1232940bd8077005e025476286a107621a547598365210946fe2648e0aa37b037421791bb80e209628dcc55b0ad6084a8dbc5850bfe192a8dac3a9077615b28d9c033008206da8d8c025013d46be07b807f054a0522282c505065146b607b85f2a3570d34210848ea353062c0d551a789aa12228d2c50303551b9e0e381bc8d7714142a046a589aa1242005c053032e1b9c35d86a501fe002c04951a388c204828d0c44d0911467e0758108a33b464404b519b80fe027a8ccc5010a81465e37586dea32b1b9c35d519380ee412c04a9191a0721aaa8c7c5810ada07e4285514781fe451c089518d869614fa8c5c077014d4626073813b02261b0c36551878a020ca28c2c07d01a602da328c621230a1dec38187bd0ca146162e385cf23073f047a68294a30302048bfc0db013d45f60e681aa8def1bdc3155145a05245120f7c4b103dd45ee8b480e70d5a1b0c08951798a0a0cb28bbc2e901660baa8bac4430be545ce2fd89dea2e310e421a8aa29da73b6476984cb1c292b6625a84bb15b145be308825d1ea945b62e58294a2d7030c0608e02a2d301ec8255167819e03146755165888a221a8b1c031006a00cc6a8516186ce30d28afc23505dd45766128be30a2a30f2176c0d5046a0bb47a44b85970a1144619515b89861c243635159a0fa11b28abc1d9044d404e1b69012a2ab060c0cb4f538de23d4c2694fef835e3fba8a7c1e5229e3d7a8a9c129021d45460f282aea29f1774158514d9d4a18c28a5c26905614526752862ea28f1ad436051458b4215b28a1c5ff05820984323855d056144762bc911ca283019c12c430f861e110a1d1c387074544fe0db874908f944f612d82b0a27706b411451398af618c2895c2bd225544de078811ea26b17242a58494a267158c15951318b42185c1a58526a25f0dfc2a0512d8aa20a72895c5f90c5d44a62ff8646a24f1524316512583c2085a891c1e10ad9448621b8496a23f169c1708666a23b0c6427e511b835209fa88cc1cd04b1445e15285f2a22b0af470e509f8c02427a879c6630cca17948795113883a43261c685a1219144462978fd0a21f01f4016510d8c1e2c124d3c59b134d442e15d9109826a051a883c6170a594416092811ca20706a4285510189d6183c3cb41ef83de194a87fc52f0a5143f62fc8ab08d331a643d350fb80e201b424850f98ad6085a87bc25d052d43d60938122a1e7158c1564fe58cba196c7f28fa0a1e30af431850ef80ce10c2876c26104f543ae15181448417082c2b650e981423fb2873c6b51cc143960d490e38b021442870c0670921437e2bf8328a1bb151c31550db8b5215b286cc435088d435e30484770ca63d4c268503184c217ca20bd031082d43567f887bf0ca5434e3dc86850c5543462bb85f70c55433e0e78510a19b07947d550cb8346084a3d0c4370f4143261a583f0a18b0c2c1924f458c26167c32f47a18bf21e847a284950f724312863cf3b092a43162a5864ea187008c13550c19fe2125a85fcea50c5942f6183834ca17718b485cd019052d425624f9094a16f167c309837106fe149a85ac5771f2542ce0e581bca163) (ReplayFast.packedGroup 6 0x33fc7b982750c0233ec1a18d1710aa34a4292c1cb1f7d0d0e1838328863f011468d850f08c2348c693844d061e010c67f834306e60dbc1b68f831a52347c68b8cfb098e13dc18f844519c63dcc30084e3108d0c7e004805108f60c7c38c87488a1f011468d850f1a4620d4037836d0242345c074852519c520d62878d23008a346c5a98121024a338c41a883d088a11dc68b8d2510960c1c19283b109c52d4e187802901d2338c40986010652345c292c4451069143e0228d1b024e119e1b8848c861f33e40218cff008a346c5aa8b531a1e11942878525219e0c3c2f9446588ca119c2f94d0f808633fc0c782ff05ea34247d98d0ea4331b5c35a80fe8a1f010c67f80451a36404c68b8f831f3233ec2878d2910ab13dc42a521781d20494090452b83920744295521584ce07b415650b38a5a42cc29352138a22073c28452118b0e0862907c129020d13e618c84f8a41b049c248520b858244a2904c49d1fe21efc7fd46ff89d61bfa903c62b1f7a413a902c5a508e11d363a6904ea407380c1798e1ea4030d2c30b84689913182464451ff8b02085a7cfc4ef1f3d47f63da87c11f8147ee2d283f0a3f309947d6827ea3ef3f042a68294a3eb185c29351f3890a138a34dc69b0d5213ea8f8c6a90ea513e627c839d0edb1cb43b651ef9fe21ec4318468f883a1a3a8f6c26104f147ae2b990f0a3cf3cec7e051e38436085c0d181e70059475e15d8630a38b0ae431851038b02440a8dfc5f90c554676213843101ae0fea8a0c0270042045c8ac51078242433e07a80f30be5421603e80d3013e461405a906b871a16a48ed46b18e4e1ac280ec1bb048b168c1224f9d824e118408f4f81888a038c08143cd8aaa15841e343c5879a156c1e24f7f87820ebc2b646dd819e1b7420a4f7b84ce07b41584f318a2a06ca797c5810a153c5e36c817e9d230ca4192857f1f393a26243849100da441c29f4e67805e032c3484e3986f20f942b684ff89fe0ecc1934db18a3e117c1a84dad818e00bc02080e31cc21ad44884ccd8aba15ac1e44c4d804e008c0a4491182b20402371c7270d8d1b7e222830506350fe6033809e87e70fcc1fc417d8b3e199a052c0a502fa428a0ccc4cd1e5d05f60be807100de01ac052908504b2169c8ef8665024608c46d8417d814a394c8428f45098a05f479484cd1e5e24c424791d700da019c76382590b4e199411891c482fb0294729817d02f631348428f450c4a13143718ec71be203748208399085e3ce42d2838d0cca3e0474886df00da07342478e691e5e0dac0218c4d033208747c4914119a91b7e8ed82588333010c0198183033206cc37586df0d2214d40cd46e3a0d602968428f45098a1b8c4888ccd014a390c7ca84c71c9624c68f1853e814b42146668bc71222189426280a50b4e477c71c8e4b1262019c0918dac926313144984e39978e123c0338931885e10c41c691da814b42143718251199a24447a28625098a24c42d2872f0cca1754052848f00da049c0e18dfb9cce3652052c4c504a224c412980a508620e341cc83cf178e392c72883b9076e0ec464b856d1c5e00bc1b18e39038637ec0218fa10d223984173903b207202a404b8cf900f205ac6e14e399c72433c29c4e3983c6071412782f903a607dc70e40a5898a01a403380d701b614fc2478cf9192e39540528e4a92630d4c2178067091e24c44cb4ccd85fe1b8a488c6e312220bfc7218f95098e0dfc725491186ae1b8c129837b06de0dd448882ff1c7238bc4988045060a00d47bd49319c96113c71c49118dc6094484284b3095e265c8ef892a8dc7421448884b3080e1b8c78b91df12691b8e48883cf210a3d1426283530dc610bc06e80d71d6e0f6c68446e39222101c1e79085098a390c75e8f1302f605f426483db1a3e03547bf80b904b2479c03a81cd0392331c0498e651d121b8c3504911a10a13144888399081a24c478b8ccd1c863af42648f211d16123a666c4c51be2333278bc06b00e209647058ebd09920dec75f49319222103484291df233a01bc09191eb06f60df41b78931237e3afa498c5a70cca477c7a28231126213246d6cd9508a224d2498cf311b5a3c5c80e8930a3d7390c26491ed1e414676488840d073242142628ccd1be2390c26484871e4137c606e8430999b13147058ebd099210c47b88ebe9223421431284c5199a467426584c923ce169c32f86650bc224448f7848f00ce47ac033822d040637c417d8ed6a3df3afc79080d9045a37c2488c5a70cbe178433291df1e8a18948f68ebf1e4208c411691b506fa0dbc488901d1e6147b68ef806f0246169c1bd83711d7a3c4c6d58f7f08aa0fe448a51e7a3ce47b4035807106f6096475e51ed891e01b4033825923d73b1475e91e9877210c28f3cebf1e4230fc8a051e181b610ba8cec4c51c1603648ce8e43098e392c8f0825923cb01c48f1c06d091d47867a285a723be19941188dfb23c2123c09382871b294786037837f06e2048c72a8e391b2a1454498c4551261467606c8bc71e8a18948a085a723be1994118822d1bf646d4218837d06de0dec72a8e391c9614542278930a28303643128259237a07d403885a51be346d42184ccda10a3d142628ccd017a05f42098e0b192e390c05f8cf91efe09648de807100da07440e483e9091e39546fd8e3923c2392a666d1e31be2)) (q (ReplayFast.packedGroup 6 0x5fc7d88100a4b300d41b181b6a47f0dd4917c3b10649316e03d80a28dfb1bf462d815118c13f662ff85fd035538ee109821901b2027a716c45317192e5e0428ffc96ff03048bd474d886e1d32487c2cb121d2d8e2d88bba96bb0e6c065809896af13bc924831914ce29962988a64968b49c460f836118692bce0db86b9020104ae7ec927702564a120cec0d300fa02d2095caf30bde159c7ec812b056213c427685850bb2192c0ce8329245e49dc0ff928b247e302c5cb8bcd17fe13dc51d813515bd2bce095922f24ee16142ec8fd90c96159c10b928b247e2e5c0a78b2082573f642b3858502562bcc10c81cd042d2bce2c285671fb204ac716806d00d2016c27884ed0bb2192c0ce8329245e49dc92f84ef00fe466c42a8ffd0732127c1dc926f01e212445a281cd24ba496c71d9259019e010c34a8735082a0f3c1a78af2968b17842f684ef09e22d5c2368350825713c427685850bb23f64325819d065248bc2f784f302560124026805700b22d148cd919f093e09ec24881ab16ad2d1602b801d003616147ec85670bde085c8328149055a0b7c12c412b89da16142ec8fd90ace17bc279927f0256019c06c8219035620368cf827a825716147ec927f09e213b42ec864b033a0ca491792770ace497c0398b4500fe466c42a8ffd093e03c40958487089a2d748cd83b903fe49cc42a8b6323360ee442a815b101a2dc41b48b6896c7302c5b18bff16fe300c1b28041019e30168e48690968b16147ec84f109da17640ce8329245e49dc2b3925f0bde13bc2798219035609ec075812502523ff403a808505f6302c5ff8b21180a2d145bf836b006a031c01f86912076028c10e8287037e2f7292fc03b006e08620ced22f24ee16142ec8fd90c960174032806b00de01c41ab928d033a4a225aec1ff05f617bc2ec82792206302a0ced27f05f6302c5ae81ff00fe466c42a8bcd1ffa0ef41dc926f01e22ffc6018b7f09ee033c020819c96bb467c92f480d8bde13b42ec81ff2336215413c8b5d077a0ee49378b7116d22d9427b80cf101a067293fc5670bde13b427985d9042e084c42a927ea51b49dc7ec92851fb249dc9458b5900de48bc2c285d90c9617bc91f8b97029e2c840ff8279021d48fe2f784ed09e217640ae8151162e2ea40ff8c0104f22e4c91f8b9aa5173f649179277251347a417d8c0aa50f031c03c8092a50b0bec17f8beca2fb13b4279917ca50704a4248528186ee0ca293fc27b035549f627684f11801476627684ef159a476456351cb824a472a93cd21d175d49de7ec92770bde176493c827904f6069c0ff84ef09da14e42798bb3178a2c648f48157172203ac084812516f20a1c0e08baea4f70b94333527989de13b429c8a01178949de7ec927597660be45d8467d8772027a0cec67d033949ce01a803317a149c61b48365182d2d66938815b02a22d62938cb63029a2e5a8b2c0c7019e2ca2600c3bd06552d5e2f085ed08de13b49388c0116ce2dc45ab8b6516d62d7422984f7158d30062f685d90bc211bc2f7827f22ca30045bf8bff180a114c2228a9aa2cb056c8f48c1f22ca30f2938c5ed0bb2178423785ef04fe2d6c5dc8b79244a2ef422989d6a4df00c401a8b64a4c7035411a8258a4bf2d84590815916c52d860ad926295e7497492d8b6109de497c8f4815b17da30042d8851502f62bca936c01b00ae027a935d1e91751496e5ee8be924b62d7a934c043007e2d02933c07d0171499671681c0a4c7057458952618d2a0e6439a8414a4b3496492e84cd180a496c61e4e3b9c7649741b483671879497e5fc82fd18152d865b182fd16c149766018c3516d2496e0ad91e8987730ec61784c9186530ee26684cb187549665b584cd16d1495e3628112a4ab05345d35253977605345cf525184422d42927cc31249b16c45fa4fd9858a3f64925d22f1402313a921c8c1154204d45114fd9858a18f47ec4a0189de28049218a02940313b4500524989da13bc5589247955614c455752458226411423d52438a62281a920c0eb021948f60a7923ca47f13dc500523d818e01e4049869f8d3e05fa91dc3d3082d48e6010809ea46f01140208b82a46b0bfc5f852338bc217b4236523189de13cc0e0522f89da13bc29c522d9862133461c522b853648a62a8849aa44f073c10a508b8af20c648454c3f9842111461f5225976e11145de477389da13c4194475b89da13bc3b98ce28d071d6c34147cb9e960a523e4c7c90f9601ca911c3b106ea0c9a910c4ed09de14e48f48c4ea43f10e4880521d850e2de242ac03910a9486e60d8bd709ee310a7ecc4ed09de14e45018a011fb2281a8f4c4ed09de468e46f88e90a62239a881c4ed09de223c446853111153efe3dc8d239e960a5a687cbbf05fe2fd267fcbbf165a05640a78b6d241e2e8a67dc0db23d133a606d842899c72f1c17f8bfa96a730a461d845317152156075807f1ff9212e3ab87b5052d211e06e842e907b17f432548358c02440a292c3730a49001e020800719d1143e34b847a863f15542ae8248861f16042844275824e468a028c02902410026093846108cd001e18780451a360c7c0038d1706861804409400784ea338c0228d1b0a1e1184691830f088a201c222844d0012001c02885ff02061ae435e87190e960c6c23d8399098a12ac6924275863e011468d830f0086) (q (ReplayFast.packedGroup 6 0x1a8c01486dd122248e26d6c37d0b021502488c0e1017a036c94a8e988dbb111474a8e9d06f24a8a351cd5504363e0464e86dd0d4636b474d918101c2040435c891122fd4606070835706fa4c34579517fa4b2466474a4dad81c200a41bf91871d2a45fc6cd81010d661afc9898dfd1d2e0d646d6517f86fe3e04070801d002e049c03980bd15e60d640048e968d4732743518911818e37f2351cc9d0dba086c0708d551f02244472b802915e60d5c351839922fe0d8c96d517f9aaa244472b821b193a1b7435183991f020384579835702021acc35f80291d364b6c1ab802917da2fbc1ac8e971b62433c9898d9a8d473e040708af306ae040435c86e50d460254006819b09ea150236ecf810436355401486dd1d36111474a8e9d06f20c941cc83b11d32032c1b38f888dbb086c6aa8e9d06fe00a45f68bef22fe366c093848d0922002423184c509aa37f474b90cf1d3e3a648c383d306b63a541cd86dca2ff00c40708dfd018e03fc020837f00521acc35c86bf036e4c4c74b835906b63a549178e98843724446aa871504351e7e1de8e9c8e2b00c40708021005237f40a681591b92327474e80f125f6366c02087151f4a3a6c9518e950f3e3a641b081b70d8a044c22692a1090d1e7e06d83b923021e7a7d2c44525ba0ef474a421b9aaa00847d28f971b3637f40a681591b92327474e92c31d364bec10d836706c63a6474a83b122fd086e020803101c2086a97dc0bd019e466c1dc8e98a58737f4018802100524a8c74a92fb1d2e4c0c04f806725854c162268112a6070d641cc83b9215e033c74c52fb81c24c4c36086b502054b0e24892a189ae41da10dc1b70d72040a108c2110aba086a7d2c7151b363e5e07892e31b911c561bf8e9b06e63a5c1ab80e126121c52488c9111bf93e0601392a0922300a49878d551222366c0788dc9029a3e04070801d002e009c5f68bef1f2e3e9474c837d00e6049c08a8e9b088a4a8457980c701824b0c64e52a1808a010c74b92f71cd53e964888d9b01e237246aa80cf234a3a6c093837f1f494696067814d01c246927cbcd551222366c0788dc9029a3e04070806b00ce02f47cb8e991f4a3a6c8d2c445099a496a7d2c9111b362fb45f78f8101e6355401880270012123474b844d08c601148678e9f0d2246947d283d30e3a144c19e4f97817a019c03580f11b92053407080d71a0200fc57986a5888a3a6c3528e9c9f0324446cd802906ae4c0c74b92fb1d2a0d8c1b08e9b1d32049c23091ab255524466aa802902224c1474b837325f63a547c083611d32244468083e926160d3a488c3631d3603841b08e991d3e37f448893130d822fb45f78317193a08347cb83e307ce07e60fc856c9f2f005c7cb837300524a8218bc077062d24461b08e9900a6035c06d8d01193a056403b83170dae1aac360817f209612cc089431782b2014c81c86b5012a0c5c4884f81a60a3a5c6aa804100623e0498880bd0d221afc9895311808200c400b80291f2e4c4c3629311036d4c4e0708111022611347cc9078a62337f41b980cf01823a6468083e925430d34242842e9f034bec74a8d551d364c4498984f5088a4a84190871b0d7a3e02950c0210732027c64e839b1d3a3a649508ea2a627010401880bd036e1ae47c05311a60a3a5c1b98111004e06ac1328fa52617148483c53059aaa00a49828e9b26164c3e2828e94a61b032c74c530b9f02038435993098d7e4a22982d3031aaa0dfc97d8e95258e4c142a052c78222009c83c8dfd050a06f406092c6a60b13d41828041022200c4013869100aa1c7438d831d07324c1498481c120f14c261bf851306764c1e226848ca60b0dfc088806720f20a140e081bd1d26144c11f83391a020f3c1ea842b1d314c0e1ac92fb1d294c0622a8e9ea5ff0ee474e52fd8dc60cea97dc0290a091c56020802106fa0de474c8e951cce1c5464e52f983f23dfc04f52f78a42070290cd21902fd4bd62288e9ea5e7132474f52f182a64b4a977c37906514bb61b98350a5d70c3c0d552e9877a027a973c37f09194b962278e9ea5c705346fe52c7a58e3402970c3990736027c64e52df838239aa96ec44525b70c9474a52d9860e0db419252d786ee122296ac0cb07360252969c07901294b4630a928ca59f0d6c19b502da05a044a966c55b07f54b2e03b92c9817e412a963c23f1d254b161b8834ca587421468052c181e2048295fc07d257d227e1b0839b02b2228436e84b9113d4afe069809ea57b059c89b52bb879e0fa474b83052573115419b52b781d205b408f52b589b63a8a959d18505be499a958c5a50cc94abe1b08414a55b03ac93851c7808a471a955c017003a01ca0c5c18b04d5005600a801b00e54aa67d68108a54f0d6c1e98414a54b1e543b8901ea5470ef419250af808a0c1485752a186fa1364218529f83c23a2a94ec30720260d3494dc5a10a51020604080830ad94a661eb904a8a0b0de4282529787aa412a579c03115e54a56018836715e54a4e182851506714a460b590a8a26f049c89b43e587ca0fac2b6528f86f6136c218528d8b4a199a945c2e5037946de16291b687db0fb41f7856c845f08bc11c856c8e2b0d5c03587150dbe0e6404f528988a6044a93bc0e501fd1aee1bc86baa4e7009405c5271825204227b8c06b1ee149be0c1819aa4bb019c035848ca4b7) (ReplayFast.packedGroup 6 0x3a46cd8dfd008200a407680ef0702033c3488f171d2e03ac6e48719193a007400b80d306423a6c0948f8186e201ca190c0e1013203a46cd8dfd005203b407783810082033c34886bf06413c5e04c80e91b36038435f9301022536c603d92968fab00a404c80ed01de0e046fe80cf01d2366c02080e11b621a4435f87d502263a5c22692891d3604a49734db1805200d40198e950a0a395a3eac09901d2009c97b907887030d5c1b4835b1d420e0474b4719829e00bc06780411cc240e4943438197da2fbc1b083671d2a3a6c8c38db10be506ce8b48113079e11341a6411587324b4a04ccf81070203c46e481b31d42026474d8d551bfa045474c8719234a3a5238cc4cd01e237240a680e124b613340788dc9029a00c438c836d1d2e471c78b47199d3a13340788dc9029a00a496e8fa50732327403c869f8d3e025208acd55070203c46e48dfd029a3e040d98ea101323a6c1b5803101c200a408a8c9d00f21f541ba92951cc22bcc81c871925b94a5600e80170052011401f8e971a020fa406b834d022e01ca3eacf8103663a8404c8e9b06d635540708e95088a1f5457941159aaa0e040788dc91bfa05347c081b31d42026474d836b01c2008400e801701b64a5474a844515e6011401f8e971a020dbc1f48073022a02da94ac0db25293e0604c8e9b1aaa00a47c084451d2a3a746fe80cf018e3a6464e83751f493e067c08e97070206cc75080991d360dac6aa80e11f2e4b9423e52b5a5ca3a5a950ce99019e37f27c0c0991d3635540148f812393111474a8e9d06da4b647d283b1261a32727c0c3811aaa03847c08f9702013e060d98ea101323a6c1b586bd0e9637f497984808703026474d8d5501c2366c1c08f811d2a111497a91c89f030e046cd81b31d42026474d8d5501c24bd46fe8f81239304048e486b29f030dac7c092f500824a827c0c041006203841ba8e99019e3e02950ce9d06d600c401492dd1f4a0ec464e8e99018e13343a4c1b70e9211fa3a2c3b11d3911f6080874508f94a560109198a45f144c28a92de8e330e6404a43819b3601040d980991d36355438c8e9708a60e046fe51ab876210c28ccc3b5013d3ede64e850fa5d23a721c0cea11d360dac01081590dba143c64e8e9d070201ac97447199b3606cc75080991d360dac6aa871906de0db474c8e95088a4bd474f84c708f61d0e8e487428e33366c02081b31d42026474d836b1aaa1c642268dfd0a1f00c40108029029a056436e8dc9193a3a7474c92fb1f4a133428747199b361c64014834d008206cc75080991d360dac6aa803100421b1436381b70e9602f474f84511f6e3a641f48d01017e327497f809e9f6f0dac3e1c4c708fd1c666cd80991d360384190d2f5022502660d98ea11aaa00c4070802700522fb45f78dfd01323a5c1b883211d32033c1b487191f2e05646cd8c9d00821a4481d86bf022611341a683cf20f206f410e80a91a0202cc842471983663a841908e9906d237f406780991d2e0dc46aa803100521c641a683cf1f6e366c07881271b924aac3e191819a0200fc8bfc67922d13ede067803101c201047c0c1b712231ae407f4719819e11846cd8e9f09961c623e1cdfd019e355401880ab1d3e132c3e186ea8e330104375c1b70a4b1b6c0bf432181323a5c1b88dfd03660084014832101ae0fa41a6834f0172117c2d18529047e0bd474943219aaa37f404c8e9706e2007400b8d01064201cc95a8dfd1aaa049c6cd80210dba0384243844d228d0c8695a85251b36036c64e807700ce030401480210dba0dc407086eb079e0d34226832102251bae82586ad0d863dc422687928a4b019c1b8802908c246aa04cc1b31d42355401880991d320dec2928d9b01e2049c6e492ab017a035c8e38d010d5a45a436fc3db1d3d14969638dfd01323a640108d550a4a1b760ac8c9d1d3a1a8e06d867c813302640d98ea11aaa00c46fe80cf238e1b643518d9b01e2046c6e4814d02fe131424346a3808a06cc750835f1aaa00c46fe80cf0d221afc3514525808a06cc750835f1aaa00c40db86b90637038407f409983663a846aa80311bfa033c8e386a10052149403780670dba3a5436f831b01311b7e0ac86de813337f4067802901321b7e64e92a31d391b766aa8031008a06cc750835f019e398438b80210db914966aa8031008a06cc750835f1bfa033c73087170042149495583771d2a1b7618292e1063a01140d98ea106be355401880cf036e1ae4348871d01c200840138bed17de13dc72b80ff02b2327474e908525f234041ea8fb7252639aa292c04503663a841af8d55006237f406786910d7e471c36c806b092214946cd86a3a6021e4a349c14d02fd14962628dfd1aaa3e5c0bf431b87320c9210dc15300f2032c34992d483671a8c7c0821b1aaa00c400e801703663a6c1bf8dfd063601cc24680bd01a6036c2268d011d320c843c98d9b01e211846e48e9700f60d6c33c929686431afc36a817f098a124218dcdfd1f0200c40708027024e366c07f86b30d7240ec35f931305ea3a5c7499079258e06f40db821d047e340405483310f2506ce3518f810436355407080290dba040435986b90dd61c64488917f07321e7c74a836324b21b7c190831b1d2e13d400883730a4a14f47358513036608746fe80c1019e340474c83e924cd45fe6aa821b1f02))))) (q (q (q (ReplayFast.packedGroup 6 0x48fa38ac0d708511b8631390308cc3169c17286608dbf098c13290288dbb0e141ce46bd84a216d2353c4f109de17b42f084690d4b0dbc1a7467d8c4a169c32f85e10ad913d62c88226890315f441e447b8aba192a1c0c7b91e9643da19ec58707850a0e86f83c8811f026c0f3808e841b348478f83d51e2907e61b0830507a64ae2080c3f320264b647d185a107ed005e19292d906120fc2008d0bd060e3a42001c00300e201b4008844d0f3e004422680171b3603a46aa803101e237240018071005207e408086a525ba11dc74c83991d3a3e9464e80cb25e21a8435386950e72011420a90791d2d07e61ae82831d2d040600892b50022113400b8d9b01d2355401880f11b92000c0388029069a0f3c0fc91810052000c0388011089a0d3400b8d9b01d2355407083e91d323a7c263820d02021af43a58480841b005c6cd80e91f2e35520fcd2a10052000c0388011089a0d341f486e11a01026610681f880230cf474a838101323a6c0088e97002e366c0748d5501e237240018071005211ec8e492dd07323a741de8c9d25e21a8423ec6b724ed11ee19e8e950702026474d80111d2e0a0c00b8d9b01d23554001806900e2038408086bd0e9611ec2628e9f098e3a648d58e9c8703005c6cd80e91aaa03c46e4800300d200840a98fb6867b005c6cd80991d3603a46aa844500223a5c14180f11b920384971847c8133004404c8e968507005c6cd82831d420dac0048e9a850700a400b8d9b01ea03cc1c08e9901d2355400180e10396073c7358e5701323a6c352810303a71ae437291548133005c0048d9a8023005c6cd800300da01c40148bed17de00441ae835906be3a6c74a8ea1230e123423190ce8023005c6cd80e91aaa03c46e492e3002e366c0748d550006026473581c71cae03c46e48071005249dc35986b90e3a1b9474f81d3066e0044182819b1d2a13d419441d3808a000c0348021079e0f6c680867d016d026600b8d9b01d235540788dc90006038404c81cf03a649dc38a810283a7000c04c81cf1cae1b7468080690042011433e80b7016a16a41e7832f00e200a45f68bef0d661ae438e86e5066e49bc182828309ea3a547498327047a0e3471c83f081331b74680800300d20084022867d016e02d42d483cf035a005c6cd80e91aaa038475081d30a2a0cf438f86b501fe005c6cd80e91aaa03c46e481530132327233ec0171b3603a46aa803101e23724001806d00e2046c74f8dfd029a3a7433e81b70db605fc26284c909123a6a33ecdfd000601a401080cf018e19f474c46dd8dbe005c6cd804501d2355401886dd00220cdc38e86910dc303046fe46dd808a005c6cd80e91aaa00c400187d5067a0cdc28a83051d423a540e78e570dc2000c0348021018a02fc36e47d5802e366c0788dc900f601140748d550062000c03480e100421c7c38e867b0d220c1406280bf1d2a1b7674c91991939005e00b800300e2113403686dd0f3f123474d46838d0614da3a2c34d25360d4207cc0f923591b7697a80168a1f01dc28746a5800601c4014844525ba1d1474a467d8cfa3272287c0bf01290c862bf850a836700440cd4115860a4b3a077c3d3259d005e00b8dfc8133000c034802117da2fbc97c8e9c802f010401480171b9203e407b80eb1aaa00c404c8e99019e0e046024099802e37240758d5501c2008436e81130d821ad40808321000601b403886a4802f038409681130d8a1c8c00b8d0101de3a6404c805303660454190c3211d2906ce0638c9d0222000c0348bed17de008405c80b702e6090c11e91b5013d045695d8e9e813303bc74c804101c2044c3628099002e3404001902d098a0c8474a8035036e0d6474b83e923a103be02080e102261b1404c86c12072000c0388029019e3a740768e952546327408a832481db00d41b081b68133000c0348021005205340a78d55193a3a7407680ef0a1e027c74a83b9006a3a640678098802f038408986c50082000c03480210052030400b814d029e355464e8e9d01da03bc287809f1d2a0ee401a8e9901330e040db401781c21e7c74f40039bfa02640758dc900063a640d98e9b002e036c64e814f02523c5c3ea8d0101d2366c0708e9f260e1e7e03d80c122f64624257902c83673c5c6fe87d51a0203040018e99013203a46cd80eb1b92010407080290f3e3a5c74e923f1d2a00d41b192590d221b1481d81b2a0f30f3c1a6479f9bfa1f5468080c1013203a46cd804101c24a2436292590f3e3a5278bcdfd0faa340406080031d3202640748d9b008203841b7837b06ea3a5c74d8e952512496436247d580063a6406b87d5193a4bfc95f47d58132000c74c80171d3637f40758dc9018e053c3ea92f302fd005e00e801702520dec03947d58f3e3a5401a809901d2366c02086d90db61a5492c83571d3604a4955479f80063a64190c029247e3a72001cdfd013203a46cd80eb1b9203bc076802100520e0438c8c9d064200d474a800301a6143a001c32100061f547508029013203b407783811bfa033c0758dc9004e34043cf8e971b620f543568721245e0ce23cfc321006a3a54014836d064a0c8401a8e95013203ac6e480e91b3637f401480ed01de0e0438c879f19390c86014809901da03bc1c08dfd019e03a46cd80eb1b920104013869120760c846808c5b043a06f483c43218132) (ReplayFast.packedGroup 6 0xbcc17f8e20a6e315fc284521981ca48627d8cfb102fd112e0188035089544ee2cf861302fa14a4164913a8cf30da433c533d826a0adc9b0480da67a0892113c227101a28329b7c13515d92036113880d26d62c3a9b1cfad021920364068227148a29b447682b726c62bb29b6c4010db916b618c85fb09d20e1c2ba86a90e561dec82485ad07394dae24f91b6a6d30bd47025367859a076414c5365856e4d8e09a93550eae1ed49b0c2cb21ed1db63b683a28f070adc16681d926c11cfe223873f0f054d8609a935526bf1c1c14c535d87b23d2c9adc49b26b3154414c535780fe05229aac135263148ae3b78f6924554d4e17c82ff1c354d46067902ca69f03e40a4534d80da15029a3c1a92672009471d532fa4824ca68e58172a5e714a4970852ca5b7054c2254fe185ca05f2113d3290cd220341138a0a8a3308947f08518a223044423942278cd24d1c58586210c4a097411385a703c20b940be8667160e44a4302861509d6162c5808ad30bf615c4298843522021e543c587710b6a405428c422785962c2c4d78d8703b216448888b070b3e184c96d88350a5e23ac15b900d0e061c147dc875d1fe2089c2da85bb014215d4535932115d64cbc54952db8b2207641658b010ae24b6c806870321ff3ee43ae82250b6a06b487f52db856e23aa888c59103624b6c1128b010dea20d47ee9110a253439441a92f322514d2e2978834a567098c95953498b3e184c29453478cd2290a9a2c5a526414d0e1bb8324a68310dc1c4849aa567078c9595321871a4c82894c1e1262a161c0f084ed21ca06a4894531589da1604872931526714cfe1c48f78a67b06b4294533787ee0e0c3bd5331804a4cc2185c30b266d4cee2118328a673439441a933786f20c92530c5750ae2298299ac41d26670e341e453318052052a88dc60122354cbe2ce905f07ae089a996c2d106014c966af8cad02b2385a406d32510194cae0af8e1686130c241cb5325a64a0b8c994c66912b54c9e0f28261057e0ac2992d0cd0cd2282a866c2bf21994c8e1c4849c9cdb163c7365321883a0fda98fc5e50ccd0efe1d683bf0ad92036406866c89fb17ec18c84fd263310dc98d52e38d521cac843480d8b0a0b0c0f28a0d04c243342ff82b11d2a203496e92e301d609ea971c12b0b0a050c971807f046e085a406c1e504c20ac498c880ca63b056c0ae8c6ea6370e1c24d531980ce3a2c8cd8216a62f020404f51f19c7601fc10c44fda3e213f272cc38d1cb14c56184856ca62715542b083c2a623160c347447b88f60ac2987c5910b693fde0128ff6a61b0c2419252dd85be4b72985c49b070615b2984c0550e721052983ce051aae05346e5468386d21a0a981c04d069200b280ac1ad20294c0621b849aa5ff01240238176a5f74b64284837324254be603380b886230c4422152f795da2a5425c8ad49f5f39247d78472a427484c29f85089e8f0f141e4803d2021142e2858f470a214bd62c081fd0a161444979c37920814b9e05981749cb316a472c47a383d60b7c1594553870e154c3bd87b50ea61e8a858cc89087212ec85887b8a5cb1df43c34e95893e3a52971c6230b0a15b40468142a5c30dcc2a050cb83c6432a96fc2cb05a6289296ec1eb1f554b6e2cb825120c54b1e05583f2823f03a408f52b9832a4ae2961c60b1e763da47e092bb8a9a403295cc5770bee13ea35ec5910d794ade01d803904ed4ad6016804d22f54ace0d18192a54b4a247bd52a38bee2ad2831c1b120c6499a950ca21117e04d454f529d857207648309299a032403294bc2b90c5a1e9c7b482cf0c1640342a690bea52b0dcc1a646c984a21b22949c5970a621af2944c023004e050a943c61d0b36076416d877b0e061d4c14e85d1093549fe01181e31c753f6e2c281e51fb542fe85f8fc0a4cf14c47e84fa3856e3e8a8bcc4eb25493a261bf8e88a28b13bc8a250d38ae6434a1b6c57322f100461b68010a15f0d6485752598aae49fa487c2d3121d463e276918ea31b0dcc8c650d7896a435a695c04d1a553f3e3058fcea47f019c8cf47c386ba1f0a86cc5f921b11af62b986bca05b039c816514180c24502882c0e9220924c61bf8930a2f7167c8bd4db1818a36c204bc0c9012d48be0629296a3fb031494c51d186ca4a4a8e4c36d2539464e05f919289ff0df427f4bef86e62fba047c391011d46b606992b2a357049495b46bb839e1aea0e5c1cb25ed46961bb92a2a333053c94346ff8b2a1bfa8a7c2c3229d462e05f918aa2d703148b5516781a2459a3c7c1c90f1d1e063108780800f00fc003434386da0d0a8c4c0d324cd461e1bb877282fb184c0be50e58c02439285ec36d217941c61b790709f6b0db47da51818b5202cc1264fcf85b247f47e7517b8c2642ca869d0d30df12fb61328beca2f342fc37c5129a3b60eb410a50df8c9a19ca83cc135093140c616291289f6f12f424c4fa58a8e12627d1c2cf026a47f414c4f97885a195a78bc5430a92460a78ac1e121653a6e1bf849086430c9419083289d2f0dec2464e958b06192a749c0410d2939ae27b926e814f003c0534e5787ae02a271cc37922f11f0e22787c29b37158c2b583fa9a43036c1dc919a9a0315542b18212993b035c05c408b811a022c2b64bef8a3a0f9c1a74bed84c600b241ec1d10a811f5606e842a8dcf061c373479f860e)) (q (ReplayFast.packedGroup 6 0x413a579c0e315e5449e15c9126a85f0e1c3bd454588721512893cf4b0d0a449c80653e989da4fa29eec5f927b90c761b2831ca65705649954e57818a395a8a0c059228144762fd911ca7bf181c9ef542d8c2a198a844c5f92111448e3119122a09317ec8244a618ae62982951c5fb25453f6e1618fda9fcb189c7f2489f8996227aa15c0690a8150862bc94209ae335c4726479786f610a2293c6130a4d153e3a887570f2e1ed42a7829aa853197c7cd8662a83f01bca0f5427831a0712a12c15923254e562ff90948afb15f49ca542186325082a11c0670851438603590e09ed702cc7b5542187fe1b72a0fc067085550762c784070b65047609390cf0239506e18a852f212d451e0719146a813076414a4e6d8aea39b285cc2b9217218ba477c2b7057223ba86fc617281140c62c290df206143de15b90f6a833078c0de5417856e224a896cf4b07b244b2a0ac4070b713d8e25b8f62a80f10241ee4d2d82b634b2896d12d09391d2e310859b03b21dea374c74b0dd14fe631193f8a78f501c25e93c6a8270e541fb54118b0a40c2a06c5a92819503e3da87c10e0a3fc421c84bb0cae152c24e50f7826a43daa06c0b3048d502e09a931aa8130d2c23954078b3212f432b53fd8b364ff2a02c25d252f0b6494b54039aca353c0a8815d1a76466c638540183c2091a100c4df1d2e13820f8c1f1040215b29ffc157192d4ff62cc89888e7f13a418c873ea7430cbc9d085b8a7c341f480893e100590c8e2bf9011064600b28ffc1e523fd4fee8e5846c86470c8c1e152b9849e4ae410953f98b52448a9fbc1a921ca0ef410851f58b4647d21b6c58d06d94fd608c84908c5715cc315469989d21a648684313868a0c4a9f9c1191d354fc615d937ca1a71634869477d83b21df2914d22905394fbe3c6842d19114fb62c68c88a7d7022c0a453e989de14e4627518385b6166c0ec91828efb16741c2877ca7030e249c053e7816605da9f2c563042d4f8e8c48174a7c34c0c1918312a7bf164c80f492d897624b286ec3d90d0a43749805083a106417a9eec2bb0c5d4f6e30a85f2a7b318f46de53d784da17ca328c599070a194208fc125023d4f561a586170b4242ca9e6c2d527991dfe275859703621dfa805d00b1f9927f621693d2911322244fe53d3897a417a9e8cf4d26c14a5e78b9296a79f12ec3d053cd8b363f029e5c449060106fe0e381bea3cf479c3d353c9857a18ba9e3c42d209d4f160bb8173010a02e28a4c59b05aa0af48a48fc09233252c49c84bd12314f0e1bb8490a78311b4235843f069d4efe72882ff1d894ef68c48170a77718942d38e74a37701ac8dd53b99ca236040ac8cd2a76f0b8c3314889857a22229dac1e505654a660ec9298a76718542384f65826a3d929d8d09902254ebe172928ca75b022c9a74c7982be31e29d5c2c309014ea61618f42a74f46dc33a4f659eca44829d2c34f08d54d3674d837f26994e8e17090a68a4f167c29351238b0a04ac891530f84a24c3a196c37706594e861fe83f2a73f185493d539d8eba1d8a9cdc5fd273315f4288539784a216442dc5395807a00ec2885393895e417a93dc5a724f548660a69218a72313ac2ca83890ef54e3e1278216a5b71e9c3b79319086e1eb439e87af0e564b6c1d1533b87924cec1e545458572186c165825d0c2215129c6cf69270d4df612e85f926f94e2e1b58748a713107426e53878a9e173c14a537d886a4df218ec4f706394e161b48694a707054c648537f86321b729bdc5a907ed18a6314866ca2030d8c3a44e59883a3962157c1eb05be0aba113c12d2681068611386290cda089c0d0910105960ae42fc862f0f5a1e9c7b4937b135a169c4ab82e50cce4dfc30a843515994a6694c862ea70316743bd5101844e068416591008a2f0f4c28b46798cf245a2880c5f9057215cc31687a71ed24dec8809381057217e42b9862d0f4e48bc3d6937f086a266c2d386670c2a2af29c0c2b90bf215cc31687a7245e3da49bd899b05ca24fa880c5f9057215cc31687a71ed24dec3d6861b1102169c12e887d05ca05f433388e70c2a440421a88c8a6ff05f430d825d22023d544d486050b4e199a9bec6111ea94dee15c905ca6d304d49a0530b858e085a917cf690ede10dc09a935a8893053422451298096013429650158ad608520d0c1a1102728fc4098f3fa19a281a409c2e312ad1fb61c383a08343089c0d085f90fda05f42b9862b0f5e1dd43128a3d0b16183c4dd881312ee169c0f09129147614c47e190150ded204e3ae87750d7a499c297883514751fb60d0865d0cb628cc3f6897705ca242a3f6c2c90bf215cc31587a70ede1ebc3ae87751f72205c40d82510b221af42dc852f06d226ec41a8a3b24ce28f489d8529018a06b434a82250d5a15440ed904b07ae3cfa3f4d3691d5106863f490cd03ca15cc2fc89f7034210dc31587af0f4e1ecc7dc87750eba1dbc38888910fda25b42d386250eca447c09685e126151fb615e880f102615cc128859105a21af42dc8369060205e4348817d2076280c30781b1044a407c11481db245d1fa617182e111fe0b8c1648573098a09442c891bf0f5e1e9c3d9875d0ede1c4435e85b906d224fc3f487ed10fa241415e9327060204b40bc931926824c229bcc12d264d4dde2c0850ca6eb40f40bf469f80f2031c0a7869ea6e7) (ReplayFast.packedGroup 6 0x4aca088f771f17068c7f286729eb301fc0164f39a1aa126273dc5d10b92170c15c929691df05cc0428176913723bc44d82bd148d39de0bc803b007209f2685c5a109de05e42f9826317da0d1c7b590b295ff05e413c4a6b83ca0afc7c549fd8cea02924a9c5d10939225617190cc8efb18843be48678ad60f0a406c4b921051e862ed85d5090a0464236464f8ede431a216c42d0c9d1db61a283f08ed70ae444a474b85a63d3a364c2b911311a6674e8d0b044239da345c1452336079410b466b85b225da300c0d9233517fe37886530a9a45b22ebc1d92701124e84e905e86db176c2ea8472851b0c643b6911c830b0a34197911082f30614572836d02f217d434544478a62254a1b6c1850bfe2baa144c47715a5087e2b88319088e42220c2c179030a087c1448ab115ee182ca22428982f2061410f836d0aee18742fa85db092612c425e84bb128e2a1c5538ac3086e4fcc8688af50f5e181c81287750d320a247e1449382f2087c1b690d10f4e3cec34344498c161e8210fc18502f218741b684e90bfe2ad45858af90ae21634258849314d611245498389080e4e4c85887531fe22b4c398875d0ef61efc1ee941d043e39ec197852f135e47d458344938ae20c641c38fcd081a1daa224c179030a17fc585836d0c9a19ac30084490a722c1c29884a51e6d11262d08179030a17fc57c84b116160db42b88ab5086e17642eb85d520d62c2c2c689af1b0e0b5437887bd0f723ee43ae83d9261e12542978551101906160bc836d0bfe17642ea8449030a2ad458585710b1a124c56986090976322480587bd14d63ee43ae86c9160e16843a589af1b0e0b54987852f0a52405c0d68fd314851d2e2ff8e5912b51b261b685710bfe17642eb86c920d626ba249c36d0bfe0614585857102f22ad4326866d0892124c3a58a6b22262c1c303895b1cb226bc9878feb27991d2e21b836d0c0217d42ed85d50632422c23a920108d214e41a18f0c892714bc2989131160d06160bc836d0bea15dc3a590d10f4e3cec0c2902b14ce0c6496d88e8830b0614224911302f20db486887a71e76124c4ab8b051cb2181c9e689ac89270db443190d0830b05e43a5886706da43443d38f691e761dbc3d7875d086e15dc22484c509d217d42ec8acd030a163449a8e59132e1b242498acb15fe28aa433c609279d0616566818514a51d2e0bc85f515621a2e16990d289270b6c3a58fc10de2172c2499228889305e41b685ff089205e41b685ff10ce2a4c25e89fd02f20b4c34548678aee3e4c8688a8f10c71e9c28bcf3b2055112655a90b514dd08ae2c686f082f308ac2248179123a249c2ff85d528a61cba224c179127e05e449384490456145c47f85a70bfe1754a29865e8a2f249c1b685770a2e43440ec87a712161dbc113c227264d1ea629886fe8dd3101c8df87a91eb111260bc85ff12b5111e7fc936c830b1eb439e87af0d5210dc30d83190b5a44748248447030a14d40cb86e908fd08ae4ae8179845617fc587817913623e5c52282b906da41843d382cb11da2adc9178aec82f308ac58685ff161e0db42b8886710c62adc2fa85d90b2209442248a4502f22bec8df86f70f5e14c43ae8b09272e10342038a6d152a2bfe2d090168cc311dc75f444984a2164430d857109d20ae416681d920c21ebc3d38fb90eba1dec7b49157272e4c3c9b380c507a214d48bf417984562c3412885910bfe2c3c1b68571156e19b42fa90cd059223b49e486f70f5e1eb43d387b30a5e14d43ae873d0ede1c449cb853116120ff4262886710c60af418081790d2a138c39a84750cc22bb421b84492681198654a841522620c6486c8ad484570db430085ff0bea175457f822b24f6068455a8ab113261644128929d14460b8c0be92470ded145e30d84e927021ebc868422b86da18042ff85f50baa198439793b70cc63d1432f82c90a7216241158a93151e44344c3422b8456145c4d78d8714862c1c0ec90628a2f15c488689771352183c89385310ee21e2479c85170b654436886929d147944362b886c90f163f74933422b961626b451f8b050c3615dc15c81d9221a06c4115900c95ff0db42ff85f50baa19d457f872f26fa2a3c5588b0b15ee12bc21b8577240d4df62ea866106da17fc2fa80a515f226842c882510dee14c47a28af495ff19d457280a515b51c4e1a390b286db1804a28836d057a237a1b6d37d0c022aaca2885ff0baa0db49ee87af0eba517c578867515fe1c4c2b989a5272e101c5449205129d517e32681a1276e253a1b6c60128a217d458182d306da2bfa9bed4510c0217d451d82b926fa2c0c3059404a6fb1804a288a3b15564df446f53dda8a217d4317537d85720b2c9ee937d0f4e2b1c7b4894f20ba4e7c4d2545d9f7a4f22a2dc1a11e890dce1b981cf0a814fce898920127e6437aa2cc6751e894bce37381a725e5515e98c8fbd211151561a28472a8a7068433a54518c0217fc5804f9785be4332327c599097a193a3c6c4bb1f2e1e324c5c58f0b22262aa27c64d034151362988b00a8970dc41a85449870e42c2766c4b50c123b32a23c3890b3242c2a22c4b10f41510e1bd83f29f97182c7e55441a05650fe15e914ca87b1a14318543b8cd24252a1cc34b25f550de03b80a2a86b035412c54339d7e35642228eb2a1b7117c1f941eb83d6436aa18c4390972))) (q (q (ReplayFast.packedGroup 6 0x5827d7cfaf06d60da46174fafa2c230f27d1c4ed09e2488a7c0cf81189d3e5e60a84f717a53e065f5851518593cfe73e87a29e7b48945ad4f1b8c7a19b273ec13d027e3ff26e2c37f1a17074429e4ca78d0a418261fcc3f16e52f5e1108bae972f0ed41934b6389de13c42308350961b2f2c27b8bde961702c41fb4b09a49a310a37bc58b0bee1bda581c4ef160614c45844b0389da2c0a582c5b117f52bee074907a95f34a1493a4af7a49e310a57acbc516c62ec2578cbd709ee306a572c3c906552b6e0788b96959b49445f44ab1a1c22a3e1bd842e8eab0dec3aa48db91b61ee2543c5731f25299e7288f2709963cd251fc365213128de1bc8016940f388431e8e0c93f739440ac814f1b02467c6f449ad8baa176c37d49a18aaa4b324abc41d07e523a668f83db1e25204e7948f1b07aa349a3e0c5a5071a0fea3ddc05900ba123a3d5c59f0c2644a23c0c38921611dde1b8837b07e11cfe1b8827508c200a41a6470b8b02069493f46fb80920134239468f8bca3eba303c5870d1d061630381b11f760b743de87bb0eea1bec0c293de8da74fe4174468d8c7a19d22e5c04d1f010ce62ce82cb0362152c3b887771e961a3482e82f91fa508a62c2864a82c717ec39f416195ca08a447484c502c22c3433984b106721ee41ec8685146e2c2c3c0812d026a453c51f416191d208a40bd84c50b9612bc2568a8f12ae2b342d2939f20ae4b449d989ad0cea0b2451f8135056e43dc3828f690da61c2c2c2816102c60c0407e8091049e281c0bc82c5219609dc13d821727aa1b9c13281e7160a05240d88dc48b9723a42e587c1147e04d43d590f68f831f044d682e11e7d1f0640988e9026a0adc9b387ab8e0a3fc43c0d1211561172e2e582cb147d172e1648f3e8a9b1eac2a54339845212c43a540a780aa1a5439386ad014e0ce2114c5cb12ad088e114854d0445198e2cb90248b9703d447489fb147e2b9409a82b70cc60b3c2e587050f6a3fc43e08347159a2b9409a8fb7151e1e04533935515611e0688990231609172e1678299052e15342e885cb1f824d743dc466393f628fc15b8ae5026a2c343c086630baa18549b08acd0e0a1ed421c8ff10f664c6c533943b150d1e064fd8a3f15ca0b944d68adb14ce1e045858669272a281a3c0c2e5135a04d43c087b50f660adc4d04adb95ca1e0c5584a8793422c2a4fdca071f2e27ea52dc2c31fe527ee5438a5b161626b47dd87b907b227ec572849f1562299c98c812d264e281a561c585058639f2553c12d27dd2a1e58682e31e7d296e47489ad05ba166c30591e7146f0af44d049fba36e281a4d0d0fd0c5d251e1c4943120e60f8246dc3d91f6d21360ac8ca6853b12ec21c940f225a0a743dc854d0cad198e586866303422ac2380c43926451b861c6937a8b930dbc1a840f581ea2b6a2a5c60d1e7903d637085c9146e236c09a80f515f6422c7f88aa7086e126c2a8854b1f451b8607a860b15f512761ca80b107f50d1e16784bb0c1210e415b8135093a503c9ac40f5a1aa2be42c280f5150e422c7f885c9146e236c09a9341154d03d64a385a521aa2be457b812b15e2188c2e48a370c423f8412e80f5134241ac9d780b303c20b949cf918114b6181430986e104922b0c0d6857515ea1e2c1278439274245e207ac5c9146e2bdc7f090e92092169431081d904a203d452d85750efe2bd430990ff0e06431a07ad0d515f22bdc12885c9146e076410e825d1fc241242d2812b15e2188c310884d10920e3485a856d052a40940f181e70e061c0457a8fb90dc245ec4fd84f5068e05e468580a1256a4d3c07a8170a1d3435457c90490b4a2bdc2e48a370aa2151c1c1854b27f2268412890b520ba1c0c7dc875d09ea43a42dc4af1a1163fc42e48a370b862bc48888a5a9fc316442c589a11fc22bd2578d0d515f2188c8458ff10b9228dc55385fb13f62bc427688db026a4d0454385a5071a15b48db90e50352078441a82c5077a0ec410883f703a250d286cc6210c5a1ebc3d3938d0bad43564a390d50b9228dc15c914b0c5e43643d38ac31ed244328a5c5f9154d18ce319829a9eab17342e085c70b9e3d5286cc43921b14446a0588daa21b4e7c82e89a0a1b3172451b904922dd14f627784ed0a79435657b8afb0b1a15cc2e48a3705b2182c7e087b90d0a236c2e491d7146d3d0616c8f40a18f43dc46d50b58b9228dc15b88daa16715cc316509f8f7e1c1412e860b23ed422e38288db15b6172499e8a368bff3fc43df87570f6a0b3c2ff50638a5a14a41869294a09317241658a36a04b0b5c82e81b120a608920f6c26703da0aca7fcc17904f53fae2d286750cc93cf62ca8f3c9f6f0e247db4f8b821a49048a546e18c2a184c561921f15e917264fd884d109205e41309327219a0afc3708a5b0b0e3e3c57885c9025650447c591ec9f1f0afc130909e8b932b6c57c86e114b6161c57b9327025a0afc0f286270bee43443d787a70b921aa43b7849b0a960e245438f9f15ea14c495c86f68dc31b8456d45c98f4e3cec3d7877515ee433416482bf04c205e421985c91f8a2bec9d18f8f1342499c57a46e195ee43341649327025a05e41c38feb0aae16142c08af915e217dc86887a70ede126c21984390dc22b0c30a90d315f53fae993812d1fd62be4a2b8aa69fd705e415f8399264e4334130884d1092) (ReplayFast.packedGroup 6 0xdc7fe80e105160f3c1f488210bde17843c7855f0ace199c0b982b3160606fc18d8b6717c22f4c0a6867b0dca244233dce6b00150c6e023803700fa3ff407085370f1e13b40ff804f00a6002c18a83050cf62d7c586814d17d60c6c359871d066e113c56c84db17c50c6e023803700fa0c6c7fe467b80160c14277851523a228f438f813705b22f3a09bc00b006a13b4277818309ee19ec09b8adc904317bc29b878f009e002c01a856709da13bc5f38bd9174e2e2c6148c4b03060c1427b851523a2253456e871f02da19ec1598137147120361be8d0a851701f402380371ffa0384351828a8f870c1419b428b8a6e1e3c05e8be50ef202e411a828b18251de6088805300160f3c1f48b81184e044c18286c50e460cda29bc0cd019e2d0c58f8bf300fa1a8c5fa437981ca496a195c35b036d0c9e1af81b681d30bec601400b8016461c005832b06f2342c00580e906560de427684f1064e0ef42b38557244e14f2249c14f205911be730903907eb053c969432b801603a427684f10a6e0cac6008b328657002c074853707ea3e8c7d784ed09e20cac1a18399077a2c9c5958b29008a133406780f5093e11bc8e58b13006247a45b0849288df2c9c0228b2b0bc217b42378b1508a620e43a44537801603a47d18faf0a6e1de41fa80c7001613b4278832b06860e6460a8c2a8ef30fd40058159029e2dc43e18ba88a6f2b341fa80c7005e002c0748fa31f5e13b42788ae50a6e2dac3b9832b068601bc1cc8c25233e471c5d086a1029e208229bc3f5018e00bc00584ed23d2053c0ae834301ea3e8c27684f10ee60cac0378399093e2bd42498045246e472c5b3449389da13bc02a874920661ce43bc841b082a16bc249853715c62c1c951880c8927513429885f915be12e42494af596d2467c5cf4ae587ea05648f44acd87ea002c0748fa3187503a600580e906ea1dca410c0950a1e01e45a58b25174103a600584ed09e2155c074856515c903a61fa800b172e03a40678c3081d32ed462191e9001603a45da8b9707ea30c45b6815b104103a65db919f01d106fe0248bf081d3002c5cb8bb51f5e0fd4916803d09de13cc2788ba315ea47a402480e9175200b403e8b5116122c2c10e81ff17f206fc5664ba387ea002c5cb8bb5174605446188821980e080c4104af5a4d647a41fa800b09de2e3457a902d089a404a5dbcbb700152ed600583790a7a07446874baf80b614f258fc0cd018e2c7a5d6c04500862f82585c03f07ea002c277817f0daa1b6c81d9169079e3ed40db803317aa36c45e94b09a6ea316a57acba9186a2e349a88c3d1c5a30aa410cb0902c10fd600583f5167a13c427692ef1616208457a4b79859e28f2410c78f10422ebc8e5921c90432f145dd836916b6208458c80cb18322ee45d6878f175e010c019803d09da13c4730903916f22e4460b92f096f31e3c5d780d5008e2b6c5bc828b21aa2ed260cc8211772443260bc3990655208641092be97732f145858bbb06d213b42788af504f607fc0fe8b2516322ecc19583431722032c1cc8bb902ae30560228f8895eb2bd40b04bff87d23ed25e8c2d916052ef61e784b7123120de7c088369737157c2b283f690430ef45df43f580160fd493e8bbe87eb00fc050855f0aca13b42788b19005e02fc8c38bbf177a3e8c5cd8fa717760fd45dc832b25de0f541cc882117892c166278b05186d2e6e7d1855f0aca13bc5cd4bb780de1dca5cdc3f71f692e5e27684f106ea2e5a5c0cc41184e11545c44b6585b62c0a34bc69718660f546144b5396a62d94227845117052d966128455170d2d1e02480f117a12c2e7d18bbe904313b42778a8b151214c420b47c381d61dcc03781088d2f0f5c1ed8c228017002c60d411fa322024a07ec37116c5002e5db800b16ca13b42778b8117364ab460c80fd06d6307a07ecb0b01fa2ffc60b40fd80162d945c08b9b255a047c0058b65164a2d1c60e83d70abe0ff42b283f7183203ac07e80c10bc217b427784f1022211b41aa8821182a1f0c01f86969703002c5b291cb17012ffe26c8c20970330748018c19161613145c0909901ce308426c8c1706ce033c922902d034205443268f1b17fd400e58584d718413d66023910e982304a41bd848e97e303a47fe4bdf86f64a0a592c04720912c2e09586751841172627784f10b91047e8e58b8081fb30740058b650072157c2b284ef09e2113484c844f17023054024811f06aa2c2c7fe400b81fa002c5ef8b2502b22eda5efc00b176e056c1018bfe97a313cc27880371eb11e3e0e48233200503f68458bf080172edc91a8bb700162e6c07280ff0d721b9407e827b17a213bc27982f518221e3c8aa8bdea21b159c2ab821480172edc00580c701822c945a38037008e2b6c60e8b812132451a005c03109de13cc17d82f505fe2ffc6088bf103fa080c3c78bd1164a2f7c0c1800b239943a603b8092a1ab08d494850c7a072466285ac37b0921307e29c8c1ea133113427784f108a2115460c944b182909ee2f785d903fa09ec8be508b85fe2eda5a1c0c1019a2d0a839c53102c12c0e095866d09da13bc29c8b02a05f13bc27981c903813cfe79f804b0abe159c16f902f1e7f17bc79f5049807213cc278808501d600b2812c2a3058d2bee2f785d91cee09e413d81ff15f53f865be8b8d0a2a2e0a581cc4f1606)) (q (ReplayFast.packedGroup 6 0x198a377c1b10a9504de09b8d131a2a0f4c68845538c3e154a27cc3891faa4e4a01bc03700c31bbc4084037806e218201dc1350ff100de01b84f90076018401c87c90fe60b64869403b8bea17e42fb8779105900de27c803900be00dc01d80630b0e079412c821489f313e43e4c2d50f92434c03047c98bf220ca27cc06100721fd427c87f68e7710347934061905e1cec30585f90072018402f806300ca1fc48a487c88e77182c2fc80390e761bb43f991490f991cee2fc873a8f33352c6bb84cd1af51de601d803d0afe144239dc60b05725012392c04115e513e64319088807313e441985f9006e00ec0f081610ae600e4844862d103e0ad4908403982c2218c01c46ef858a4ada27cc86109f20b1440846ed84c239da29bc53707951ba67ff90908dcb05ec7ff94308d9b15cc31846b38572505a352c84b092d19ee2b9867a8cef35249c18dbc8a6f0e342174039807221920b1cc611a7e053c69a40398072477c3f540398cee20cc40c81a1109200e442485a70cea058c41d939f0fd5058e29b885304ba188421a861108ee058c40f838d224500e6412806100be01942628491085e00e233dc4b30dd100e60b08407059600e417287ea807300e401e8ee71dd211146b3467790662194170908d102a0b0ca29411f80ee02fc08f94368afb0d3c23945378bfa15f227cc1e10b0a497a18dc04b008e15ac2b0824c855b0c1402a872723420cda0d9c4f703660c72148c0d705210a7609e82690f450a461b783e908550a2e06b836f07d249cc1a74197832e465493b427b818a03b213cd15302f24aa20e9c6230c4e0b1a0cdc57909f104de09b8f0107aa3bea09bc3db07ae3bda08bc077023e4b22057c12b0951013e1568148802700340578117001a004c0298b3d0186013c5d84117801a004c01086a3177d02be5dd80c501a22cf45d8878f24f1014e01b84f309e23d62009c01300a603240068bb080a70034027d02f24f1004e58c800d80a6002c06380c10a6e00348b28b11101a1e3c5998b1d022e2c9c182851500262c540278b1701ce02bc19d80e98dc6044a057c117164e1154598404f8016045c5938305164a2c4c598845525fa1e4a009c0c7001a14dc8b2880d16660304588878f163a045c5938515009e011c56d8012809f002c27684ef007602bc4274013801a031c29b80c116221e3c58e9165101a2ccc08b8b270a2a011c00585e10bda159c2f784ed09de2c5c0098039024a013c59082b1147a0a44591816d235611a43aa81cd129a02be27b8b1a809f004c01c81bf001a031c29b80c116221e3c58e9165101a2ccc08b8b270a2a002c27684ef03fa2c6c27b804f02da2532027c5e10abe159c2f784ed09de2c8c1598a3d129a02bc3338b651345004e063800d162e14dc0608b110f1e2c748b2880d1666045c5938515017a17842af85670bde13bc07481fd0026244459182b3147a199c5e84013801a031c29b80c116221e3c58e8b1b0306002c8b2880d16662c4c072814d022e2c9c28a8305009e014c01a807500261a0439386cd23a20cec09d84b9166103a658b8b13029a1e3c58e880d1666159c2f785d916420ac40748137164605b413d827910d504de2778291147a21b428a80b103362c9a074c78f163a2034599804709de244459182910f9a28f44368ffd0a2a046c2e48b26801b00340678537040603a2006c537205e030400681371692002c29b880d16a207fc59f84f71682145427684ef15f904de060800d0bc217b42e4836f169a04dc23684d519f504de0608537001a002c4068b5103fe2cfc27b836f16c62d2c5a8800b026e11148e58b38826f13b4277924715510036006811787d2066a006c537001a34840238b47006e01f47fe80e1101a045c3bc8b88822f17842f68b4708e614dc023812d006e01f47fe878f017a1cec05c813d24f62c0c08b8be51886145461341178a6e07fc005831509de28f490d84ed09de2b1456e82d90c16097414e400d808e00dc03e8ffd0a6e1e3c40681ff009e02f42f085ef09de0a2c08b873b0172087411a879903a6066c09b800d24f62f2c5e98bcf125e2c0a09bc0e1001613bc5bb8b7b16fa2e0c7f08183060a3cc451e81370dd9066e27784f10d49003600581d309ee01f405e8117017214dc39d8047006e3ff43c785e109da13bc0df811b24f61724581819b001a2dbc5af831b16cd003603e873b0bc202f405c927b1606002c27b8047006e3ff4070878f00190c6e81a851515b9066e1018b58801b13b407f86b30d72146c372926f03362e545f3800d206a04ea0e9c53700fa0a2c02380371ffa03843c7880d03fe2e345f48ba917b606fc5b8814d03a603fa08bc28b008e00dc03e8ffd01c214dc3c7880d03fe013c005803507d2045c6158b8d17d22ea45ed8305037e060c5b8814d01fe1acc35c86770dca3e1208bc53703fe01f414583cf07d202f408b878f001617842af85670bde13bc5ca8b9316ee2e748e8818312221454392866705662e6451e86ef16060b6c79841178a6e07fc406807d008e00dc7fe80e105160f3c1f488210bde17843c780bd00160c542af856709de19ec488866705660c6c58180b5022e2c3427b8f97179e24be28a8b78822f0fa4023803700fa3ff42f085ed09da24ec25d892f08d2045c12a8754922305b411a80b48cf71a8c5c4431b8a6e07fc406807d008e) (q (ReplayFast.packedGroup 6 0x4d46db4755808e1d525bbc0e706ce2dda5dcc1f3040a0fb25dbc3bd23352ed606e837d085516fe15e864f0f4e16fa0c7c18f03811a9609a86a4975305346c1494b9bc6132c6e1422199e237d41108e028c8b155c322492d81aa01ca495c92b125a252a268c75f09a12e9e6c1814d1ca52e8e2658d788fdb1cac1ec848b0fd92e4e7b3822a922f131448b49ff81f217cc861814893e7057c0ae8d4a883f108420f807293cf279c25884b513c9279e4f984bb13cd24e64ff89f9095a27c2496c92d127122b625d84bd115921364268c8b1c1a057c6a0484d909a056c5c9419983323ca25d0c40d07fe22ca5cfc8d91146100445844fb8bf613ea4a1ccaf1ac2056470c49379b9a378c2d88dec863f02cc18f492b9256250c2568936925712d4258892a973b132c2648f20960704d49f7479789aa1e5a48bcb030962245a00ac015255605225ccc23d20ea15b2368cf4b07b204d483c84970aa21b4223dc17904c20b0423d484d909a356a3f6c3870aea10343f684988dcb12e420386e487030e047a04b9782f201b49548ff8972b056c64b4b939a820574631469b89d241cc307869a9717403c0de4b8985a6182c15c825d170724ec78b87a723892e0603790ee96f7073c13e49a78af647bc84840ad815a095ca0045938b2616344d34b7983c250625bbc47f208a044a3f6c4d3029e1fb25abcb57096243022dfc6310c5e150c2df8f5a8ca712c45ab86530de23fc489a4b6b82524b5a5b3c2e321e52d9605f937515b12d8e15b905c96c305cc8bb817096bf073457f4b5789621efc7a7471586de0fa438a42978ba20a5a5a8d35f26812cfe2aa865e90a30b34428485983b20ae42c882510ae643fc38187af28121714859485185724362420c2cd05720f4241cc2b926ce1ed403187b30b8618ba418cf57259519e61be843087a33d540ec861b0ae6164412886310f5e1e9c7dc875d0ef63da427a9397261e4d9c06283d10cf1207630f942e8a8f00bc01980350062354c62f83bd1aa112562a38494874715ec1d1480f89723d6a367c3750855145e15c82cf1f821ee47a586850c5e17147a8416582ca21043ee88310bf22cfc39e87ad22550596418885f02ca127c8db880e82cb216442f88410a2e164c2c2802f00662074146838710a217f40b284811eea135c85892fb107211ac72491cb2236203a28bc1a12822203a0b2c2b505861f740b288168897145c3944165805e00c409a86cf089605925a5c2d3278d2d0e0178033006a398c0ff8cbe968300bc01a83850aea10041cf43a3805e00d41d146d18ba20a6a225c6d1086e1cf422546cf8b8a170c0178031026a059491586ce967f10dc22544578c623ef4a1841bf8c1a0cd42ca84b9071210e422b83dc803300640df475580321d52599c0191e7d2cc600c8e7c8b9700642e54b2b80324f82191c01906452ca600c93028dbf006436f4b2780322fb2592c01923c52c8e00c9144964300648ac4b1f803241f258ec0191fc92c6e00c907a8d1300643444b19803240a258bc01920212c5600c8ffc962700647bb402d803200b2039c01900e51e362cd878c8cd7328c75c839b1d610b7616e866a962318949ed4b0d9ee24a3a585cfd90c8d0cae022832a807b0d9c01e49478972251a347c5f10d1d15e62bc937e8f1b18243c645d78c3e175a584c5f921051f1e20087c683d7189c0f5427b807e09ea581c64d17792bd616c909e95e715848314ae58c9a516a146c57905192b762fc90dc89fb15e427e483b81ca20ea3e1c3590f8500ee1b8803a862710fc1894adb893e4c424c5c58d13152b6605f9436959b05e4876427f82f209fa301c1790c052b162c093468ee71dcc7484aa98b1e501a51cc17923d9268e30f93808b5b187c2d6494da6e61fa249dc2d3258524be01a90ae92232d5c005486d82f247e2434c57526d921968fe84cb26e9218e07180fe8657033c195486187360fd2007c0e308aa003c92b403d898e00f242ec5490529216e3388e5290af324471e8853873638aa427ceb505fe38d2425c22f286921260c181969077055407f427d82f209f2419c14d24ed20be49380f508ee24d2416c0d7085d20961e78bbd123212bc4a1482184b208748ea481f88aa40b213cc12904f111be017846e90330304584400f8d5e1c8c825800f066d204601780bf0d211ffe09493c28ff70e6418183248ff3031c0678cc68fef027c10380808ecf03c40b487668feb01ac034853e893b02cc2d482df215506ee00c85a90c2e0d2c2968f6b093a06ec814907d023611ca3f9c5f915411fc625f892a87eb031c1fa47eb86c20da477e47cd806200bc62e47c7870a163c1ee47899aca05646594743804a00a40a4470785fe0bcc71346ed806606da032c17904ca09fa031c7050f6a3fc43d9849b0a8e18c2030d0f70e0e4c6a01ec4510e8611fa01dc46104ea00a41a840398bf2427498040378aaa158c10c40198072018400c803d0ff5006601b803900c21fcc12e806300320ae42bb85f7217600ec3e3403d902200f48724063806e00e403082cb0fe5018603080371031018601e881121ca214c94e801880bf50f43c440378dda204200cc81100c200f4872885d00c200e43ff825100c2215c01c805f00c601942a0825900c2018c01c8019037a1ffc01b88692692216c29881b11ce11f2621c849a8ef31614322466383b2) (ReplayFast.packedGroup 6 0x35740a68dd09b2f393c76f815b1afd363e6fe85b11c2536362ad90f89b1715549f246c98d9223aa6bdcd7b264a05740ad8c6a9af735249958c909a9b0b8c0bb4c959c3635340af8c949aef3b7c0ae8cd09acf04ac33a4d61a60e34fc2d882ff240534fe7278de7029a35fa291d0b70a452e8671282851b252e7e5cf8ba1080e22720a9cd3f1a9a32540a98dc086a70dc41a9420b83ee082a6adc153191930560938c149aa704a48524d518cba18940b882e520fe02e26a5ce8b2376123a65eccbd014d001617f85390009315617f80048a4718949a4852718aa148a3f4c2ff0fd135062c383c89a7f419c6bf405f80be16e21bcd30706f134d62d893069a3f2c9c13e4d1583fa2bf2689d2c102ed344617a8eee9a1f111c7274afd95fa343c65e92029a1f0bdc3f44d0b9a160bcc17f8e229a173aac17a8e069a0b156c80a494b929603d2678cc9f240514561b2835f1ded08869ce85b8814f339c4f38e41044238c46788ceb0e8a37d4018835f0a2a029a67ec127258133ae71f8cf107b638c251aca3d145a28740df8a3499cf0114021803f19f9339665e8e3c836b0dfc0da4c65a12e0dfc6504c5f806200d40178c64961b136c5864c2b9856317a29ac5350fd6338678883591e05327e17a82fb1d95304e0228c1286a303544968255016a02ec012808906a247ea634cc69193d337602180411b1530ae0668c2a98bf30ac06880c91919308e0188033005e317a4e1ccdd1e4919ae1e2866b1846270a66ec4cb1e65322e1f9837119152bf67548eef0b623baa223c447129d1fae1ad87ea8a6b14d42998afc90cf15744334b1581f62c52292c0cf008203b42924cd981a601f46009184997b38142d88e4e9973034c03e918501722fe493d48f584a223dc20088f4989701046254caf8b624d4a650c53f0a72073c9cc4c8f9c060be47094c8b8b4a0fdc1f9839306a1321e067817f0db21b6c34a832b0fd5314e0208c5298bb03340678eba983b033460e41e982fa169c0f449e798ba3512392c7250e8b1d1460e472593ce1c9263dc2fb1aa90de66118d5706f2372a60bc6250cb6300e14f85f293cf279c7188d8f1a8a300c72049e78b62279a3a2c0d1182d061e975802b030e1d12634ccbd0b6232e2631c077005e1a54350809298c301140208da493cf279c1ad8e3698bb34f42d88d4c98b70bec17f8e9898af4d4c17d8ea098ab0c341a64811902240ec8c54c53808a010c6cb4c4b808600fc6724c3d809607240394b9d87fa38a41b4835b239238da0cccb9d03311c963928d3c829702140b5814a8ff31fe40658c96983f033c60f492d808e24b2430cdcd194a21847594b6596ca101c206919297b738bc5ed8dc30436390a61dc5f70a8930d66198f2b06be3c4a619c36906b63c72615cc2b018e033c6504c2b990e032c70145bb8b7633ac05f8c86818b30ac61980cb018a314a619cc8d017e33c2615c0c7019e030462b4c2985ea3a9a5fcc66d0cb605ca392ce031c1236341b48724800b0bd4756400188ea3524262817f0daa1b6481d8c29000a00045fc8c2b270a3362615c07701522fd41eb8c6c9853028c66e4c2585ca05da611cec109963ae2610c04701a601ca60fc0c11a3d30768b591671a0916f60e6827c8b77031c0608c548a8716f42a185ba8a6f14dc2184c1b849e0be483b4c1985fe390a60bc0c319e1305631281210cb6433a609c03f19cd301e06180c918a504167d8810498070d7c3924c01a4f602e25fccce100ee31ba193c045064d2fd66388c6709b631a25f9c0db0861279e6a687251b2524e64f3893897e30dc45f6c46117d7049c2474bb38c4a188c3374b918c4a188c262866f098a312431184a496b72e445ad85671ff22ecc1588155110604ac359421b86c2086a5f4c5570aca0f1a5f3c3d51b621ac43e143ff81961a4434a903b0d424b2c1ff809497cb05b48824be3991e055c6dd4be182f209c42f94bdb808a010c6f94b5784623a2a59fc1270b952ca659492fa949310dc5ab46fd82c6057437e494b82c210342038a488e0b05540ab8c5c82c731ec0b1469b829e0534638400f87b6003a323c94b1bd5174e1ad83d3001d13ee7938cd307363c2a149c81307ae0f4c68d426d852609b40ca8b330bba06a40b088df1e821ef435490311d2a229488e88c0852723b40d48b33032a05843f0862104c609942f2825b11be15c414988a5162e230446984370bf61a6c473859f177e4bca149cb3302c2191c27d82930ae213a433480f5167e1d4c469840d0c420e1c848887d11924e7c440859125ca4e5a149c5850c8e19a407a87e10bd617bc599826304ca09840ec82931102169c8918b17163222942138ba1116a234c9f584af1bc113ee59986470cd203d43f0826d04c6099427d81d91102169c8918b17163222942138ba1116a234c2578ed489f705842b884e916660654323866901ea18842f8825b201a1c0c38287b50d523fc446088d3086e13ec2fd93930ba641cc43e88b50c22239c9f988c8967f1d740b0857109d21614323866901ea1f8413182650bde17ac2069397110207842d388d30ada207458c858f1169191e13685e50bba2cfc3234bd98cd250425eac21d05cd2cce130889883d72ccc0f545b38aea1d74395839d283616ca5e9cb171fd12f4690285a50bc2405a5e7c4ed0b0215b25e5c17927ad2efe2d19122977b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3c19491dd0cd220d407f8f2e86170f146a0838f0652161c6668625042a1aec28381a5162e03e432d8afc800b121c0da80010cd200141bf821b225e05f4151830b21ca4092188c1a1124d0c2e0be859f0c264b64192852d00564a2c99843098082304a049cc870a2a1baa002c4870002136c26b8625000a07f410281f31bda169c045856d19fa024c0a5850d061219340a282a302fa0c42184c4d70c9a051472782a302fa04120a5c3772619024e326927b184a02cc2ea861306123cbc08280931c9d0016000814b000a121c26d84d70c9a0c2c0a28ce503ca0a8c10a817d0b020c46082809286170c2c24384db09ae1894105865d15f90c2e000814b000a121c0da86691a0a0c2c9448145057e06aa0a5c00124ba11c4646848709ae136c0008005062206d4312814a88e3121c26b84db0002001418881b524ba189409385050297082c672814b012500161bb8005024e12320dac0710369052e33484db0c4a193432a85810c060414309817d24f611c407c814b07ee238232ac64d042a14345bc9349020916b602e8059091914162d3865d0b4a4f121fcc26304f90c4633486250c9a156c2b08ce501260c2c30181050c2611c49d6430b8ac2156c41a850901ff40942ea8666812733447928f331e12227c6bf4005890e136c000925d06ee0cb496c8325261a3fdc8fd88350b0219a4812874327764f12000c48724ba19a426d84d70c4a000410181fb041e00141bf821b091a184c3d5859f02fa04a409380ff1f3e235466c8d51057e1d941858c1d0c9a024a185c8f11c0903fe002821b00021894107859f0102497404f40058002080c243866909ae189432680ff06220c2c13c91cb0cb6184c5fc8105000a343a185c4870cd2000407f8311041e07ec104830b06f2179413e43798cd2180c92e84d70c4a19341bc865d182a0efc30385231aa214121bcc4d70c9a4a340be8cd9020a05d41fc430b890e19a400080ff0622083c0fd820904060b1c26d84d70c9a0c2c09383790cba0b8c80b85230a0b04141fccd3f10f90de66b0817310f90c2e26d84d7098a19342468377216e041469f830a8623083c0fd82090c4a20d4797850d058e17741df865d276903fe000820f0412080c07f84868617458c246846700e20d5c1858121004e07046728c5d0dd601140218e848617458c6728c5d02fe1b64630869481ff497426d84d70c4a193495f80ff013e143404085a70cba167c2d28175020a3b0c47a8f2481ff0ddc192848d004a0fe2000c4870cd200042ea81790c06160407f8503058e079488f8ded042903fe24386690002135c0bc85dd0baa136c07f429598a61a520a9c035005e31a207fc62504f20b1c9da911f05c637b40a94001890e19a426d84d70002179432d8613043603fc6668d41078a0acc1c7837706420ca40d482c684370dfc29f81b580da123207fc4870002135c32d86590cd2136c07f41058342491a07fc6130bca189407f820b1e5e041470140ff8c261794312856b05660b1c98a80ff020b472c0828173088e3442082ce21050a364207fcd151c05000624384db09ae189413c80010b0e33348ee8d41266a0f14333838f06ee3054194848d00da019c6a8906f018a03fc29f850515e62d5c10a40ff8cd2136c26b864d0a4620d497a82c7223e3394049c1a106f223e2000c48709ae136c00085550ac6169c32e859f1bda08540da8afc80031894243866904360b1c000837f091a01b4897853f2672439498a802b25b23c52000c4870cd20b1c33382c90c4a09e426d84d7098a0ad441a832d000203fc0828c2b19ca34c404941058b5a37b207fc1fd04162f2c6158ce5062234c40bf80e10dae40e435a80ff1ada35d45ae8c6a8003121c33482c70cce189413c84db09ae0ad4326830b052a49ec0f080010ada08146728d31034221ca000c1e1043a20d426d84d7098a19342ad8d050a4608d40628d0f1a6200040d08104852b199c26d84d71bda30ac6728d31106a0b2433484d70127131413e817f04b62ccc36b829520723e1c0ef865501263262185c6250416121c33482c70e662f2a10dc4870cce305426d84d70c4a0afc88f8471182e354c738837f061612340368067225e160487181a517163d2410d8d3110d5086e6258c5f1c7a35246488e2b043636f2738c4871bda136c26b81529bdb46ec745848c9a3f18946fa866691c342dc6f6852691ab07ec107856d010208241c782791a3e0b1a453cd571cb6372c4248e6e8b5b08c411a934919150a5653082950e061ed43d9863111aa229c47085ad1185358e102905a9a63419c69c814f18d50de61288378991b169c32e85a525824f1263ccfa127591c162b984568dfb35140af8c8c82c71bf40b1870518f234c2486c2b7057a2432658d31d196205646b14e6382b605746334c6f829a053c637468d89ae1a32720c581242531ee17f8c7a9c6f074449648f184a223c20a9c15310d538d6a09809e9c6334d462d4c8182ba32020abce171922055c6de4153a60e054c2d882ff1c79387e437840d10f1323e7d581aa946b1acc51a82bd1105316e62d8c8e993f327c70f82f11c2534d669a8d969c0709f47014e2d973e4c1c2d881529c4b07240c74e03a76a0b1a6fac0f905464faa6f9cd9710f937b69a4834d005606f26f0c1f5040e15b26e8c5570ace085a0a1c2e3028535de6bb8e4e9b4b) (ReplayFast.packedGroup 6 0x135443d4bf997f2180a586d0590d371a6c5868d3a98530b8c9db86650bca44ca599cc7702b234ba2ddcb330b7530960ae815b18e1307e26a8426983b0d941af8efe98370f6c68e4c1998a6024a60bd10702e107a660b8d3703d236e260bcc1703d2053c6334c179ab6351260ad05322ad304e9138072980f109c0024c01a4ba466a5bcc603118600bc5bc4bf99186056443b4bd7a7720c2a5e7cef105ea394214acc3505292f2e0ac8ca484cf04fc133802c974304ac07c4b9d9c862e2e66381591af100167288cd31e4e00146c04093990e1bac0498ce096f30c2461a8c1f0dd52da62d88f0487930f142c190ad07920e3c1944b5d81361cd43d54b5b829a056c6eb47ab8b0e07ec2b646558c0624dc32a814d0f552d6617a8e0a91f7162c2c888fa96af2f5c59e4b33819a301a58ac587042d2c360ac8c8495fb0b1c0fe827c95e736cc6cf85b11b5524c62d88ef48e8b30743a248f583fe4dda250c4a110d523c611a903e91c3306c83b82fb1c1523567288ee102a237a2461cca519ae16c46634311a0b2111c63783111a7521de43b8d58914f34947628de904a2206243dcb81091d21de6c285b11af10c2e438830b10ee21d40df887a913f387c7934081813e083c0404873926221ae7938ec50b623cda433c37b08611fae2d391228fd3094427a47ab9ab216c46c2476b98323af233bcd310ced1d966ef8d75029a38f2399d25316d11aee7218d79029a378a32ccd811ca205346f44655926e180c0a68d788c0f35640a68dcc8c073e5470545f58b4a05ac17183f7072a05222d6c3c5199a0e341bb8773060e0fc22b0c2ff1d3914f662986ea8a4705a489b447188e2367228acb9f0a0514368c381428a0f30040b84283878a00941c882828a07480c17f8c288a03111c6f9415782ae1404656814f1ba914060a88c8086f335fc0ac8cd0834b0694702432399623252188c15919050c2e438840110dd07a60a6815918f9069665181591aad050e2ab8565078504161798dfc8023363c70d4003a60e16c469f40018c9a07a4185848709ae19a40008129233e472c24683770c0e32e40b883108003121c26b81b503d20c2c04e86250c9a00042d2838d2642424c3039013230e00440be906b013207d45bc92910342264c1289307114d000624384db09ae06d4185858703d2026c000837900060dfc10d912f0a7a184c2cf817d06460414280850323720cf2082c62501f2050c9d64003800207a418581b5090e0de4082865d0646196c33485ad0006180c0d243239fae20541728144834b161c312925901f214548dc8c7880070c2c2c3848709ae136c0d28379020a19740f4862509da000c0ff81f5077e4dda0d2c5270a4642f443340038616121c31281e906f2041432e87650bea06d42d6800124b2135c26d8cfd0cd2161c326835300063e840d0850c8007196c66c84c5013619341d691b9034a0c8c0e081a118b61fac32a8d97197a16c463d815b00050416243830b03d206d42d680010c9a04140ff82770ed504160be84db09ae189432692590a0e175432c8765020a1aea283c09b0c4a199c2b185611a020cf43998507034a03e41914379890e0c2c0da81e9013a161c326837906fe086c29e848d02fa049c6a8831086f3121c0da81e90c9a1eac1bc8fd705ca0c421bcc48703d21eac32d866909b6135c185809d0b0e00043f4860306f20cf48c38c151aa238c443e4379890e0c2c2c381e90ad615941bc47e9906a121c26d84d7000219340d08c5b1a6a221a3d5c48703d2000432687ab0cb233640ba83108f57193433385e51ff21dae0d089de8ecb0c3c1d6918e8e6b17bc2f68b148a2b161c04c851521962c5a399c33d06ee0ca40158c8f0e851c960aa8dbc8a8b17bc5ac8b5a8a2b06ac8d4802b004e45d2286ca9b14462ad42a28aa0861707a4586830b24ba1452185c1b524ba07a4312830b06fe086c897853d0b3e1432185d25d03d20c2c29391b125890c2e24381e90e4a196c18584d7161a06d4000864d020a1ccc7eb927b06211cce62b8ce48e4b0c2c326848702fa041458681b503d2000435d8fd70b4e07a40008b0d090e19340be81050d76081c92e86250cce178498b46bb99e231546578e0886170c2c0f4925d09da18942c0865d262d19566738c5b22ce1c94375803118f50c2e0da848709ae2c340f4830b0b4e3f5c57e4515a57e169471a450d8b024c5a282c14b179d0c2e31286670baa0c2c1874471850e39ba185c32d0296463a0f4c001090e19a432681e90252123485b919f025212341bf84d722a620d499381051aee068476f876b118507a6000848709ae19346bd80ff83422302053ce0505f2385a000c64d000213bc276821b014e359c00040a789ae0414621400582b22e7a000c4870cd200049568005041e03fc0be8cfd0436029a07fc65d0cb640940bc8d1e814f121c0be800124ba4ab4002919b0732082410181b509b6135c26286250c9a03fc842934503d20d4c0e187e9014e175479781051741029e62989e7014e1d140188b9d0d2a2e8439a85b1082a381c1e98e0081ff121c00092ad02fa4974002919b03f6082410184db09ae18943268505077e4ddc0828c5519c9001624385ad0002136c26b80050b0e350499a83c506ee0c2c6f680ff0436184c0be823115e503fe24384d709b600042d68005078a0ddc18581fd1a82)) (q (ReplayFast.packedGroup 6 0xcb216ec2dd0db20b5c52246d985ba26c233ec2f91c3116c62d888ad115e12fc46345b19196235c25c88b68a6b0f1442b80bb1c9d148e8c2819d257e0e349fc45018a024bda1dfc3150016090c11e83be8a03140425e84bb14f1140654084bf15790f0666285b119a10d466da8dc10b6236e2187ced505f638fa14ac0df182509ae12b825500e5086e02481710f890806100821b1a92054469c421b8402056c39242019abe385c0a68dd4836b37946be814d1c9906466678de5029e39320c5c27704da3fe20a9cc0902a22e92079c18b04d60644109406590a63242007c1a5061e16c46728d7502b23312001c0030ec90006000800f025203cc032848702a6003c09485a508ce424c25441538002003c0948201090d052e06b90a882833944669814f1bd102ee5328a5e80cb000400781291d2e3d1403280bb02821e92079d411021d02ee8ef8dec816f36bc1438e8e80cb00047a28353001e04a474b8065233e472c05b9185052902de8ef93bc80cb003c094848d06ee121c2628e9700023d1410d81b506a6230c0a9860318564ab449b814f10fa180c7a291df0386485c60c403b98363c3a007c0011e8a003c03280b7256243d401d816d0f82317205bc001001e03cc6f680011e8a086c000800f01e602dc8c48f4506a6049c0908027038a339c0a580650a6a1d1401491a510ee02ec301414b801e000405b85010a46019429a8f450436195205dc031014a024a032c001001e03cc09380bb00ca16941c684670eee424c24740f3a3be43d2032c0b70296000400785010406049c090852303fe019407981f5056202ec1a880271f663d1423a8d4b09c20ff41e04501a11a43d467e93e2878328d432c83c0817702dc0a580d90176003a1e0ce5f1cf235944248dd68297003c0938e970db102ee09392390241003e05b8001001e02ec0a583c1075e204c6f643b586fe41020a5c0b7001e000406c809f040e07d4041867d1bd902ee00080bb10e602dc00780d90c4a000405d872f0bc216943fb40bb816e003c05d80011e8a052c10d848709c20ed410188f50a01204e846822d0cf9052e000800f0296204a439c813083a121a409c4e1090d003e05d80b700023d14312800f10261cbc2f0908519160ee462a4813816e003c29a80bb230a00047a287a586a60a56212891c801f02dc0008f45052a1b641bd800f06a60f9c1f487a5013e4d14243400f800202dc14a80bb1e8a189436c837b001e1cbc2d285e1210a1f043d2809e801f1b641bd8001016e0a5405d8f45230a10ac10d800e8db300047a284e110e514d61dc8c1e85270a4c47b82510a67181c705429385261aea212c29311d2204a05dc00123be37b400080bb11c10d467f98486817702dc1a88425235e000405d8f450436477c2828743090e512c24f90a109c24624007c3b5001d14161638471841209f205dd1df05c602ec6a6442586a200048ef80b70c4a05c4023918900fa1cd41bcc5a5071a1eaa007cd811e6e39447628d251b5e3cd478c8c1d019a003a1a8c0b7257e02dc60081708613466c0b842959ee2036c27040bba562462205bc0bb21ea02ec09380011e8a02dc10d91df19fa121c0da925d1d2e12341bb83cd0cca05b412c80c50caa180c63088c2817702ec00080b7052a0c242438ded093e3f240a294290bca2bf41854309817600049dc887c852b02ec0008f450436121c1a8887c817700048ef8ded0612121c26280bb0002477c7a280b704360de426a8c2b0c06230c0da817f03861b5c36c903905290de68ef84e1083a109405c93c5004a0e4417188e106f2160c856933a86f30b1c2c3883526750c260008f4504360d4424340bb80023d1405b821b090e13149a2835306a202ec26a8b788177121c00084e107fa3d1405b821b06a24d141a98309098a16ec8ef8475036a070c6fd83790dd602ec17f8ec886f300c40178bf486a32fe426a93b8861f0de472740bb8a66239a05bc0011e8a11c405b80bb25620c3c62a8ded1f920514188c67710f90c3e645823523763a2c1a8414b86f61f5205dc62500023d1410d80b71bda169c846822d1f9211c4a1485d5029611d40a280ba8617058c43e414b8a0a0c3a0a0c8f1211a40fa05dc311061502de05b814b18aa11c400080bb028214d229ecb991e910506210853d028242a229ec65910f914d605b8c55017600040a584c508e24ac447090eb0cb2229c728414b86f621ea05dc0b718aa11c40008475017505067e4814481773d145eb40b788e243d40008f45043600042388c69090e02dc2628f4524ba02eca258025005202d47e486031186050491e89368177180c461802f17f21cbc2f085d50b4a4ac42628c2b1e8a18941f8855b02963d24284823f0a6a14f205bc0011e8a086c0008f4506a611c46348487098a30ac30188c317f200bc92e80b701760094846823f26863062634c0011e8a086c0008bf91e8a322c23884750615319e06480cb1d79082e196814b04163cba238c001036a477c6f68f450386121c6338e9709aa049c23882ff1ca1319e0008f4523be06d40e1821b1bda121c262925d118630ac3018bf9005e318467e8c67256205ac6454c6786a64f1462982e301261d0c9a14c61898a05fc36b903918c10a56000802f1e8a319c67e829506a6512c95880290be9319e3018c61a33224da3c4c7891c3931766458c5586f6) (ReplayFast.packedGroup 6 0x219a376c361239d1b665e58d588d37113436c8e0b192e032434d46d985fe367c65287d91b991ac629184a48d37353c64b8dc30eca36522ddc4af0e99086e43c8871080e1daa0c4c8650006086c1bd928319f611348708ab1092210c41e78127076e0ec4376869b031216ec0bb82a30f4a129431186410d62117c1f393ac8d37086c4328ab100060dec870843107620edc248812722620f3c9418cfb089a0fac1f4836d26e21b6434d84a50c460f9415393eb01c21e94599883102261b1439187770f86056465f47a58f9a365234dc69b0f9a31ca36cd1a30db11bb610d837b000633ec941886521c22ac4376843107620e6489883cf094a425c22388491ca91bb61bd843107d60edc252862320d63d2236ccec905fe395210dc21b0c07128c001421b8436049c248835710ca472c43b803127861b645f88399089a180c07a84cb0f4a3af47958f13019a0cea10dc86515e61fc43018003077a0104226886b043621dc01887930d8a1afc3d286ed019a204a435c4a50005204e40986908fe321944618af3089a1fc4956887717f2451a432c68d00050cee0228e6100aa1c5c393833a8d63219466b8f1d1e1a1ac4694486598be307443588648d631f0c03b86b1209521ae00386951efa1a44356871d20961f0c68b4865800e330c4188c631a35212666b8d85284a34a219dc30523820cea418cd7302b2330a3e6c7cd0082325c6a78e551c1638bc3c980c9147d1bb675e8ec9019e0da4376882584123972409c0ed06ca3caa3f8c603089a24dc57987d981ce044c86386c08ecb1e4c81b92f08e6b039c089472f871a47ea29ed04707e50eb64a0895e868b0944331411d824e42d200bc3c90789000e9df8003002e13bc2768539088e310a045c6150c4a0472007c4af1e45000e339800306fe005c74d934d00da016429f859f0c4a185413c90e10ee619d431d887d001e19dc944808b0689003e98b87ab04120eb42884003802e14f433986250c2a09e43b9867510fa003c39780028e4b209448c8917123d14f61bd849121c22ac40948b81024e0e341cc83cf002e113433987730cea18942d2861525a2160c3d58df50a7a19dc39282ff10610d1658f83448dbf03040bf466b819e2192133c13d04cd07260e490068c8b187c9c84493818e124a29bc573283914d625e87f086270e4c189452785522c7228ac1a925e5143684a842a88df031c237450980922bea283c9311dd90d161a2814489430fcc0fb83f7009a1b7a239c073164e2dea1bcc17725fe03c4016420b85460ba2083c46302e1005e00b93be8127204c79440178cea086c1058623002e19cc30a8093257e33642868378812719cc30a927b020e082c31b81710232118474d84910a4e000c038837718ca070c67384731c9e024c4e187d888e7000c8d1409380061d140498e4e878303340678eb884170dec9fa80170436041c105817084370b148a9420b86f647841f5804717e60ea43118b5c802f0f0410580170252086c2398e9b094111ce33a821b841611cc00b8129043511ce00b81291d36082c28a8af708e5140e2ec864488e7188c13c43c18416005c09493c30789082e5ef801681570fcc2308170802f005c055820a84373a6c435420b94ce03d2055c10701560dec9fa81728157005c0838ab1089a082c055816d10ce0e646d78de91ca236046698793206e0fd2105c1071562062643981708163431496c8472802f041c00b817302323a6c231821b0eca19dc3e08503109247743334017802e19d2044cd75228e36a200bc21b02da011c08386230c76022405980b101561cd433986150cba06242d68773274e082c1bf934d002e438c90986e72035082e2d686772262082c2848ce50cd6468c1e089c3247a379a0c4c623008e0dec1f483e50a6e1244239806d087e2c7ca0c928103123a247ef40898c4605b402386770f8219cc30a865d21c2141c0118021010e02247a3856d173e30c2281ce2d0a05086e08386770b761dcc33a86230c7605c410d811908c61174230811b163617cc33990e110e6124474d8a8f00e20ddc85b818f18be142429a8ce72346024e4e18092914f0a8c282487b8e860d3a42bc8571a4a3cd41eb8f2690e704642309443092114de1bd84310b0614da083c107277d20c66518d9d1aae20c4683485799a636046928daf106320c43c948539d5e0a146cf47078e0e2d6475747c181ae2a3a083c107010a05ac3398615251a49ec87080b88beb188c16187c083ef0fcc5cd9054820f07dc09493a7020d07de0fb85158c2a19ca0fbc5150ee607dc5d98853173603e42fa867290a714545d98169054619cc33a865d0c761d0c6fa84ef0bda11cc1b8834e8f832e840a4451583ee411c3e083f30a291f0623181768a2b14543b9c6370ce914560fb817700920464078845d0642124474d814906ee01fc1e2800f0a291d969688672868b189c88b41f786f607dc55843218c4e214a0fbc49121c219cc33a806d1702185431b863b0f820d148c681f70eca14da0fbc5a50c4a1dcc0fb832090a70a9459885f29093342c409c813109222dc25888ae909312bc25b88d69027237445884bd11991f166fa85a305d11e967868b691d6516b699991dd0ab216b23bbcd6f1ae6360c69784550f851d96095872f8c4603e403f82c302911c9667a919319211b6679491d31d8d0f2685683770792))) (q (q (ReplayFast.packedGroup 6 0x216a2f5c9f31926056c63645ad9a2605d22bfc5732299141e2838eae81031eac040457d85f60bfc74f45698062439c41d456580160c545f4455985a20b2c479428985122ad2295cdd117c20842178c9df08ee27b20ccc52b03320bc2295c1991c9514a66e184c91bd514465c88f7e85e3394c2638e42820b0bc40828e0c8a1f0bfc17d8dc889f740f48b444e784b63fe21e4c477119103a66de8d91079238cc71580e701d21f0a255c389241112866678cc90992324222ece5102ba334a22dce5102b63602229c0db2335111e035942a87f7278c23b89f0879b163480543c99b2238cc2298e44876b4f344b943ad8b1a4fba1d5c67d1c0d0d9603794228677078c01642f185e20be46ff432d83462bfa190ce511e5a132479a43118cde3b82153cd8319aa0564729429385260f349d642319782053c59741f7a1b607da116c35b06c23be2064c22d1c0a0324648422d819a031c65141e9829205c20c0c047009a0fca07ec2e3285902ae3058b4a811705dc151817081130b34a04401789ce18bc3d3876f000b3cec3cd400380060014095855f0cea3a02002c673178e03d40bd92208007005c002862301fa000c22680ab0c2a415c2d292d104f218f43b9863b0676080c1708181273e4eb404586771c3e0222055c017000a188c07e800303d219cc19d8203058a41ac8a980aa83d3005c002862300060cec83584a283030e3411786e0816307642a94017800a188c07e800301620cec1028203058a0b0c8a980170c2a423c2d3939f0ee64eb418840178ce6005c05541078b464eb2055c3c9015502c600280030c7a0cec847800500060b148a981fd040618f4321864101fa041c0588fdf065a252c7828e431cca3cac27b8b8b111502c61bf8e9b076a20f4093861701621442083c0030676087400282c522a607f4161820321c218f432186410c4603f41fd8fdf045a06040a281e9020e41bc1174107820e0d9407a422d8c2e03d41d68197880e27420c0c003000a1904321863d06760b148a982c30406188c07e822d25fe0c840cb8239046608bc9d683ab02e603d4230811b06ca0602116c0050c8218f410e82c50006080c321862301fa08d410d8231046e37d400383ab02e207a4116804908c2046c0c08407054d0fee0e8837f076a20f412c851107562efa153c411054e325c4088cf8832f065c72141e983d2024a190c17702ea4bfc22e832113fd0eb67958cc71c8635e40ac91a285db143c8c88ad8815713ec53393b91145001600282ed25a219c400180ab01fa080c1d684a50b590bb6055800501fa000c22386710cba0bb433886150ee612841f9845b07f5111e00180ab000a415c8af8005015603f41e7844d088e0fcc25284611a4a36bc6f48b7f1ca10bb610282ec8157001407e8003015612ac29e40ab800602ac00284ab81660cea055c0030406001407e83f30156117c81284a1000a03f41f984610156113425292ad10ad12860bc86710cba1894250444785463e6c74082ea87f7074c60182c6850714a42be422d82e2118421289ce800b19d42528003000a03f411686250c2a3a04101827923ba301a116c6710459041e3928e531e52349c5b28cd4800b0a0c25583fb273e19c45e783fb273e19c414184ab0006080c07e8235088e00149568106888f00146248278850703f40018447050608d49cf84a50ce22f3a141c0d52376462405c84a50505111e33a84468a3b198c5464447800603f4252839907f6080c12a825719a63494062882087f7000c19dce8b23761242153c33b1715065e17a8eec8303191c0fe8b430526358c58b8181054e132c6c181971cd10f1e1eb83d319dd0eb62558cd3113e4ee409489fa86cb1dac82c433b8996360c0ac8cd4854f325c5ed8d4e845b1c9479a40fd80060dec4238df1071a03f40c490b4843708b411b856c83134fe474540fd854e000c1bd884703124b44338811d1be20e3406e82b501fa0fa41f5836d04360ed46b192f5088e314207ec37b108e4b446f8838d06760ff407e421b8c2e406c295823304b103f607e8671049e11d410d805f075a0bd4729433b869616841fd42a780060dec4238189023a05dc0598e8b09210626001837b1be2211c1c682a7031219c2153c00306f6211c06e81c920360ff41278475054e415c16482b504350a9e001837b108e04746f8838d054e12940b883eb1892358a153c00306f637c44239025255a07f485a8e8b04fa17ac835421b81fa017c1d6895f1726252202fc57300bd062631290570cba358a07ec58d0b162552001c0030d1a062410d8b0506f64a0c0058035089a03f40098c4f171e2dcc1b28041180903f60c4821b160a0dec0058035230e157c2b2844d01fa46741cc8bfb189e2f1c61680cd183a0cea10dc18906fe1d6a0c4c0030d1a086c0018189094a43ac7ed81448313000c251818906fe3a6c036853f1e8a185c0938059269a4384001821b0afe1294311864101f20f1c2bf88ef02922cac1538f9f203a4f121e3c61705461f12149c5590ad20f1a10dc0030d1a000c251818906fe3a6c036853f0006180c34d92830d6233ec1d7886b0c461eac28e85a30b420a4c10d469b8312000c301837f1d36128c0368127075e14fc25286230f56168c2d093bc8c07180c0c4837f0eee4a0c1cc869a8eef06240938e9a8ed7132c5d486468ecb01ec335474d81ae) (ReplayFast.packedGroup 6 0x1d4c3ba86ef12ed05960b080a3148a028c0b28a2b087212ec2c68c890f720f648278a1a82cb28cc051c14701ea028c0b086691e8a477c0ef816503ba0cd455e416584a650444ed816507c22a6a129c98f15320ce454e41df8cd23d148ef82b7130e04be1a28a8a8147051c07a812f01462adc0d094108147058409782db0b1a05e410e82c51d2a077c05182b704a5028e2c68b030146295a0efc58d15022c0c53c412f825e278c54a89f903bb1d5c9b4412f93da18240ee843513ee19f409741dd939227642cc8332825f153c4e640a3856e15d4167865103ba077c20083850b1a182425f8ffb0a761ef401f872b1682028c097825f0d190cce09a8389097a195a129cabd0a0204d42e740a39ff61ef43ae8731097e182420087c71cda14ec19982532136028a2a7c2b7059e442216dc2db02c10d1e0d08ab285b70b6c1a389b1056e153a1a3c347056e17fa1a3c49f056e0d1a16dc2db1362262c35e855313360e1c9aa87531fe21cac3df85b7080215e42d989a48b6f4fb44c0455392fe263c4c6838521610b6e4c582db056e154a16dc2b705b607642db85750ca2175c54045b7949a16dc52b45d7826a0e1c14c92868b6f04d416d81d90f1a2d4453c45538bae15d4128870108021df43c385b70a5e1df439481d90dba0c5484b85530f0615e45704553954a154c5564701950a1e0c53846bd92f62c0c4bc45ff83b2140454a8ad515da4dbc1668439267d173e1c485ce868f46dc1a3455389d2154a2ebc1d91496296452a813508720e2425c87248a9f14044c38997133617fc38043478a023d8409a89f6853317042a74147828e0a64521414785320d1c07a81470c9a175c8ef8e5915a606848b88aa3149e103e09a840e8baf03d40a38299056e175c35e475b9c3a32cc0a78dd68d7b26bc0b08345160d175e5728ab48b5f500c3ad87888a2f472c586414785322c3c57582b7026a051a207c2cb00c1051e0a38ad2853303d41a382990a2e103c20e864d02c2288c00085ae881f145c326840f23be0684511440f8a2e0f3c15e81611456284c4bb8a331036205c89c859104a20e1c3d787a700be3ee43ae876f081e1af43e4852f270a26ec356883522d228ec89d9293147916bea2984e28a97076416687e88a2f145c17282bb02c21b343d38f6926c204b497345178576058436687a71ed24cf482e899a85af0b2c09a8772828f0b640a342998f3a0a645688a410a2e2aca14cc79d148a1e7444d834701ea15cc14c85d715810a6614c8e5905ae44e43d38f69267a2bb216bc5af14b10a6614c85af133d0a660ec82d70532210c2a5479d8ee22e2451482d31462183615e84bb0c191e6e07881488ee315cca2047518ea224ec3d347518ae6475a3a7c60914551bfe2fc8a228b7f182425d84390b7d0ed61da93cd12e10ed63048c890769152e15d81d9059a0a64574884507a10a6615d8439026a018c14c433593360ce4571424d866a13ac21c904f128e1ed43a980a103aa1dd42a5824c8caf0adc2e7c5ff12a61a322e3ce7b059e018c3ce8fbd052d153e2e685c70b9e153c24d4645857a005a306c74f1cfd15fe3818088868f0d1c2bf8a430c1a2a44567880f15cd183630682e502fa2b4c549885f15d60f84583460d95a61914306899d13121ff41f089aa8c1b0b34306464582fa0b24306899d101e2622306c2b703b22a4c5758439026a1f322bfc57f145605842b98abd0baf4cf480c90f08aff15fc0b08573057a286c22b8a328a9b50c40d8854c8aff0d1c0b085730576175c172817d0c1a115c571857f15be27dc36687af0eea4d2c37f460d857616bc54045d78576208415d876f1ed241744cd9431130d16be21c813500c64cf222ccf41056e4f421f0c3350b2a1834275843909720e2441887530ea21cc43ba874107c20f7455486ff08b216bc2028e930bae191435681df014515fe2fb87a9224e1dc21a3c3470afe28bc5608ad705762b444108f69267915fe2bf8abf150629ec2cc8a2d05b2182c3cd86568aff15fc55d8a2914ee0aec00b457f8ae615fc5138f93142915fe15d857f002e2af22bfc2bb14e60b64305813510750d1e1a3857f152e291c577880f8eae20c23becf69059a4e1c3be457f91362a540b0857308ae2bb228bc2cb27e10d1e28b8a43056e2a0c2ff834715d5145e28b857f0ae61634a1f8c891ff6285a2bfca1914620af44074517859e0aec304910b0afe29fc2cc85168aff15fc7e2483b8ae616347e290bf0f721714691483189721c02410c7a70d99203e3048599101d204e1668858902317947a147f19f0638ea3e6c4b9267d1e2e3c5930e8ba351742e84297852e4d6a2e8c1351f4a1742319cbd3094d174631687a70ede04d424c84970aa2174431943d1859a0f423e2caa7264d1ed61c48fd5286107ae1c681ea8f4b3b6c6d184511dc5153e310854e8e0304d4380479b9e9a4cf22a5c1ad0a951dde2bb85f7217d1dce21c80608eaf1d5c3da933c88bb1174770476b8c3234aa3adc15f17291c961668f788dc338f46ef814f19891ac66b28e1d029a375a34dc6770c7a058a287cc7b029a143a122d0691c1506e60dc82448d1b0b3c7df86f08cfb0b3c9e3466f9ae239346be820302b63b72331d1cb1eb9086e10d82e88c8f46b4282457d974e37aa1d5c57d0755190e6b8863d0bd717ac4a1445b88b63b82301cd8302b6)) (q (ReplayFast.packedGroup 6 0x1efc24582591eda11dc2c690b10aa21b943de8fb90c46160c16989c912ca079412882251f3e06c44ed425982f625a416a8258867f0c6c0bd82df05a60cfa0f5c58303d50cfe26289391c450886206822086370c6c4f8831b13d60c6c262858d136a24e44f282b70da21ee431f4005880e134c3b0875f07b2001218dc31b02f613144df89e307f624e47b289f8863712d418d42218442134a18dc17b0c120c6c4db89b3087211dc32784d0863705ec2a782cf04b3435c4ec41df9daa133470c41dd895a27da0d6c0f500c206b41718669256102c62c880b083af1ef43dc87ed0f7d05962cc84bd27a63fc43df8ff4803f007c0b241a39c0a372c0a78ca282cb0b0c0f285851f1605948a78a5b034506068cd845324ba138a0b2c181058607947c585850346127c0b290050a0219ba0d1d1f102cb068c0ff8164834714042f54181858607947c5812b0c4e2b0c15782b10c6a179434d9189182e3a2c0b2c5010755007e0d6806101ea007c16081791d2a098431381e50b0a43347af9327236e2c4c0b5813d027e13640d1818107e600b4591833f0ed5007e07a81ad00c2007c161914f14b605940ee418782e63dcc34d41018cee0a8c6b4401f8586007c08082df1a06127471290a68203007c0eb82c303ca18644fb8101257e061c0ef83b50b26265ca24897c83bf187c0f282c303b6182c2c993cd0f7227b425d843928920eac52f80d909d245cc8cd913d0f29061e2c285fd27564bec26c83f28203161410c8217039a3a2c8dd8259125a410421092c703be040431a818683b706844f141d78586127c56d8e951586404c2ee895702d64ea200fc58503ca0b0c09586270b4215b400f829d05be0c6c90a8b22803f16140f282c30c4e3e7c09585a10ada0e5471d83830dce007c31a84d91f1606044fb8a0d0c16076c95f809f03fe0fcc03483ab25b212ec1c981d7132d0e4e0338627088e147c3859107163204f40b841d7a5d6075c0968f7a83b70b0c0f2860b0b0a189c09585a10ada0e0c34d85eb025a12ec4cb81d7a79a1ee41ec849b086e2a6a0cfc1a11549007e2d084ef0b0a3e841ca839305862b0c1148481027a175400f802d253614b40cf92e0835b01841f082e3219a051e50583e1028e018490285e505c64ed409682e30c9a48142f086050bca17540be85a5079e2f447a181d713ee280c15e862702c21b343d787a70eea1dbc0d684390f924c6c1c1897d1ac6340a0d6c161132e340c24e92f5035a3f0c56341d793ee271415e857b070e44e43d787a70e561dd43b783a3263612643e485cd087610f426187590956165c40e81db03ae19fc0228043203d12ae3e48aca87c303d40308147079a12ac33690cd1f1e0b7c1f083fd083a2c3c30589af0b364f343de875d09ce2b3c573944914d1139e530939689570f3433680f5028e018415f83e1083a0af42548ee087c3138c99382bf255a2b321e6ca0b141a27dc2df89ec844745a411143b5834226520a3c061028e0b8c8668a0b028e018417190cd00c2051c1da83cd16ce0ad44f681610ae6115c4e843cd81ea01840a383b50c9a0f340d08a9a879b05842b984e713a10ed617190cd13ed051e03083b50a760b7c0a390cd141d051e030853b076a051c2a982610f4604b41e683e114f50f3629d8061028e0ed42a982610f4604b45418439095609841e64553876a27bc0a383b5288e274a29dc3b5028e018429d8b0f27fa2a0c2a98a7b13320b5437887b907b24de47db4553a7fa1f1229dc3b5141e0ed44f78147076a4ff43c089d289cf0af422b43b5828e19b403084e7076a018454a8389057e3e3c993812d0a762b2415e90610f4e1dbc28084988a7712e43b4442d885a3eda273c14709ce27c44ea8a09057a1c12273c1470b7e19144e54147828e2baa21ac15b1b05051e57680610cda27dc0a382bd086912fe2cc8fca886b433415f8f8f05923b8c21a84bf0f72329c55c4147857a43347c782c905be051a21ac5990df1093625c861f0b2a09321f0c8db15061d2a1e6c7a3025a29ec21c8a83092e3fc43df874a876b0af400b90cd1f1e0b2416f860d130229d42cd860b0eed051e539898314fa166c2bb85f7028d0cd601092f88667068452842db834229c20a3c609217d018607a814700c2097c33494111375097e03080a3028e03d451582db282226dc522833504bd0b6e519833305b60cd69fc8383216216340b0433384be0b6e0d08a2484bf1d3c25d825f12ea28842cd900b13764dac508425f887212ec3a7858d076a1ee41ec905113764dac5094253a7ce1e6c973424b8c1212ec1e6406181ea028c0a3824b0b4a19a4332865f05921754129943b0cd2504455e89d7086e0182129c6690b4a197c2ea943b0cca0b24a0889f70872018609a80611389092e12980f5028e028c16d825f04964d948508a6c85b703d412981a104bf2adc129c25301ea051c051824b086e04d40b082b7059e4d743dc902a84a703d40a380a3049605842c68b031535092e0b08aa113ee46dca08849f03420b142c28623049616a49fc81e107064c5456f8abd0b1a18241678fc10f7a1aa4395908714ad092e55e858d0c120adc1678fc10f7a1ee47dc8f4b13364d9c8c1854b025a02840b891cb09cd077e210925d09b90776920919b0b5d059692e824a8147051c07a80a302ca19a47a28a3d23be28cc50d8a2b2862) (q (ReplayFast.packedGroup 6 0x2f20f5c11b26ad076e1d68db4838707ac1e84197882a0d9c2094185838a070c01180690171052670a83b51ba503ce0158027069e01bc08540c5862600b205ec3e904b10046082800507ee031495f86730cda135c31e86390c6a02f408d801102d201fc8cd814900d2036490a93a9200a0de40d58e4906924bea008c1050cda04ac05e8f73000a046c33986350c7218f431184d909ae0fdc06292bf068205d40c282df030e03cc23281e10c4604ac95f8175030e084c16f850f032e38e40084197800a113411183a2830f036411b9316830b0ba40f282b11c9217c42f2825b030a0d2c4e88161080227120c2c67303b6280c0c2896c802305841a889e702aa004205ec1050ce619b431a86390c7a136426b800507ee031495f844d02e205dc235812d2482466c96c806b00d202f406c818705be401437382db0c2e4bec29f81ab00560d3c1e78c4b0ce613141d58c5b04aa0aac0cb81da85b7001406283f724da041433984d7257e05c40bb866d0c7a18e431a846b030e0b7c8cd80d9200a1b9c0ca80bd00d201ac03f84d916421c2c2a08c4b02e24904002846b25b204b40828673098a11341d58c5b04aa0aac191851306960b6c7f1836900aa1c245379309098213f434142db85b60d1c2008332864719cc262844d2782076c1e781978b26065a155cc571b260a1c6fc4255806200d463d8d42832f0da402a841926121c2492384c1079a4c620c3d26d233601a40ac82e9189a185c0f092fb035647c20acc07f07f503161fb8105000a19cc33684d70c4618f431c8635030e0314024811b1ee61a6c0b4813f1662485419f81e5275238ec72481cd165246a2062c187020a19b431e80c503ca3e2a062c3f7020a19b433984d7000a11ac96c804d030e18d431c863d0c461364262844d0d36190c0cb8c5f027e2cc412a82df02d60aac062833f043246ec0e686e71896108430b92fb0a7206ac191802b06d20d3c34a8159079e1d642608419086e491a210c2190dce312c062800508d604143368643009a11b459084330e16056696c8c5f04320dcc19183690d2a1d64082866d0d3604b433984c5000a11345068159079e0d2c98484c10b264c6c1e6cff10f7e3f2a0acc74902b20f5c4e8425588d6013490a88111641061e082866d0c7a19cc0c38f730d3605a442692df05a6068210dc67305a6068455b4187820a19b431a86390c7a19cc26b83f7000a11ac0c381050cda04ac002846b0c461a6c626821b0c2e4bec1e6884d05d2078489282550356086210dcc4d08d6013423683fb275a1a24477821b1b15061e92082f3021e04340c381710c2e01bc0149177069d0fde08283f682b331640ac8cf288270d841b48f0688231d249c583631e0510360ff81c903250fee6268b2102360522083c4ef020d0fde339849f0cd905660ac8cda87a3369470943cda04228320cbc1971cc61bf21dac14f1955075e0828672832f35740cb81d6868307ac1a043ad82aa34f21d1cdb719da383c5f38e10872704ac19f43419b4a075a0f5c1eb02a2056c69b41eb9b7205546a2419782b232a2082c005273e185408292d1240a065c33482f301ea05ec0f589f7068205a46268d9127aa07141438df68683080433b8dbd040604d498389b904a225820f5c197000a041430a92050b4a189431c86350726041400281970cd2128c1c686350c7218f430a80f502f60bcc2d292d1273e189434d83bd07720fdc39790c9025637840b683ed0682316ca138ca119ba38a40b0801106a2104c2b489e6832f00140f58105874619a407a810505c605ec111819713a227dc31e84af1c3104161d18005273e19a407a817b020a18f40cbce4d13a212bc4fb410581ea04148de8c9f032e05821d1c64d28a6277a1c9c12b2759013e3258d7b0bba01fc02742f3821e04348a99140834b06941798d68871713242638e1285e3001430a84a505e23dcc1008677058e3364171817485e3001430a817302e20b8c66c82c702ad07ae30a920503d509661b7842e84470adc4dd422193ee274425780f483d74e7c32681eb003e514c4f089b3100e20141e889dc83d7514c4b241dd9b8604c64fb81351375001609881dd000a08840f58060844300140ee80a502c1051e0bd91148263051c0ee800502620b1c17191df014a088c12c8ef28263051c0ee800523be02945b3801f044627ac12c89f51372097409841dd844205ec26282f1090e0774723433f83ca16146c58d8d0ad907760ee89ec8637094402f425993ea12b44f5422583ea3dfa111c2d112d5088600280f50cd2051a0f5c2c316cd075e71e863d1c2504ce128932c800b00141e6401f856e0af44de4005800a03d400f825e826310e43524005800a282418d817b13f227c409889c70dca27540f5896f04a216442c184c51272188c0f28f9f07f60b445028f6d03621d8c3b08fb907b208942a88784826312b420686e8800b0c6c0bd84c50c4624e4098880b101227ac4f2858d000a272c099896705aa09443298f530f7a075c20884131f7227042c281e51f3e27a44eb86910362292481d82228267340c12781eb138215d41104131898a24e4304813113ea10e4327875f1eda11dc4ee4131898a24e418d817b0b1a3b343de87bf1f72122c19f8259075a42c4a248f6d09a604cc0988551071611e42098393100620044b182d504a23fbc11243939d9a) (ReplayFast.packedGroup 6 0xc8a082c005058e004407e84a504e903ce0f68011000a03cc0eb84c5020a074c16380fd0116080c0f9820503fa03541538b0d2772308c9258a0d204a27dc0ac93e7097a0f941f68e8b23762e7461e8e3709521fe46298c3324c10416002801101e607b422682390c4e03f40af845b043603640f2924b040e088c12981590b523f5c02d8105027a04fc5db831304ce00b42068f42820b3dec08382b10bca0412129c4351ca508e6002801101e607b4226801f0437057c06c821a83af03cc0f68011000a075c16380fd0406077c15341d781e607b40088005089a075c82b815f01b2086c0ef86028437116c0af86b11c3a368c6b28d21176e01043c98ed71d9e1b14107c0cf01d9075e079801108b603cc0f68011000a083c07e81d7111207dc301420f81e607b400f81d780220014226815f0d6238746d18d6503fe036469087931cbe0a0c1918ed70d8a273c2028409236503ce0f68011000a0cd400281ed041e074c163808b0406086c0eb80f305be4f9a10dc01124820502079c04722a60bcc0eb846b0bc2185c11c829d01e618ca107c00503da004415290570436083c14f80f5241e0c8210dc00500220a9482b825321be454c179846b043617942f0801f11123d0c0cc84a705be096c80b42a5800a07b4008915305e6179410d801f11123d0c0cc82df23790a7e0f282af05623a2c134810a8507057c22d8d651c3a1ac46d1879323362edc69086c507323b3c1918ed70e6e0d84067841a83af454c179846b0bc22ee40eb4275941a27dc07a84b11e69086e1a48e1c841f0b1c00f831083db0d2c0f6902500221c1a0f6c00500220bc41a582c70506083c2be8b0d0cb20a94062c11b009203f4271827502b20fcc254816d00fa0ef40f680c4841f001400882f10696074c163828303ca1314045810702e60a7c2998b0d0cb208241078647054a034c03e92bf00a6151c10d83ed079e432435d92e90732120c1b680d11c8214e432a8c351f1a105c0208da68507490417985e50f460a0a082c17100fa0412178c2f100220d441a542f1802200141b9905705e10dce0088a0d01ea27dc25890a286a34094383434b802223821a4cee3068f3b6c1a1c4c901e90d06690815e866b490419a433f8022001419a8b0d0cb2036424f820328061ac419ecb5b02aa370a19acf731eba0a0a0afc15f0f110a0e7b9810f034a454c17991f3050611aa0afcc25192e057c6a74323866a056c1918ee2866b2e8c6c1432389963b5a16dc1511a750aae5ab8bb0854b0ee4254428b96ea2eac0a68bc88507185c145425b87ce16aa12ad3b908a6299a129c5db0bd2178c2f6936284530c8407a422381b2088a112c2d31419088e11293168437189c0b8817308d6041c02983ed235907de50684b713a1077e4fb8a0d096203d201dca0d0c1600ea0ebc10d066a043a0daced30716077a0d2cf73248205c2083c44104d203ea082c02d163e515206dc5d50bb611b2027cb17067900ee4fb8a0d085a2742008c1d7009e00ec008800509b6036c0ab82011ee60bcc919817302e211ac2ef8617257e41c4145824323b5036e01d84db000a013c008810501b63dcc179923302e605c423585df0c2e035c1b783e90cda2ffc838828b085618ec1e582430f55036e01d84db009e00440828677036a036c16d8107257e10740acc34713ed041e0da867702ea27dc50684bd13a24e2404f808315861b4a027c1050ce64904083803b09b600440028d7b009e4d5c00e8158809f001401d84db020e00446bd8453083a1a9c1d481051fd2013c0b482df0b56185c23685db1d2a0b6a027c03b020e00446bd81e5027a114c1dd8105009e19b2083d2410076136c0028105034a40940b482a308d6041c1f186d2820f001401d84db034a0a8c0b4846b06de1d0c812863b0c6e074c082834f0c2e041c17441a58076136c0028011020a4bfc10d815903490236129808d27f105663a1845326ae056420e842303ed086e08282a5275219b20fbc61702364e920e3ce21029e32d206fccc9029e391201dc1d70022041400284dd22a6120c242803b1af619dc67f80df0cda074c31d82c3038e0ba411b826b003a4faa0e3c105034b086c6b440df8022001426e803b22a635c4242848305b6069433b8d7b054605ac06f80150c7604144fb82e9141a078425e821513a2071ca0641a58022137401d91530349064e22f90548077001400884dd22a6041401d8193040608020c9c4dd0906121406c8c3d0406466c0fa820703fe19b411484810baa176c2ee89ad107a064c0fb804f162e05a419e834306d907de241802902364a04141403b8446004426e915300760bfc983403b864605ac0b4822305b60014008810500761204114836d0682001426e834322a60aac3a2844d06e6365c12a804118b631ec1b48c0480770c8c0b580050022137403f822305b6188c31b91af03ee17d422f89d100760bfc760403b84b600ea111c2db00220414191833f000a13748a981b5044605c456189f722ee0d1e4e884bd1419088e08d816d04ea0fcc11189d0867f004419f80a6868340148dc8d0122460ba2141cadb26260f0c1c78282867f0c8c0b5807f05b6188c002801109ba18dc8d781f70bea117c19f8ceb13a10cfe4e88223109e0f5467b43238022253216dc1050cd90aae6968da084b70f4c1eb8d1884470f1c67540bd81ae))))) (q (q (q (ReplayFast.packedGroup 6 0x59655a81651525014e3228053143506262fc8ab6830f014c49f414397122262095c2bd12b5045e15b838080a704d4029410f8cda138a07dc6cd01f618aa086d453124d02ee00580ba81f70aec37f40bfa8a62ad205dc207030d004616981a1002102be0d088c480df068449440538572171a026c14f2325012e05f8116808700d41564019807e0ffa006c5fd18c9002e0058d670031002e006804b0a06002c26d85e10bda0134021400b809600340058315028613bc27685d90a72155c3258c311882310c029839b165a4afc5a68b9b07ae01bc1048af080df13b4544405389de13b405d8a5d20e6298a026c04d27f61722026c00d188213bc2768539188630e42f085ed08d2309c22791d88097006400684ef09da14e46219249289e19b2021c4ef09da14e4006800b1872310c5b6844524910066623800d801a006402680490bc217b437d87bb008500660068189009a012c02485e10bda13bc37d801909aa13645a988368033003402685ed0bc21bec024801909ae010e5a9883e803300342f685e10df6016402e848d09c50036095800d0949004e0d98e60801b0064006804309aa13148e5880d001600d427780132466172481781df16a62b2c880915c8087003426c8ce28033003426a84d90085003600584ed09de003426b80530aca01bc6e28019189d01be26b8ce2803330dc59a891107360062029c00d0bde01bc057915300a607fc57f40af801a135c03785ef015e07fc13f924a815f01bc00684d703d501be006820300a7135c0fb404380160c5461f924927d10036095800c803302ec52e400d83fa00340298855008600647b9807d0a122be2021c053001a0774262800b006a17842f685670bde179c276855709de13cc2ec801308da02bc29c81ff15fe499402186910d7e043c086806f01c234ac5a98113170e4e2c5c64053801a159c2f784ed09de014c5a3854505622be429c81ff04fe222c44186b303e5014e00681dd0ace17bc276855709de13cc00980af049e14e40ff827f24ca076c500805303d902be0068af880a72f140ad8b70801b07f4271800d10aa472c05785e100a603ec66c866c81f70e642f685e108da13142af85ef0bce13bc27885d9079e424c9768d2b00e248c40d240538bda178423684ef09e206e2006c20309c6014c25483990bde2d1c26285050ace17bc159800d03ba002c01a85e109da13bc27985390cda0b8c88f81c5033a49a402a873903ae002c18a8733037a074c1eb819680a7138c02985e10abe17bc45386670cd9014e27185ef0bda178427784f101f611b402981b982e22e6c1aa8b53124206e40d041fd8aca12a20fbc4ed09de14e4582816083e7002c5e684f7181507b627684ef1116223444991030dee223a0efc1df0f1e2eb20f5cbfb178e0bf4606400d801a2eec0688bb083b72f348e78bdc83af157c2b382470e8a0774005803503b61bac0eb887e83bf011401f8b4883bb002c1b08363185d076e00580350e8a0aac93486ea83af002c18a8f3c83a72f0c92a8b6e8207111408141bd96762cf40a68b38837313c42778b9b06aa06e448a41b39f0e1c5c0d941b98d2e14d45a741a58086004c0058315168a00d49848c2f170a1042021c04300822df200ec01d00b204220a9c1531781062602e8bae82ef1b9c1fc81bc82b3053c64d4149800a2412082c36f0209046e358833d05b6353a083ce271ad605346ed4105877233a206ec0dd03b605440ad8d3281bb37f46aa814d1b910316062890a81b7000c00040d982922f8c0ae815118fd00ee01d875a818b04d449f40b7a57e0c2200fd14f1ebe3f6c0b480da80230b444ca4005800a004400f80c5016e3f6ca16932f01b2037408d935702090376062801f0022037485080b7265e0014a168177257e04161128cb681bb004400f80b71fb6031499780d90e860014a1680dd03d605dc06992bf23123fcc84a81e104061e841b680db06e2172c0dc834e81bb056415340d982ea2c3432c849f257d03160088005016e50b411281df1de502de00f801101b202dc52d82c3229e031430088e0816f004406c82c9000a02dc82b917705d2069400f858500224fe41c185a9000a415c095862313ee28344ef8107086e04b49f5849b003a3fc40dd87bf204628f415b8af4816f004400f80d9000a04149cf8f450c2a0bcc4e8810702d21d0c626816b038a02dc8dd834f06da109406e850c816f23846fd80b70c820bfc2fa807f0db1041e00f8011067e14cc17f81dc820b03640ac8011000a394c85182fb066a3b8c10182a681b3007c2c28011000a041407e82c3229e3d7c062864902d2036c1b684a321f643841d785cb01b206244704105803e04ac3118011000a041482b917705d241ac07a81a50946095432c41058022088472980f382f603d206cc0f502f607dc72940c5a482057a01dc03b27fe370a01dc15102ba321200fc1ed0076080c0028011003e03f40798f73161a283481282d3196d00ee079801f000a004407e81051ee6057c22d80c5025a05a40b38d2109c614f401d40c583da00440798f7302be036400f81e508b6001431381050a8a15f415880c50bca17c426a83b90fee3ea4234401f800a0044079811b1ee60b1c00f86b126ae1e22082c105000a004407981d301fa3dcc08381df04a5074e00f810781e63dcc00886b11c3a1e2422d80f51a42) (ReplayFast.packedGroup 6 0x56c75182791d6e0dc40408d0907ae395c26182d51d5e46bc87582a3000a01840bc800a8103076c95f80d30412161c0fd816b000a0ebc0408a6b03d64f142d1887a84f3174c13c92a685030ff423a84e284f334241cc92be84eb03e49ab41c582e605c48c4823d04860712106ccfb1d8906061648180826f04dc66f84450419099e36b86b510c5006603b803f018e00bc00c86ea8363165c0d8851884bf004426f424b8a6228ea111c207044508ae024906c839b0b3460a8088833f0ae40ec88510b8217144d1857e832b3f1c2bc41938cd2477a08bc11707c1062e26787630ec21d741ec8495272d06060968a4882cf004426e413f940e389a09ec4070b750486a0884a6822f001423d825e81bb269483989a88177049c9e140b783ce0cea055c3b3074a0622046c17102e60b9405c406f96321db4016401f908200fc2a5401783aa158c2b5828109e9004600b806f0022007c469866904e9007e00888d3002201bc00b849f000a02dc0b082790c7218f40cf858d003e2a840f08ac514660adc56f8a5720563f3c3de855125c5007e0b082e905a60a0c0968117146500460378017011a004424f866909c6007c8ef88811e8a22640ec82cb0c3e058445288e704a20e1c2ba877e803f477c17180fd18524ac409e8267283e04846a64011803e023403780170156127c0b0860b0b1a2304452900b097a22d405d863d00222d848e5818b112102ee2ba83870b1a182c27183fd282222641678fc50f7a1cac2d9839d0632222a055c08d11d9007e046806f002e127c00f86350c72136431e80af0176221405d8167110e10dc0f2838702c21634055813f116a4b8c06e943911bd059e0b38161049623220b3c8bf05a622e425d822a81bb11ac72483f302ce0ac200fc08d00de005c24f80dd110a0e1c476860b0b0a007c7ed81e5229e0b0c0c082c905be138c8f88217025a3ce474581cd083e22b209fc7bd1f950376160920b22863dd496e856f025a28e444084e3032a0ff445280dd0c164f343de87b90eba0f649cb9319117d037646284fd11c502360378017000a2f640378005002e127c0469411066602ec0b08a13026a116205dc2c50c464c9c96e80b1072604fc8cd408d852601bc05b8017000a50441628585093e188c0d0808d05060ba40f08ac50326024495f80bb02e2084c8e5819501ba0a3428782f9177a28ea0c9c005058a50442c2869b0cc64492046c12d03260582008c12d26323fc43df8fc5059202340084293816e490c96f8ab702c2045c511428382e605d48e592bf0d3509e600b806f04eb50440024193a6323fc43df902a816f01bc0028017093e4c9c00282c125ba188c866816901620e4c05b813fa47e2b32058ce8b04e901be00b806f027e24fc43e849f122619a40588437081e19a4a08890081630e1c49289090aea04d415b8299032602c447c4193a11e0b5c490406f802e04fc43e806f028a064c31e893f12160b3c15b813505d6373a0c9c1932822240a0c9c06f028a242c1678135032501be037827884ff0adc6db4279a822241a115c22b0f720f647e688c0827f005c24f8913002e04fc49f863d120a4c9c7c78a39025a065449384fd129d09d68cf8acc827f005c161849f254a16140f2914f23e22c2c07dc069039a1a2a01cc3410235005e07d8017007204fc26c91df04ea03ec26c80171e8a00e409f8279098a018430a942d0952108c1dc93c102d2145a13cd1df098a415c0d682758fbe23ac3ee8161113221044404267810a327209fc4d923be0b8c07e8c29256204fc64e85ad1d161c1a01cc87d0072256a0cbca9104a2262201cc267032e24340b0891d127e249c4858573071204d401c419781f613640cb801684cf005c07d84d920ae10744ad893f032e24d421c8913081e242a0cbcf451f920ff40b0812b11fe23ec18d4017832e005c575425ba102090c113419781f6005c254841d0fe62bb40cb87a71e7640ac25f8a7e832f18ac0b041658f721a140cb4017802e23ac00b80fb095210744768165089212f445a4165917e2a1c455401781f6005c254841d02ca2c3a0c9c2eb1bb5002e00581928447002c11140818016020212ac00b0a21094e0058292848f002c3d540998016026211cc00b275908be0058bd2844f002c5cc422580162e5a110c00b109507c600581f08437002c5884205801609e20fec00b20d507de00583e483e7002c11740f9801603e20f6c00b255107ae00583ec83bf002c23241dd801621b20edc00b2109075e00591da83a7002c7bf41c5801646d20dec00b0a4d06e60058f48834b002c7d64189801615b2029c00b0be5005e07d84a9083a0624029818901f612a41db83a7083a0af40058627002e06943d38f3b20563f2c7dd85891cea26120c4c0fb095210740dc889b031204d45224189831218bc3d3876f156e4d0454a41b98372065c3d3876f000a2adc1138a9483730af448381a50f4e1dbc4948227123d043e815816081f7043c32680fb01fe138a0cec00b0b4a405a07dc10f0c9a03ec0dc84e3033a193426281a1105220ac4918a1f153e0184420939f131d06760d08aa281f7043c32680fb017e138a07dc10f0c9a13140dc819d00c2138c9cf81a1037a03ec3d38f69267a288a0deca21254220e44c841b9821e06740d9c8950009069631786cd21f90676087864d021a138a0cbd1eb02c1)) (q (ReplayFast.packedGroup 6 0x3b14026871507320ee465283f500a21a82026c04d1b3e3adc22a914680f701346cf80431a12006400d80951d7a1d540948d5900f602f43c9814d1d6d01ee6ac80431a12382c35f86d501ca031c03d40e58086342470582f50d263abc0b58dcc812b382c0218d0903f602546ac8e0b019e48646e640959d8e09e40948e0b009a367c00d8095194a124c34f844d07362dac7594095809a367c0218d090032034c61085cb06ee3adc759845503f21b8c39a407b994a01f43518ec4809b010c684816d0e0d010e04a844d1c16010c6e680811d8a4ab46ac804d01823b1c0728d9f0f261b0435f90390daa05fc265807a81cb010c6e681690e0d0256763801b01ea010c6e680811c163b1402684cb1d7a3484652804b079e0f6c25984b71d6e232c7a2835281033b1c7058ebf00360d0a03dcebd1a4243a4652404d808637340268d9f1d8e382c762801b23961b646908ebd00f3132c07a404d808601e46e6403f807e0cac026827b04ce3ada03cc111000a382c762801900362ff414388531ce601e436c8177047609040e9812080f33b1c705801b255a0d0c75f4043814204b40b891cb0086367c6ac80e51c1604b429980c1003601e48b4903b0daa3b1c0bf809509923af475f8081241901e67058d59025a14cc0218d9f0182006c03c817f1d8e02541ed84c91d7a3adc75f836f17d901e66ac86d720720f3c705801b1d8e02541ed8ebd1d6e3b1408280ee808735640728e0b025a14cc03d80c100a21ab4365904b0272010c36086b524ed010e02181d90b3a04b4050811102de0b240728e0b006201ec060803f0e6a097441986b900f23f4c37982fb0f9501e622683cf035e06dc340835706620c0c1a68eb680a33564096853308f9010e021812d014205c2021d1cb025a14cc7058d591032006c763809509923af408e8ebe807b0014440402588a2131c5bb40198e0e010c6ac80251d7e00646e6816902d6382c6cf8ec71d8a342422884c9018200f43c98ebd0d7e348436a86d902fd010e00c8dcd00da467a012c06d00e2006c24840199c16009400c804307723b12021cebd0086342400d80511d8a0014a0884a480a301ec3358ec68087009400c804317fa01e4028918907de091c4704079875e3b12028cbfd03ae090c383404d87720ef475e820f1d65009600c8399025a329403c80251c1609141fa869f0d421a74361851b0e0e05b46cf8ec701ce044c256813a804b382c6848007194a00641cc804300d2006c026869f08de0f3c20182591d790066096804300d201c400d822b000e342470580c1003210a45f983cf194a09149658ec7005e014435686ab09921a547628ebf250607aa00cce0b018204b4036806900e23af41408019013e009401083cf22d21ab434a80310212356200cce0b194a091400c40259d7a382c03d809f004a0d3422682831b3e11847638ebf033247f43a3847e8507030407381130d8a0bec8d988251d450a061b08267a5b23aca115ce0b0086006c38a8ebd02064afc096906900361c546528c67005e3af434f87db0dd6102c46c41eb8f3e356475980e5062d053622a8ec680873b14021801b0945048e9e18eb280873b147058043194a0e6475b804500da01c400d80c702463af41d88eb306b224bc2378dcd233e1244a194123818e00bc75b804506b60534081930880870e6475b83b9077a3af47598e0b019e048c021414d9d6e048e1e98ec6808701141b080350d221c74497806d00e2006c08a930900861982081c4cb1d8d03be8cc8ca4810335641ab837b06ea0dbc75f8eb31d6e0c141ed844f066e1c7c35a810280a3030427d86de80373b1400d8d9f2396382c6ac80510a661b640ad8ea30ece1c1a028c12301023afc705801b1b3e135475e80cf1d8e13140bf86d50db61c7439b80510906118475b83d3022a03bc95387fb1d650146091805110e9048e0408ebf0036367c093844d024601460408ebf09aa3af400d8d9f239635640a68d09257a14cc2628e0b019e05fc36d87371d8e014403e80d303d60f3c2d891df2311014600d8d9f01023afc26a8ebd239635640a68d09257a14cc2628e0b019e37340bf86d72072049c65288610d3e0ddc1cc8051064907ae95f92e907324abc759414d9c163b1c00d8d9f024e02549608dcc812b05343b240818036367c02484750021006e26281111c163b140408ebd09aa3b1c75f8451012a0044023801b04561a8c3f38ca500c205740458ea2812b3b140408ebd09aa3afc7638451002208ac3eb4081812a0204762801d0021025604a8d090102382c95681291d8e37341eb8b7f089a11542338eb6812b02047058ec5098a2ff4023809503b64afc0089153077a4ab49938eb303d6018429241eb9d8a025404092bf077a3acc01a80470022454c0bc8bfd24e206940708e0b089a117c0898eb706561b1204ac04701023b14652809503d6091204ac0470102382c06783fd098a05fc36b903904ce4b5404a8eb307324b6475b8ec709c6207c13cd2ad1b99099e76280791b9a07ae95680108103382c06784c51ab2020436c81ea8103356470580cf098a0a0475f9219010107ee0b581fa8103373470580cf098a02040f5c26702fd0206040844d1c1613140ad8ea303d60a8c0fdc2f51d5d07ae030814481033b147638e0b019e04442628bfd0f261b1436386bf0e6e1abc38486d502fe) (q (ReplayFast.packedGroup 6 0x3d8c17b809e81270e142c785b30f7a1a1a03dc8c100f6120446f84e911da18741c2858f0aea0c64225839f012240ac3de85850eba1dec2dc81d5271d01ee476810311a623047ba93d3032a237a006c139116a05bc1cc80af0c7a01ec04988d3001a23b425e8f28801b2304469863d056a0e142c78575012a03f482f87530e561cc436e857907be0f7418a88df01420cbc9cd800d026e09cc09d40fd91ce12e443e88c9032603f444083451131024e60f801080f702bc31e816f0732109c049807b01e902be05780f50732109c45a816f001e234a057c0af032f193408e803e815f02bc3bc4177873212a20b7c401116905a607a84b7116902be33480ae82cf187c27c414d827e277a07dc1e523e24a9407d81aa827f004c08e413ba2a60042097c12f007d04e60bc803e826703d41e488c081e703cc43e40ad8b5202b2097d411020646da091c179106a06a428581d10421016602c93f8824314c40cd411da36e5044081867282230b8c7a1401382f24334a0882e3002504162b1855d01ae06e2081c4d909ae03c2029c05703ad005600a805281e300540b340b7802a097a037c01500dd004600a8010809f0054027408b802a09aa044c015052901e600a847280ef00541174073802a107a035c0150375019e00a8b2680bb0054592405b802a2c7a02cc0151631015e00a8b16805b0054016404b802a01ca024c1350ae643c43d3876f1ed20a5a023c01d008e19d4002939f098a018417290cc808f001444a801d009a286c00e804d008e01240258989032e1472025c01d009a011c024812f0036260a024c17d05ca0b8c2cf8613003a01345498a1b1026261a023c2bd056e287200ec669008e05f417182e50b3e184c0028625002a1614162851500ce0074025927f00922c8a025c015071a3e7c03580498e2602da00eca1b003a261a023c669008e162c0d98005009246dc162804b000a007402b82cb04ba0adc07a898702f6169403c824f1c3614e43fa90e527ee19e451b40578a5e20d406e404b800a02244bb804b0a5e20d412540498366189417285a701ea00142c282c52246015c0248a1a80af07848c081fd072a1fc2023c669036628f402382e501ea012615b817b059604fa023c9a9036628f400ec2b701e601da00ac7ef008e01240b8801d00b2015c02d805d002a1f8400280470092022c56640398072116a077c2051ff1028e17180a281cb0b0c15840bb850e39e205ac1e10426086411b8222813f163ca0a40958cd23d12044c2d1059625da042c6c9057a0adc521408184a2220203dc63d0149019e28a82c503b90136021816080370b2c12e82b9267a04d400d40438086013403d864d00ce477c9cf945315562a6c61d8aa080cf1694021804d010a09440334051871a014203dc07b04a2093c04080858c9a02140529057035a2202042d453132502062d291df05ca4ebc059831f02fa19d412485d5268a4bec6cd407b8086013403d87a71ed21ebc3ae82b90ae64aec2da852f106a00fa03dc5732389019e15c85730c4216440ec82cd00ce18b42e085c5039a022405087030eba1dec9cb83831fd9019e0ec85910c421ebc3d38fb90eba3da427a9397270e02841fe9336809b0134033407986021c3c386875d1e9621742da406780ce06b4475407796c64134099405382f22c9c029406b8b0e078c0c440678b4a3a0432680be80a3161c0c440438086013626289fc8097183c1288fd103623f742a4878a8087010c3268a2328a6415c0d688988087010c44a82e32562193407a800501fd010e17184c51fd500fe48280051121006e85c85c300c5006622f820480270b049528585219a4c9c83281bc800f382c0038ebd003601e4763400791c2013475f837b00361244762804b002600640038dcd10de0edc0268ebf06f600fc652801b17fa019c38382a300863424042882d07d6089c05a404b809a3afc00d839900961d34684404b807e32940038dcd009a3afc00c801b0096367c89b80f1024e3e74763844d1d6e0f6c96586ad0e421f0c091404b807e329403b8399009a3afc0038dcd1d8a4ab46ac80c70026006c071804b089a044c36286af20960f3c870879680970dec2448365079e012a021cbd505d900fe7628013000e373400c801b1a423af408188788027001c6e6804d1d7e006400d8ec5255a356436c815b1a423a8c7638ebd0996251400180db1255001e0268ebf0032006c5fe812d00a200fc0a882450c0e076c8a98ea324e2001c139928300423974035835706ee0dfc04f80331d663b241cc8012807f00fc04a8d9e807f01ec028804d1d7e010401f835706f60ddc1bf83711d7a3acc7648eb7006a4e1418280550d5a238438d8db10086342201fc07b1d8a013475f801900362ff49418d5903b633ec6848ebd006201ec7629277007e1ae203dc04d1d7e006400d8ca500f604a48828d9f0922013475f835706f61c6475e407b9ab202046528051025a013475f801b00f621849788ebd073243844334095809a3afc093801b01ea12441bd91c2810332940268ebf0036020405d8d9e8103013475f801b090e11343ec407b8d421adc4194051809a3afc00d80cf018e3af4652837b0419013600d83431d8d0066040807b1c1600648e14043a57e08241cc831d1cb900660218d0900321d5409487071ab2010c6848e0b003605ac6e685331d8e) (ReplayFast.packedGroup 6 0x2f94218842f079e0fac074833701560c0c11e8087020a00140bc8015034a110a01dcbe5007500d600c80df0016008433b8be5004a1b8401a803b817a11aa01ac0210032002c0c880f50642196c33891b7127100a672780c9064d009601c8025032100660058677025242d433b8231040a04a400580190062117c04940198cee00845f280390016006422a819080331b840ab87ff008a0d841e280350082006464880650196294c001923b0321006602080cf0e6a03b4362400b804219dc014800b003200ec11880bb015100ee0108677220a00e40509080803319dc1188029001644142ad855500ea00ec26e801907e101d633b80290016441403a8157012a138431d866c812b19dc882803907d200c40c88455126901d61e7803901ce131411880210cee193405d819107d200c422a915b022500c6719814f1981002e2628031001601560d681168017156c018867702ae001413781790aaa08c402a84dd00160fc202ac02102da00c401dc3e9204e0502018c67702ae0014139803b004205b401c80e7008213140184029898a055c0108677005202bc002816d04e600e401d804101ce00c604a80d70066113408980a1017201d414380550392068c06480308067028c08b403180661b043629039036e0d5c2158399012e00c204ac02102da00e433b84c5046202ec26e8117040a185c0508185012902be0148231004219dc12d80af01771374270865b040902be01086770153441401c82ef014308fc04ac28700a900c617f8c90805300841188029012a19dc05082050062138448282eb08f619b2018c65b09c100a60028029236e0132014c67702ae0014139803b006600840b6803901ce01041378179266a13141188117089a044c36286bf01521b8426e8129001604240149343045a06dc7338030815307dc15091768143137404ac3eb044e04140fb40218cee055c04a8141046244140108f72812b00e414281c68063033c648402184de05e48db81250cea19b426280210062086a02ac1591bed0116715814f197500ee6f7814f193100e663a814f1b2100c62f181ec804300149938060801300240638e1c801300e400487a5007600246d180211aca038c0188041276100ee01c8edb06ce0d8c1b5835d1dae3b3c7728ed10012368c6078287012a39e201cc03b1c3a030426280091b4600846b280310082015468680a100721e2408d8ed7008a3b8c34a83d70d5a4c2420c80a9073209443008ea2814300ec70e80c1098a00246d180211aca00c402080a10dd5015601d80550143011407f8ed6808b00ec70e80c1098a00246d180211aca0d6c1b483611da23b947678307014205fc36a86bf0f26113402240a180421e248d2845a80ab00ec70e80c1098a00246d180211aca00c402086eb0d22046c02a86bf000a05ac3c990cd089a0182049c371091d01560108c0f03b61e2201dc03b1dae387407a84cb1dc500ee0108039090e11340108d650012451c6d140219c3a3b8c01084c50996132476b8bdf1db5008607a80a1025200246d18e1d1dc6303c0608021089a04249568205005203846eb845f022640b476886c51dc200ec39184d5234a3b5c76783d30229008677180a11c3a030409480091b4638746078109255a0814014802101c2375c02a8ed1103e115401d81131dc21a8c36291a51dae1c8c0fc8ece80ab0dc4057944a808b00246d18f990175002602a8e1d1dc6002426584c91dae3b8476d81270125002602a8e1d01fa3b6c093813700123dc48f28489167e0ddc1bd837f1da23b3c76b8045006a321a004c0fd1db6002470e80c101fa3b6c09b80551da2011409c8ed706b6485c6b280310dd504e607e80ff1db5030606780c11dad04de02a8cfd026d03f623a80a1816e03d202acee31c3a015476d84c90141015609380551c3a3b8c05084cb216a3b5a063c0c701fa32ca050c0f500ab11340508e1d098a05a476b84e3019e1184768804506b604e46b28031261201541cc8727022a4b3c7678303268504e60b484e308c6303c10240ff89aa3b82060c0cd018e030409d8ea31966343420e80fe8143028409c816982423b8209cc0a1079e3b8c76b84e307a604e2050c0f502d2387477184cb09923b5c0508eda82d338747718347079e3b8c2308ed107a60f6c76b87c11a1904ee60780cd018e03047518cb31a1a4afc8c483a9077607ca09cc73f1da104de8e5811a8243135400840ff81a6303c0ff81f5040e397c0fb9189176a08741198ee50d9e0a4473c8ecf1da2060c73591971e6103f660780cf019a030476b8ea31a1a4afc2c383a903ea07dc0f99188815f185c24640a186f62faa04ac30717de13fc0e58521031a41c40c4409386f6469a048c08b03c2161c58a8213013a069c025400f85c621f2006c8b5001a003c47588ed1fce234a007c00d02ee0034475800d116a0e142c7816f0aea186c00788c1043e42243d7872b0eba21a41d085b9062a024412788df00f631143bd88d303aa515c096887d0b024394614930a80f7193407f400f916a05bc1cc842700f622ec0078aa080f742243d3876f01ea4e4c469400d80f6003445a838502de024c3348f7511be23042fd8121012a239a049c00d116a05bc1cc842701ea234c257830e80f7003445a858f02de15d4476807b01ea05a4460809311be5084394872b0e5a3cec3b187910de2)))) (q (q (ReplayFast.packedGroup 6 0x4c4ac402580ce0582011c01300e1007644e800d1165005e009804d0ce2004c43384a7045100560bc85a900d602cc03482570f6e02b468189a1031e07040ef8023004e07a2009c12f002a004c25191b71121005609780f5002a04bc00984a3236d005600a8005002e007449a84ad12050076002814500ea03146df4017800a004c020812f0945004e00a801700260b14161800500ea0514039801d02624f64294401d800a240c002801d095a24d200ec12f090e391a009c03f027e0474a0891b700260054097848701ea005c0b0801d028a011c203802b1c8e3b6478f815d0772332a00ec161282246dc0098015025e121c07a801701b2026c351809d0092472c02f8047079e0232009c017004a0014a088013025e03d400a817b1c3200ac00e811c805712cc03b4025825e00544174013825e03d415b803f002611dc0a68a22802704bc07a8015157a28ac0098261004a2b5200bc8d3002e22d400a812f01ea2304099813d02c1005e097819711da067444c862303fa220416685a500a20e3400a88c901ea234c256843902c22304099825103160ff48fd80170c220cbc37a87411edd005600a8149002a2242012c2c31e8605340c081e501c9005608e8025002a0b148db81790b0a04bc31180130c2a086c0a2802b088210fc016805b0946089402e808f00ae0882012c01528221794132826304c20474012803700a6199c0978065123a24fc07984af1c45014e00a826504c6098408e8037028a0b148db85850c460b9c7cd868f0fd602d4029830d04e209b41cb808302c500de968805905cd00b616291b7025e188c2f18441087e00ac016809b0945005603e8585002a188c01b818903c6079c02d8179282204bc339821b04ca04fc30a8239236e021c04986a300dd024e00a8037224604fc2c286230312078c0f3805b282204bc339861502f2086c11c807d010e02648c481710232188c0bc81ed058a09da043d411058a188c29582110d3609b203ec585002a188c01b818902f2504409786730c2a0b1494f81f103da09da01bc07d002a5044162812f0ce616943f5865d006e4f8c6c540378b4a05d48c480d5006d01f609f8015236e504416281790b0a04bc31187430ce616943f586150b3e09d46c58123237646f419482530945005600a8615023900568db812f002a0e4425140158c460b148db812f002a0e3c251402b8056008c00a401d825e04cc00e816080f7167c0078e8080ef12bc55e4075825e03ca039c12f01e901c6336800f0ce900a69c9802880cf017c4ad806712ba1dc443e406d857a21f2033c03b01ea27f402fc03b01e6019c01f82c500bd019e09f803e80bf21f44858145018a09fa01dc03b025e256a01dc03b00be18a201dc03f00ce50444ad803b10f9019e485805f12ba00fca08895b030e21f202fc03f001e21f449f806712b600ec48580c50576018c3d38f6900bd00ee15f803a80cf003ca08803e806f169c88c803680c718bc31885c30b8a1524031829a80bf4cf443e400f8cd21934086864d0342003c33484c500ce0584511805f155e0d144c9939f00c201ea033c6690c9a0684007817d0b3e184c1728161144602fc409899280bf288c15c80be801f003c010d0cd007d003e171865b0cba003c48282a905460b8c170862502f203e402f80ef004203c48dd8e8b0faa2d7c039405fa51201da007c06701e2003c17182e10cd223fc1fe81610b2209444ad82bd00bd019e00782e305c2196c08186250c9a0684102892511f2080433b825104064c1a010c261057e4c9c077802108a603c2024c1b5038601240ad81551b76131c6df4065921e169c2ac4055a55a3fe2027c8a1001a2342024c3fd0f32132c2638d46808b12941144031858e00c2020c58515860b0c9d580fa805315cc1c4858f095e14dc203809f28620f7c1ee84cf01860d7c89f40218052008433688e080770af400440299b1600ec014865b11c100a66c5865f004200ec0f28675020608448ff804105620b8c16488150dce085c3138029040a03c40a5887d025601146bb81cf1b59011629793490d320372014c65f0cea040c014887c80830b8c154826904c246a4036810b061500ee98f8f4280730044272403585b209743058b82806740ac75291c480631acc004402f85760122014c1011af5009633480f48043189c1c94019857a1742005c00b00420064101894c802b019c00a832d00b50086005801922a200840ed8523121a3022010c0192652080200cc00b00fa034c014800502da46dc993802505d2006411a8021014e05442b040218016006401492bf02da00bc05981c5077e08d411f8209004200c47028e2b1c7a37bc1b080d1239d00c61e082ff1cb63ae43768eb0804339bc6cc8df71d063a3474380cd008203b426586c50042113439a402f8016054c5e0820305fe2fda014cf9103b50066005807d01a62e940ed800502da46dc00c8025809a023200cc00b174a076c6de816d1b1201046f28005264e4afc1748b611eba08fc1df81c507824acc6ee804f1bbe038426580ed00421b14982400b8cee002c6de801917ca362417f8dcb01aa0a1c0e48dc6804301540194019801636f417a8dd8801700d400c80df001619dc010823117ca00e40738191004a114408986e10d8a1c8c01d80f50942132401780bd00620d74022807106fa498c014404581ae) (ReplayFast.packedGroup 5 0x101c023801b00d206fa019c0f50092010c02b80470032014401980410b4e0b949cf824d003500ce023858b09d607640b380368053022c3834007807e008c15f8161000e0afc0f28fab264e009416f80b0800f07947d5800700520b7c012402980320bbc1288028805f05cc012401d803a0092014c03d057e010401180288033008c00c8024804f01ec032400f801e477a00cc027276d005600c81350b86005424b402d88ae006a014c0170011007e0b2810e803b00140064017857a005c01f82b500da4b744408f8f003a182c9e687b90d0a434446782bd002e00fc15a806d25ba220400e860b279a1ee434290d1264e04b47c78add1179007615e88ed002e0af400e8027001e4edc43e401d802e0af415a9009003a4c9c02e826100aa011200ec261022221f200bc2bd001900567de806280270184006c05b001a050c476400d8026003407a800f23be21f2009c8c10bf2220444c82b9253100360b0800d003a2264262805d057215cc01986cd0fc61f9457687af0f4e1ec442087310eba1dbc2458013005222da009c88103c221f40fe85a9016631245aa811f04aa2cda006c01d1132131402e80130ae60ae40168c4900661f8c3f28aed11522104006873b134e220443e88c9002a005a00ec87d003a010c2b9889905721b343d787a71f721d743b7802f1102094400f809f0fa500be31285a7273e075c46483830f0a234a00ec4c511320ae401686cd0f5e1e9c3d887310eba1dbc245802f00860074006804f0f9e1f44014402f898a03cc038402181020094128802100e60102010c041000a0ad415f802312ee00d44d880a501ea0084164802f133500d63a880408037232449a801b006a03d403582e300e900d649a8035003606cc49a401b957a014c00d8a2a806b014c56a807714560aec01a4077800a014c03b87b90d0a43447c78ac680ef098456a80531f76265c3d1812d157a182c16981ee80eb003c8468021801e50b403e8021200201d403b84c500c22324459889711020ce4472407d80fa01dc49e407d80ee003c800942d00ea23f44a8891b0a9a24ca03bc00f285a000405b403b801e02da013c02105c600ec07a8027007e433415f865b05c6051c43e402780b6008c0d980a5004d01d600792b080e70af4011800880e3008c728403188ee04f2009c0130061011600980448087004c021406f80260212035c01307c101a6009828880cf004c28240658026516202fc0131b0d0176009867080b7004c475405980262c0202bc0131525014e0098ad280a3004c521404d80261292024c01315d5011e0098b068083004c4d7403780262ad2016c013094d00ae00984a8804f)) (q (ReplayFast.packedGroup 4 0x1600084e1000500060128003098a02dc002800100d5001600180b7000a04840058017255a4ee422d82090025005e32c8c490409004e95693b908b646bc13e400b800602dc09085e508c6004c00581708027000c05b800502424ab49dc847108b5000e02680310046004c01084870006116c075800726ad004e07a802d0026000c00d80f52772304400b403181ea00b601183208043008401188d4804300b401180f514ce0084190402d80461962013c205016d00860018c108037036c3394017809a299a00acbf902c10036003800c8027008c22e400f804a003c00c8043002a2a0400b801b002619ec5504017804e005457180191466003c9cf899b002e0d1200ac043001e006400a939f00624e7c2b98019071200b48df843716121eb43d387b3095e1cf43b7871101ea4c0403a803b059211d401085f9002e4f2c006402da73e15cc00c8a23033e264a00ac00f0032004c00d84ad008600b450d8017002a0032016c0190ae601bc01640319046286c4138841130d009e0118f44801f0064024800f004a009c018806100b500c60218057004e006c0188036801f00cc023801900a2003c020806f0689003e00780248067009407a80490086015c019857100b200d49cf803d006e101c9c987530eba017c2a1403d803214bc41a801c806b) (q (ReplayFast.packedGroup 3 0xac241858702e200bc00781e11eba090c0488273042a410c0e9400f85d200ba004d1cb0009001e004800700dd002e312861503d900260028003098a00243128019004a018430a8026801300fc00482bf148a007c0284005800600140038025098a0184008800f0016120c015800123e6004c01482dc802700740008107196e1d0c9ab807f013a03dc02580790b7a141a005c003000e00942628061000a00ac2c38011090600048f9800b161a057c0b5820b03c2022c04480148017000c0038025003a131403080050022120c015800123e60ebc1de90e505d20244045800b235e019a005c001051619540eb85a30a71) (ReplayFast.packedGroup 1 0x6816100460024002800300021314003828f003a0094030817923e6002c8cf803909c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32300 : (runProg 6 (evenMask 217) (s32300,get4 s32300 0) p32300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h28 h32 h46 h64 h78 h80 h86 h91 h96 h106 h109 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u92 := (R u28 Z1394 28)
  have u26 := (R u32 (R u28 (R u27 Z1395 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1399 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1400 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1401 27) 28) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32300 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4265 u26 26),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1115 86),(R (R (R Z5405 u26 26) u60 60) u124 124),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2033,Z6542,Z2033,Z2033⟩,⟨(R u121 Z2981 121),(R Z7427 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4781 u60 60) u78 78) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1340 u92 92),(R (R (R Z5729 u60 60) u109 109) u124 124),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6775 u46 46),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3323,(R Z7604 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4938 u15 15) u26 26),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5860 u60 60) u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2600,Z6972,Z2600,Z2600⟩,⟨Z3593,(R Z7805 u111 111),Z3593,Z3593⟩⟩,⟨⟨Z811,Z5259,Z811,Z811⟩,⟨Z1865,Z6202,Z1865,Z1865⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7169 u46 46) u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4517,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1135,(R (R Z5547 u106 106) u120 120),Z1135,Z1135⟩,⟨Z2065,(R Z6626 u64 64),Z2065,Z2065⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7457 u46 46) u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z281,(R (R Z4841 u78 78) u109 109),Z281,Z281⟩,⟨Z1475,(R (R (R (R Z5765 u60 60) u106 106) u109 109) u124 124),Z1475,Z1475⟩,⟨(R (R Z2395 u106 106) u109 109),Z6823,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3375,Z7650,Z3375,Z3375⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z5012 u15 15) u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1738,Z5990,Z1738,Z1738⟩,⟨Z2649,(R Z7028 u111 111),Z2649,Z2649⟩,⟨Z3645,(R Z7836 u64 64),Z3645,Z3645⟩⟩,⟨⟨Z894,(R (R Z5295 u60 60) u124 124),Z894,Z894⟩,⟨(R Z1948 u46 46),Z6274,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2844 117),(R Z7253 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4637 u60 60) u109 109) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1173,(R Z5583 u120 120),Z1173,Z1173⟩,⟨(R u121 Z2125 121),(R (R Z6690 u46 46) u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3203,(R Z7477 u80 80),Z3203,Z3203⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R (R Z4865 u60 60) u78 78) u106 106) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1533,(R Z5795 u109 109),Z1533,Z1533⟩,⟨(R Z2423 u15 15),(R Z6865 u46 46),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3424,(R (R Z7682 u46 46) u111 111),Z3424,Z3424⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z5034 u15 15) u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1796,Z6050,Z1796,Z1796⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7073 u80 80),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3719⟩,⟨⟨(R Z967 u91 91),(R Z5354 u26 26),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1970,(R (R Z6336 u46 46) u80 80),Z1970,Z1970⟩,⟨(R u57 Z2916 57),(R Z7305 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4722 u60 60) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1268 121),Z5696,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,Z6738,Z2224,Z2224⟩,⟨Z3259,(R Z7538 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z387,(R Z4892 u78 78),Z387,Z387⟩,⟨Z1594,(R Z5827 u109 109),Z1594,Z1594⟩,⟨(R (R Z2504 u80 80) u111 111),Z6899,(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3489,(R (R Z7765 u46 46) u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z675 u46 46),(R Z5194 u26 26),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u4 Z1831 4),Z6122,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),(R Z7134 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3759⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5380 u26 26) u106 106),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2003,Z6422,Z2003,Z2003⟩,⟨(R u121 Z2936 121),(R Z7385 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R (R Z4040 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4277 u26 26),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u86 Z1119 86),(R (R Z5414 u26 26) u120 120),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2040,(R Z6556 u46 46),Z2040,Z2040⟩,⟨(R u57 Z3011 57),(R Z7432 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4792 u26 26) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u27 Z1352 27),(R (R Z5740 u60 60) u124 124),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R Z2290 u106 106),(R Z6783 u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3335,(R Z7622 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4969 u15 15) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u65 Z1692 65),(R (R Z5867 u60 60) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,(R Z6981 u64 64),Z2607,Z2607⟩,⟨Z3613,(R Z7813 u46 46),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),Z5266,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1885 53),(R Z6218 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2806,(R Z7184 u46 46),Z2806,Z2806⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4557 u106 106) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1154,(R Z5555 u120 120),Z1154,Z1154⟩,⟨Z2078,(R Z6642 u111 111),Z2078,Z2078⟩,⟨Z3158,(R Z7462 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z306 u15 15),(R Z4848 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1485,(R (R Z5775 u106 106) u120 120),Z1485,Z1485⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6842,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3382,(R Z7656 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5020 u15 15) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1762 u106 106),Z6006,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,(R Z7036 u64 64),Z2661,Z2661⟩,⟨Z3671,(R (R Z7841 u64 64) u111 111),Z3671,Z3671⟩⟩,⟨⟨(R u86 Z908 86),(R (R Z5304 u60 60) u124 124),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1954,Z6286,Z1954,Z1954⟩,⟨(R u117 Z2848 117),(R Z7279 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4662 u60 60) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1179,(R (R Z5660 u60 60) u124 124),Z1179,Z1179⟩,⟨(R Z2159 u46 46),(R (R Z6700 u46 46) u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3208,(R Z7481 u80 80),Z3208,Z3208⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4873 u60 60) u78 78) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1553,Z5806,Z1553,Z1553⟩,⟨Z2461,(R Z6874 u46 46),Z2461,Z2461⟩,⟨Z3441,(R Z7687 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5040 u15 15),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1805,Z6074,Z1805,Z1805⟩,⟨(R u53 Z2725 53),(R (R Z7078 u46 46) u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3729⟩,⟨⟨(R u68 Z1002 68),(R (R Z5363 u26 26) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1974,(R (R Z6348 u64 64) u80 80),Z1974,Z1974⟩,⟨(R u57 Z2921 57),Z7333,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z3986 u26 26) u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4730,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1280 121),(R Z5703 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2236 u111 111),Z6743,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3293,(R (R Z7565 u64 64) u111 111),Z3293,Z3293⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4898 u60 60) u78 78) u120 120) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5834 u109 109) u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6916 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3496,Z7782,Z3496,Z3496⟩⟩,⟨⟨Z743,(R (R Z5200 u26 26) u109 109),Z743,Z743⟩,⟨(R u4 Z1837 4),Z6146,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),(R Z7141 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3775⟩,⟨⟨(R u117 Z1062 117),(R Z5385 u26 26),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2010,Z6442,Z2010,Z2010⟩,⟨(R u121 Z2940 121),(R (R Z7394 u46 46) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R (R Z4109 u15 15) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4302 u26 26) u60 60) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u86 Z1123 86),(R Z5528 u120 120),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2047,Z6570,Z2047,Z2047⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7446 u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z228,(R (R (R (R Z4796 u26 26) u60 60) u78 78) u124 124),Z228,Z228⟩,⟨Z1450,(R Z5748 u120 120),Z1450,Z1450⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6789 u46 46) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3351,(R (R Z7631 u64 64) u111 111),Z3351,Z3351⟩⟩,⟨⟨Z493,(R Z4997 u15 15),Z493,Z493⟩,⟨(R u65 Z1703 65),Z5954,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z7009,Z2611,Z2611⟩,⟨Z3619,Z7821,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5273 u106 106) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1907 117),(R Z6234 u80 80),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2810 53),(R (R Z7198 u46 46) u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4577 u60 60) u106 106) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1160,(R (R Z5562 u109 109) u120 120),Z1160,Z1160⟩,⟨(R Z2082 u120 120),(R Z6658 u46 46),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7468 u80 80),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z322,(R Z4852 u78 78),Z322,Z322⟩,⟨Z1498,(R (R (R (R Z5783 u60 60) u106 106) u120 120) u124 124),Z1498,Z1498⟩,⟨Z2404,Z6846,Z2404,Z2404⟩,⟨Z3390,(R Z7663 u46 46),Z3390,Z3390⟩⟩,⟨⟨Z606,(R Z5024 u15 15),Z606,Z606⟩,⟨Z1770,(R Z6018 u111 111),Z1770,Z1770⟩,⟨Z2667,(R Z7053 u80 80),Z2667,Z2667⟩,⟨Z3684,(R Z7848 u64 64),Z3684,Z3684⟩⟩,⟨⟨(R u27 Z935 27),(R (R Z5311 u60 60) u124 124),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1961,(R Z6302 u80 80),Z1961,Z1961⟩,⟨Z2878,(R (R Z7291 u64 64) u111 111),Z2878,Z2878⟩,Z3878⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4681 u60 60) u124 124),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u32 Z1191 32),(R Z5671 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2196,(R Z6712 u64 64),Z2196,Z2196⟩,⟨(R Z3233 u64 64),(R (R (R Z7485 u46 46) u64 64) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 (R u27 Z1558 27) 32),(R Z5813 u120 120),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6879 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3454,(R Z7753 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z655,(R (R Z5047 u15 15) u120 120),Z655,Z655⟩,⟨Z1815,Z6094,Z1815,Z1815⟩,⟨(R u53 Z2735 53),Z7087,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3737⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5370 u26 26) u60 60) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1981,Z6370,Z1981,Z1981⟩,⟨(R u57 Z2928 57),Z7356,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4003 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4740 u15 15) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1322,(R Z5716 u106 106),Z1322,Z1322⟩,⟨(R Z2240 u111 111),(R Z6747 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3314 u96 96) u120 120),Z7576,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4921 u15 15) u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u28 Z1607 28) 32),(R (R Z5840 u60 60) u124 124),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6940 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3536,(R (R Z7793 u46 46) u64 64),Z3536,Z3536⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),Z5226,(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u68 Z1853 68),Z6162,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),(R Z7155 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3786⟩,⟨⟨(R u86 Z1103 86),(R Z5389 u26 26),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z2024 u111 111),Z6462,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2944 121),(R (R Z7410 u64 64) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4190 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4410 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1127 86),(R Z5538 u120 120),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2055,Z6610,Z2055,Z2055⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z7450 u80 80) u111 111),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z254 u22 22),(R (R (R Z4823 u60 60) u78 78) u124 124),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1471,(R (R Z5753 u106 106) u109 109),Z1471,Z1471⟩,⟨(R Z2319 u46 46),(R Z6802 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3357,Z7646,Z3357,Z3357⟩⟩,⟨⟨Z526,(R Z5005 u15 15),Z526,Z526⟩,⟨Z1729,(R Z5970 u80 80),Z1729,Z1729⟩,⟨Z2635,(R Z7018 u46 46),Z2635,Z2635⟩,⟨Z3637,(R (R Z7829 u46 46) u64 64),Z3637,Z3637⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5283,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1924,Z6258,Z1924,Z1924⟩,⟨(R u53 Z2820 53),(R Z7223 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4609 u60 60) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1165,Z5572,Z1165,Z1165⟩,⟨(R u57 Z2095 57),(R Z6674 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3198,(R (R Z7473 u64 64) u80 80),Z3198,Z3198⟩⟩,⟨⟨Z330,(R (R Z4859 u78 78) u106 106),Z330,Z330⟩,⟨(R u32 Z1504 32),(R Z5790 u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2412,Z6857,Z2412,Z2412⟩,⟨Z3417,(R Z7674 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z5029 u15 15) u109 109),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1788,Z6030,Z1788,Z1788⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7064 u46 46),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3696,(R (R Z7852 u64 64) u111 111),Z3696,Z3696⟩⟩,⟨⟨Z950,(R (R Z5336 u26 26) u120 120),Z950,Z950⟩,⟨Z1965,(R Z6322 u80 80),Z1965,Z1965⟩,⟨(R Z2883 u64 64),(R Z7301 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4697 u60 60) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5686 u109 109),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2215,Z6726,Z2215,Z2215⟩,⟨Z3242,Z7503,Z3242,Z3242⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4885 u78 78) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u27 Z1566 27),(R Z5817 u109 109),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2494,Z6895,Z2494,Z2494⟩,⟨Z3471,(R Z7760 u111 111),Z3471,Z3471⟩⟩,⟨⟨Z663,(R (R Z5052 u15 15) u120 120),Z663,Z663⟩,⟨(R u4 Z1822 4),Z6106,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2739 117),(R Z7117 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3753⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z5374 u26 26) u106 106) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1990,(R Z6390 u111 111),Z1990,Z1990⟩,⟨(R u121 Z2932 121),(R Z7366 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4021 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4744 u15 15) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1336 u92 92),(R (R Z5722 u60 60) u124 124),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2247,(R Z6764 u80 80),Z2247,Z2247⟩,⟨Z3318,(R Z7596 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4927 u15 15) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R (R Z5850 u60 60) u124 124),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2581,(R (R Z6945 u64 64) u80 80),Z2581,Z2581⟩,⟨Z3543,(R Z7799 u46 46),Z3543,Z3543⟩⟩,⟨⟨(R u32 Z772 32),Z5249,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u68 Z1860 68),(R Z6174 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),(R Z7162 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3799⟩,⟨⟨(R u86 Z1108 86),(R (R Z5396 u26 26) u109 109),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2028 u111 111),Z6486,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2952 57),(R Z7421 u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4222 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4267 u26 26),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z1116 86),(R (R (R Z5409 u26 26) u60 60) u124 124),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2035,Z6546,Z2035,Z2035⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7428 u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4785 u26 26) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5730 u109 109),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2273,Z6777,Z2273,Z2273⟩,⟨Z3327,(R Z7608 u46 46),Z3327,Z3327⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R (R Z4944 u15 15) u26 26) u109 109),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1659,(R (R Z5861 u60 60) u124 124),Z1659,Z1659⟩,⟨Z2601,Z6973,Z2601,Z2601⟩,⟨Z3594,Z7806,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z814 1),(R Z5260 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z6206,Z1871,Z1871⟩,⟨(R u117 Z2787 117),(R (R Z7171 u64 64) u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4541 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1150,(R (R (R Z5548 u60 60) u106 106) u124 124),Z1150,Z1150⟩,⟨Z2067,Z6630,Z2067,Z2067⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7458 u80 80) u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4842 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1476,(R (R Z5766 u106 106) u109 109),Z1476,Z1476⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z6825 u46 46),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3376,(R Z7651 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z5013 u15 15) u106 106) u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1744,Z5994,Z1744,Z1744⟩,⟨Z2658,(R Z7030 u64 64),Z2658,Z2658⟩,⟨Z3647,(R (R Z7837 u46 46) u111 111),Z3647,Z3647⟩⟩,⟨⟨(R u86 Z895 86),Z5298,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R Z1949 u46 46),(R Z6278 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2845 117),(R Z7256 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4645 u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1175,(R (R Z5584 u60 60) u124 124),Z1175,Z1175⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z6694 u46 46),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z3204,(R (R Z7478 u64 64) u80 80),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4866 u78 78) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u86 Z1535 86),(R (R Z5799 u60 60) u124 124),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2426 u15 15),(R Z6868 u64 64),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3425,(R Z7683 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5035 u15 15) u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1799,Z6054,Z1799,Z1799⟩,⟨(R u53 Z2721 53),(R Z7074 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3725⟩,⟨⟨(R Z968 u91 91),(R Z5356 u26 26),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1971,(R (R Z6338 u80 80) u111 111),Z1971,Z1971⟩,⟨(R u57 Z2917 57),(R (R Z7306 u64 64) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z3975 u15 15) u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4725 u60 60) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1270 121),(R Z5698 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2225,Z6739,Z2225,Z2225⟩,⟨(R Z3260 u111 111),(R Z7545 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4893 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1595,(R (R (R Z5829 u60 60) u109 109) u124 124),Z1595,Z1595⟩,⟨(R (R Z2505 u80 80) u111 111),(R Z6900 u64 64),(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩,⟨Z3491,(R (R Z7767 u64 64) u111 111),Z3491,Z3491⟩⟩,⟨⟨(R Z676 u46 46),(R Z5196 u26 26),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u4 Z1833 4),Z6130,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z7135,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3761⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5381 u26 26) u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2004,Z6430,Z2004,Z2004⟩,⟨(R u121 Z2937 121),(R Z7387 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4045 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4279 u26 26),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1120 86),(R (R (R Z5415 u26 26) u60 60) u124 124),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2042,Z6562,Z2042,Z2042⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7433 u64 64) u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4793 u26 26) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u27 Z1358 27),(R (R Z5744 u60 60) u124 124),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6784 u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3337,(R Z7626 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4976 u15 15) u60 60) u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u65 Z1694 65),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,(R Z6997 u46 46),Z2608,Z2608⟩,⟨Z3614,(R (R Z7814 u46 46) u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z845 65),Z5267,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1888 53),(R Z6222 u111 111),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2807 53),(R Z7189 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4559 u106 106) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1155,(R (R Z5556 u60 60) u124 124),Z1155,Z1155⟩,⟨(R Z2079 u120 120),Z6646,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7464 u46 46) u80 80),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z316,(R (R Z4849 u78 78) u106 106),Z316,Z316⟩,⟨Z1487,(R (R (R Z5776 u60 60) u106 106) u124 124),Z1487,Z1487⟩,⟨(R (R Z2400 u78 78) u106 106),Z6843,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3384,(R Z7657 u111 111),Z3384,Z3384⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R Z5021 u15 15) u109 109),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R Z1763 u106 106),Z6010,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2663,(R Z7038 u80 80),Z2663,Z2663⟩,⟨Z3675,(R Z7842 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z914,Z5305,Z914,Z914⟩,⟨Z1955,(R Z6292 u64 64),Z1955,Z1955⟩,⟨(R Z2857 u120 120),(R Z7282 u64 64),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4663 u60 60) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1180,Z5662,Z1180,Z1180⟩,⟨(R Z2161 u46 46),(R Z6702 u111 111),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3209,(R (R Z7482 u64 64) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u4 Z347 4),(R Z4875 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R (R Z5808 u60 60) u124 124),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2463,(R Z6875 u111 111),Z2463,Z2463⟩,⟨Z3445,Z7735,Z3445,Z3445⟩⟩,⟨⟨(R Z651 u109 109),(R Z5041 u15 15),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1808,Z6082,Z1808,Z1808⟩,⟨(R u53 Z2728 53),(R (R Z7079 u80 80) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3732⟩,⟨⟨(R u68 Z1006 68),(R Z5364 u26 26),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1975,Z6350,Z1975,Z1975⟩,⟨(R u57 Z2922 57),(R Z7339 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z3988 u26 26) u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4735 u15 15) u26 26) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1282 u91 91),(R (R Z5705 u60 60) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2237 u111 111),(R Z6744 u46 46),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3311 u120 120) u124 124),Z7568,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4901 u60 60) u78 78) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R (R Z5835 u60 60) u109 109) u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6934 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3498,(R Z7783 u46 46),Z3498,Z3498⟩⟩,⟨⟨Z745,(R (R Z5204 u26 26) u120 120),Z745,Z745⟩,⟨(R u4 Z1838 4),Z6150,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),(R Z7144 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3780⟩,⟨⟨(R u117 Z1064 117),(R (R Z5386 u26 26) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2013,(R Z6446 u64 64),Z2013,Z2013⟩,⟨(R u121 Z2941 121),(R (R Z7396 u64 64) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R (R Z4110 u15 15) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4303 u26 26) u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1124 86),(R (R Z5529 u60 60) u124 124),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2050,(R Z6586 u46 46),Z2050,Z2050⟩,⟨(R u121 Z3036 121),(R Z7447 u80 80),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z249 u22 22),(R (R Z4797 u26 26) u78 78),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1455,(R (R Z5750 u60 60) u124 124),Z1455,Z1455⟩,⟨Z2310,(R (R Z6790 u80 80) u111 111),Z2310,Z2310⟩,⟨Z3352,Z7643,Z3352,Z3352⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R (R Z4999 u15 15) u60 60) u124 124),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1706,Z5958,Z1706,Z1706⟩,⟨Z2613,Z7010,Z2613,Z2613⟩,⟨Z3620,(R Z7822 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z859,(R (R (R Z5274 u60 60) u106 106) u124 124),Z859,Z859⟩,⟨(R u117 Z1909 117),Z6238,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),(R Z7200 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4578 u60 60) u106 106) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1161,(R (R (R Z5563 u60 60) u109 109) u124 124),Z1161,Z1161⟩,⟨Z2083,(R Z6662 u111 111),Z2083,Z2083⟩,⟨(R Z3183 u46 46),(R (R Z7470 u46 46) u80 80),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z327,(R (R Z4855 u78 78) u120 120),Z327,Z327⟩,⟨Z1499,(R (R Z5785 u106 106) u120 120),Z1499,Z1499⟩,⟨Z2406,(R Z6847 u64 64),Z2406,Z2406⟩,⟨Z3412,(R Z7666 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z608,(R (R Z5025 u15 15) u120 120),Z608,Z608⟩,⟨Z1776,Z6022,Z1776,Z1776⟩,⟨Z2672,Z7056,Z2672,Z2672⟩,⟨Z3686,(R (R Z7849 u46 46) u111 111),Z3686,Z3686⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5330 u26 26) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1962,(R Z6310 u80 80),Z1962,Z1962⟩,⟨(R Z2880 u64 64),(R Z7292 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4682 u60 60) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u32 Z1202 32),(R (R Z5677 u60 60) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2198,(R Z6716 u80 80),Z2198,Z2198⟩,⟨(R Z3234 u64 64),(R (R (R Z7487 u64 64) u80 80) u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R (R Z5814 u60 60) u124 124),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6880 u46 46) u64 64),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3456,Z7754,Z3456,Z3456⟩⟩,⟨⟨Z657,(R (R (R Z5048 u15 15) u60 60) u124 124),Z657,Z657⟩,⟨Z1816,(R Z6098 u64 64),Z1816,Z1816⟩,⟨(R u53 Z2736 53),(R Z7091 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3738⟩,⟨⟨(R Z1018 u92 92),(R Z5371 u26 26),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1982,Z6374,Z1982,Z1982⟩,⟨(R u57 Z2929 57),Z7357,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4005 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4741 u15 15) u78 78) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1331,(R Z5717 u109 109),Z1331,Z1331⟩,⟨(R Z2241 u111 111),(R Z6749 u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7577 u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4923 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5843 u120 120),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6941 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3538,(R (R Z7795 u64 64) u111 111),Z3538,Z3538⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z5227 u109 109),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u68 Z1854 68),(R Z6166 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),(R Z7157 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3787⟩,⟨⟨(R u86 Z1104 86),(R (R Z5390 u26 26) u109 109),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z2025 u111 111),Z6470,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2945 121),(R Z7416 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4411 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1128 86),(R (R Z5539 u60 60) u124 124),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2056,(R Z6614 u46 46),Z2056,Z2056⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7451 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4825 u78 78),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1472,(R (R (R Z5758 u60 60) u106 106) u124 124),Z1472,Z1472⟩,⟨(R Z2320 u46 46),(R Z6814 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3359,Z7647,Z3359,Z3359⟩⟩,⟨⟨Z532,(R (R Z5008 u15 15) u120 120),Z532,Z532⟩,⟨Z1734,Z5974,Z1734,Z1734⟩,⟨Z2639,(R Z7021 u64 64),Z2639,Z2639⟩,⟨Z3641,(R (R Z7831 u64 64) u111 111),Z3641,Z3641⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5289 u60 60) u109 109) u124 124),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1937,Z6262,Z1937,Z1937⟩,⟨(R u53 Z2821 53),Z7228,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4610 u60 60) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1166,(R (R Z5574 u60 60) u124 124),Z1166,Z1166⟩,⟨(R u57 Z2100 57),(R Z6678 u111 111),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3199,(R Z7474 u80 80),Z3199,Z3199⟩⟩,⟨⟨Z332,(R (R Z4861 u78 78) u106 106),Z332,Z332⟩,⟨Z1510,(R (R Z5792 u109 109) u120 120),Z1510,Z1510⟩,⟨Z2413,(R Z6859 u46 46),Z2413,Z2413⟩,⟨Z3418,Z7676,Z3418,Z3418⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z5030 u15 15) u109 109),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1789,Z6038,Z1789,Z1789⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7067 u64 64),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3707⟩,⟨⟨Z956,(R (R (R Z5337 u26 26) u60 60) u124 124),Z956,Z956⟩,⟨Z1966,(R Z6326 u80 80),Z1966,Z1966⟩,⟨(R Z2884 u64 64),(R Z7302 u80 80),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4702,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1235,(R (R Z5690 u60 60) u124 124),Z1235,Z1235⟩,⟨Z2217,Z6732,Z2217,Z2217⟩,⟨Z3244,(R Z7508 u46 46),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4886 u60 60) u78 78) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1568,(R (R (R Z5820 u60 60) u109 109) u124 124),Z1568,Z1568⟩,⟨Z2497,Z6896,Z2497,Z2497⟩,⟨Z3472,(R Z7762 u64 64),Z3472,Z3472⟩⟩,⟨⟨Z664,(R (R (R Z5054 u15 15) u60 60) u124 124),Z664,Z664⟩,⟨(R u4 Z1825 4),(R Z6110 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),Z7128,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3756⟩,⟨⟨(R u53 Z1039 53),(R (R Z5377 u26 26) u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1995,Z6394,Z1995,Z1995⟩,⟨(R u121 Z2933 121),(R Z7369 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4023 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4746 u15 15) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1337 u92 92),Z5723,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2264 u12 12),Z6769,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3319,Z7599,Z3319,Z3319⟩⟩,⟨⟨Z436,(R Z4932 u15 15),Z436,Z436⟩,⟨(R u32 (R u28 Z1618 28) 32),(R (R Z5851 u60 60) u124 124),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2582,(R Z6958 u64 64),Z2582,Z2582⟩,⟨Z3575,(R Z7800 u111 111),Z3575,Z3575⟩⟩,⟨⟨(R u32 Z774 32),(R Z5250 u109 109),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u68 Z1862 68),Z6178,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2761 53),(R Z7164 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3800⟩,⟨⟨(R u86 Z1110 86),(R (R (R Z5400 u26 26) u60 60) u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2029 u111 111),(R Z6490 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2954 57),(R (R Z7422 u64 64) u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4273 u26 26) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1117 86),(R Z5411 u26 26),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2036,Z6550,Z2036,Z2036⟩,⟨Z2999,(R (R Z7430 u46 46) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4787 u26 26) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5731 u109 109),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2275,(R Z6778 u64 64),Z2275,Z2275⟩,⟨Z3331,Z7616,Z3331,Z3331⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R (R (R Z4949 u15 15) u26 26) u60 60) u124 124),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u1 Z1663 1),(R (R (R Z5863 u60 60) u120 120) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z6976,Z2602,Z2602⟩,⟨Z3595,(R Z7807 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z817 1),(R Z5264 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 Z1874 53),Z6210,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7172 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4542 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1151,(R Z5550 u106 106),Z1151,Z1151⟩,⟨Z2071,Z6634,Z2071,Z2071⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7459 u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4846 u60 60) u78 78) u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1479,(R (R Z5767 u106 106) u109 109),Z1479,Z1479⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z6828 u64 64),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3378,Z7653,Z3378,Z3378⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5017 u15 15) u106 106) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1760 u106 106),Z5998,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2659,(R (R Z7033 u46 46) u64 64),Z2659,Z2659⟩,⟨Z3649,(R Z7838 u46 46),Z3649,Z3649⟩⟩,⟨⟨(R u86 Z897 86),(R (R Z5300 u60 60) u124 124),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1951,(R Z6280 u46 46),Z1951,Z1951⟩,⟨(R u117 Z2846 117),Z7276,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4647 u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1177,(R (R Z5585 u60 60) u124 124),Z1177,Z1177⟩,⟨Z2151,(R (R Z6697 u46 46) u64 64),Z2151,Z2151⟩,⟨Z3205,(R (R Z7479 u46 46) u80 80),Z3205,Z3205⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4867 u78 78) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u86 Z1544 86),Z5802,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2454,(R Z6870 u46 46),Z2454,Z2454⟩,⟨Z3427,(R (R Z7684 u46 46) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z5038 u15 15) u120 120),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1802,Z6062,Z1802,Z1802⟩,⟨(R u53 Z2722 53),(R Z7076 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3726⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5360 u26 26) u60 60) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1972,(R Z6342 u80 80),Z1972,Z1972⟩,⟨(R u57 Z2918 57),Z7322,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z3976 u15 15) u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4726 u60 60) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1271 121),(R (R Z5699 u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,Z6740,Z2230,Z2230⟩,⟨(R Z3261 u111 111),(R Z7556 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4894 u78 78) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1599,(R (R (R (R Z5832 u60 60) u109 109) u120 120) u124 124),Z1599,Z1599⟩,⟨(R Z2506 u80 80),Z6904,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3493,(R Z7768 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z5198 u26 26) u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u4 Z1834 4),Z6138,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),(R Z7136 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3762⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5382 u26 26) u109 109),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2007,(R Z6434 u46 46),Z2007,Z2007⟩,⟨(R u121 Z2938 121),(R (R Z7392 u46 46) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4047 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4291 u26 26),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z1121 86),(R (R (R Z5416 u26 26) u60 60) u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2044,(R Z6566 u64 64),Z2044,Z2044⟩,⟨(R u57 Z3013 57),(R Z7444 u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4794 u26 26) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u27 Z1367 27),Z5745,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6787 u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3339,(R (R Z7627 u46 46) u111 111),Z3339,Z3339⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4977 u15 15),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u65 Z1698 65),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2609,(R Z7000 u64 64),Z2609,Z2609⟩,⟨Z3615,(R Z7817 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z849 65),(R Z5268 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1900 117),Z6226,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2808 53),(R Z7190 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4566 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1157,Z5557,Z1157,Z1157⟩,⟨(R Z2080 u120 120),(R Z6650 u64 64),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3180 u64 64),(R Z7466 u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z317,(R Z4850 u78 78),Z317,Z317⟩,⟨Z1495,(R Z5778 u106 106),Z1495,Z1495⟩,⟨Z2402,(R Z6844 u46 46),Z2402,Z2402⟩,⟨Z3385,Z7658,Z3385,Z3385⟩⟩,⟨⟨Z599,(R Z5022 u15 15),Z599,Z599⟩,⟨(R Z1764 u106 106),(R Z6014 u46 46),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2665,(R Z7049 u46 46),Z2665,Z2665⟩,⟨Z3677,(R (R Z7845 u46 46) u64 64),Z3677,Z3677⟩⟩,⟨⟨Z917,(R (R (R Z5307 u60 60) u120 120) u124 124),Z917,Z917⟩,⟨Z1957,(R Z6294 u80 80),Z1957,Z1957⟩,⟨Z2865,(R Z7286 u64 64),Z2865,Z2865⟩,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4664 u60 60) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1181,(R (R (R Z5669 u60 60) u106 106) u124 124),Z1181,Z1181⟩,⟨Z2189,(R (R Z6706 u64 64) u111 111),Z2189,Z2189⟩,⟨Z3211,(R (R (R Z7483 u46 46) u80 80) u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4876 u78 78) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1555 32),(R (R (R Z5811 u60 60) u120 120) u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2472,(R Z6877 u64 64),Z2472,Z2472⟩,⟨Z3446,(R Z7738 u111 111),Z3446,Z3446⟩⟩,⟨⟨Z653,(R Z5042 u15 15),Z653,Z653⟩,⟨Z1813,(R Z6086 u46 46),Z1813,Z1813⟩,⟨(R u53 Z2729 53),(R Z7080 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3733⟩,⟨⟨(R u68 Z1008 68),(R (R Z5365 u26 26) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1976,Z6362,Z1976,Z1976⟩,⟨(R u57 Z2926 57),(R Z7342 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4737 u15 15) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1319,(R (R Z5706 u60 60) u124 124),Z1319,Z1319⟩,⟨(R Z2238 u111 111),(R Z6745 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7569,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4902 u60 60) u78 78) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1603 u96 96),(R (R (R Z5836 u60 60) u109 109) u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6936 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3500,(R Z7786 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z748,(R (R (R Z5205 u26 26) u60 60) u124 124),Z748,Z748⟩,⟨(R u68 Z1848 68),(R Z6154 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),(R Z7148 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3782⟩,⟨⟨(R u117 Z1067 117),(R (R (R Z5387 u26 26) u60 60) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2016,Z6454,Z2016,Z2016⟩,⟨(R u121 Z2942 121),(R Z7397 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R (R Z4111 u15 15) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4304 u26 26) u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1125 86),Z5533,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2052,Z6602,Z2052,Z2052⟩,⟨(R u121 Z3037 121),(R Z7448 u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z250,(R (R Z4816 u78 78) u106 106),Z250,Z250⟩,⟨Z1469,(R (R Z5751 u60 60) u124 124),Z1469,Z1469⟩,⟨(R Z2316 u46 46),(R Z6791 u80 80),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3353,Z7644,Z3353,Z3353⟩⟩,⟨⟨Z520,(R Z5003 u15 15),Z520,Z520⟩,⟨Z1712,Z5962,Z1712,Z1712⟩,⟨Z2623,(R Z7013 u111 111),Z2623,Z2623⟩,⟨Z3632,(R Z7824 u111 111),Z3632,Z3632⟩⟩,⟨⟨Z864,(R Z5276 u106 106),Z864,Z864⟩,⟨(R u117 Z1913 117),Z6242,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2818 53),(R (R Z7201 u64 64) u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4579 u60 60) u106 106) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1163,(R Z5564 u109 109),Z1163,Z1163⟩,⟨(R u57 Z2086 57),Z6666,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3196,(R (R Z7471 u80 80) u111 111),Z3196,Z3196⟩⟩,⟨⟨Z328,(R (R (R Z4856 u60 60) u78 78) u124 124),Z328,Z328⟩,⟨Z1500,(R (R (R Z5786 u60 60) u106 106) u124 124),Z1500,Z1500⟩,⟨Z2407,(R Z6852 u46 46),Z2407,Z2407⟩,⟨Z3413,(R Z7670 u111 111),Z3413,Z3413⟩⟩,⟨⟨Z609,(R (R (R Z5026 u15 15) u60 60) u124 124),Z609,Z609⟩,⟨Z1782,(R Z6026 u64 64),Z1782,Z1782⟩,⟨Z2678,Z7058,Z2678,Z2678⟩,⟨Z3691,(R (R (R Z7850 u46 46) u64 64) u111 111),Z3691,Z3691⟩⟩,⟨⟨Z944,(R Z5331 u26 26),Z944,Z944⟩,⟨Z1963,(R Z6314 u80 80),Z1963,Z1963⟩,⟨(R Z2881 u64 64),(R Z7295 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3880⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u12 12) u20 20),(R (R Z4683 u60 60) u124 124),(R (R (R u4 Z158 4) u12 12) u20 20),(R (R (R u4 Z158 4) u12 12) u20 20)⟩,⟨(R u86 Z1209 86),Z5679,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2207,Z6719,Z2207,Z2207⟩,⟨(R Z3235 u64 64),(R (R Z7488 u64 64) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4881 u78 78) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1562 32),(R (R Z5815 u60 60) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2491,(R (R Z6882 u64 64) u111 111),Z2491,Z2491⟩,⟨Z3469,(R Z7756 u111 111),Z3469,Z3469⟩⟩,⟨⟨Z658,(R Z5050 u15 15),Z658,Z658⟩,⟨Z1817,(R Z6100 u64 64),Z1817,Z1817⟩,⟨(R u117 Z2737 117),Z7108,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3739⟩,⟨⟨Z1023,(R Z5372 u26 26),Z1023,Z1023⟩,⟨Z1984,Z6378,Z1984,Z1984⟩,⟨(R u121 Z2930 121),(R Z7358 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4011 u78 78) u106 106)⟩⟩,⟨⟨⟨Z175,(R (R Z4742 u15 15) u78 78),Z175,Z175⟩,⟨Z1334,Z5719,Z1334,Z1334⟩,⟨Z2242,(R Z6760 u46 46),Z2242,Z2242⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7588,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4925 u15 15),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R Z5844 u60 60) u124 124),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2560,(R (R Z6942 u46 46) u80 80),Z2560,Z2560⟩,⟨Z3539,(R Z7796 u64 64),Z3539,Z3539⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R Z5231 u120 120),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u68 Z1857 68),(R Z6168 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),(R Z7159 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3789⟩,⟨⟨(R u86 Z1105 86),(R (R (R Z5393 u26 26) u109 109) u120 120),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2026,(R Z6478 u46 46),Z2026,Z2026⟩,⟨Z2946,(R Z7417 u80 80),Z2946,Z2946⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4501 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,Z5540,Z1129,Z1129⟩,⟨Z2058,(R Z6618 u111 111),Z2058,Z2058⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7452 u64 64) u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4838 u78 78),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1473,(R (R Z5763 u106 106) u109 109),Z1473,Z1473⟩,⟨Z2321,Z6819,Z2321,Z2321⟩,⟨Z3372,(R Z7648 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5009 u15 15) u60 60) u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1735,Z5978,Z1735,Z1735⟩,⟨Z2645,(R Z7023 u46 46),Z2645,Z2645⟩,⟨Z3642,(R Z7832 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z890 u20 20) u22 22) u26 26),(R Z5290 u109 109),(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26)⟩,⟨(R Z1945 u46 46),Z6266,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2822 53),(R Z7234 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4611 u60 60) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1169,(R (R Z5578 u60 60) u124 124),Z1169,Z1169⟩,⟨(R u57 Z2102 57),Z6682,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3200,(R (R Z7475 u46 46) u80 80),Z3200,Z3200⟩⟩,⟨⟨Z334,(R (R Z4862 u78 78) u106 106),Z334,Z334⟩,⟨(R u32 Z1516 32),(R (R (R Z5793 u60 60) u109 109) u124 124),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2415,Z6861,Z2415,Z2415⟩,⟨Z3420,(R Z7677 u64 64),Z3420,Z3420⟩⟩,⟨⟨Z637,(R (R (R Z5032 u15 15) u109 109) u120 120),Z637,Z637⟩,⟨Z1790,(R Z6042 u80 80),Z1790,Z1790⟩,⟨(R Z2716 u124 124),(R Z7070 u80 80),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3710⟩,⟨⟨(R Z964 u91 91),(R Z5338 u26 26),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1968,(R Z6330 u80 80),Z1968,Z1968⟩,⟨(R Z2885 u64 64),(R (R Z7303 u46 46) u80 80),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4714 u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5694 u120 120),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2219,(R Z6733 u80 80),Z2219,Z2219⟩,⟨Z3246,(R Z7511 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z379 68),(R Z4888 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u27 Z1571 27),(R Z5823 u109 109),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2502 u80 80) u111 111),(R Z6897 u46 46),(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,⟨Z3475,(R (R Z7763 u46 46) u111 111),Z3475,Z3475⟩⟩,⟨⟨Z666,(R (R (R Z5055 u15 15) u60 60) u124 124),Z666,Z666⟩,⟨(R u4 Z1827 4),Z6114,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),Z7131,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3757⟩,⟨⟨(R u53 Z1041 53),(R (R (R Z5378 u26 26) u106 106) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1998,Z6410,Z1998,Z1998⟩,⟨(R u121 Z2934 121),(R Z7373 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R (R Z4037 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R (R Z4748 u15 15) u60 60) u78 78) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1338 u92 92),(R Z5726 u109 109),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6773,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3320,(R Z7601 u46 46),Z3320,Z3320⟩⟩,⟨⟨Z440,(R (R Z4933 u15 15) u120 120),Z440,Z440⟩,⟨(R u32 Z1620 32),(R (R Z5854 u60 60) u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2585,Z6964,Z2585,Z2585⟩,⟨Z3589,Z7801,Z3589,Z3589⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z5255 u60 60) u124 124),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u68 Z1863 68),Z6182,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2784 117),(R (R Z7167 u46 46) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3801⟩,⟨⟨(R u86 Z1113 86),(R Z5401 u26 26),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2030,(R Z6492 u64 64),Z2030,Z2030⟩,⟨(R u121 Z2977 121),(R Z7424 u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4275 u26 26) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1118 86),(R (R (R (R Z5412 u26 26) u60 60) u120 120) u124 124),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2038,(R Z6554 u46 46),Z2038,Z2038⟩,⟨(R u57 Z3010 57),(R (R Z7431 u80 80) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4789 u26 26) u78 78) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R (R Z5735 u60 60) u124 124),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6781 u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3333,(R Z7619 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4951 u15 15) u26 26),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u65 Z1689 65),(R (R Z5866 u60 60) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2606,(R Z6978 u46 46),Z2606,Z2606⟩,⟨Z3596,Z7810,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5265 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1879 53),Z6214,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7173 u80 80),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4543 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1153,(R Z5551 u109 109),Z1153,Z1153⟩,⟨(R Z2077 u120 120),(R Z6638 u46 46),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7460 u64 64) u80 80),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z304,(R Z4847 u78 78),Z304,Z304⟩,⟨Z1481,(R (R (R Z5771 u60 60) u106 106) u124 124),Z1481,Z1481⟩,⟨(R (R Z2398 u78 78) u109 109),Z6839,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3380,Z7654,Z3380,Z3380⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R (R Z5018 u15 15) u60 60) u106 106) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1761,Z6002,Z1761,Z1761⟩,⟨Z2660,(R (R Z7035 u64 64) u111 111),Z2660,Z2660⟩,⟨Z3651,(R (R Z7839 u46 46) u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u86 Z901 86),(R Z5303 u120 120),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1952,(R Z6282 u111 111),Z1952,Z1952⟩,⟨(R u117 Z2847 117),(R Z7277 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4651,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1178,Z5586,Z1178,Z1178⟩,⟨(R Z2157 u46 46),(R (R Z6698 u46 46) u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3206,(R (R Z7480 u80 80) u111 111),Z3206,Z3206⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4868 u78 78) u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5804 u60 60) u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2459,(R Z6873 u64 64),Z2459,Z2459⟩,⟨Z3430,(R (R Z7686 u64 64) u111 111),Z3430,Z3430⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z5039 u15 15) u60 60) u124 124),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1803,Z6070,Z1803,Z1803⟩,⟨(R u53 Z2724 53),(R Z7077 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3727⟩,⟨⟨(R u68 Z999 68),(R Z5362 u26 26),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1973,(R (R Z6346 u64 64) u80 80),Z1973,Z1973⟩,⟨(R u57 Z2920 57),(R Z7328 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4727 u60 60) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z6742,Z2235,Z2235⟩,⟨(R Z3263 u111 111),(R Z7560 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4895 u60 60) u78 78) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5833 u109 109) u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2507,Z6910,Z2507,Z2507⟩,⟨Z3495,Z7770,Z3495,Z3495⟩⟩,⟨⟨Z742,(R Z5199 u26 26),Z742,Z742⟩,⟨(R u4 Z1836 4),Z6142,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),Z7139,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3763⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R Z5383 u26 26),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2009,(R Z6438 u111 111),Z2009,Z2009⟩,⟨(R u121 Z2939 121),(R Z7393 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4088 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4301 u26 26) u60 60) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1122 86),(R Z5417 u26 26),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2046,(R Z6568 u64 64),Z2046,Z2046⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7445 u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z225,(R (R (R Z4795 u26 26) u78 78) u120 120),Z225,Z225⟩,⟨Z1447,(R (R (R Z5747 u60 60) u120 120) u124 124),Z1447,Z1447⟩,⟨(R Z2293 u124 124),(R Z6788 u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3341,(R (R Z7629 u46 46) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4978 u15 15),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u65 Z1700 65),(R (R Z5872 u60 60) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,(R Z7008 u64 64),Z2610,Z2610⟩,⟨Z3617,(R Z7819 u46 46),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5269 u106 106) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1903 117),(R Z6230 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2809 53),(R Z7196 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4574 u106 106) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1158,Z5558,Z1158,Z1158⟩,⟨(R Z2081 u120 120),Z6654,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7467 u64 64) u80 80),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z321,(R (R Z4851 u78 78) u109 109),Z321,Z321⟩,⟨Z1497,(R (R (R Z5780 u60 60) u106 106) u124 124),Z1497,Z1497⟩,⟨Z2403,(R Z6845 u111 111),Z2403,Z2403⟩,⟨Z3386,(R Z7659 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z605,(R Z5023 u15 15),Z605,Z605⟩,⟨Z1765,(R Z6016 u46 46),Z1765,Z1765⟩,⟨Z2666,(R Z7052 u64 64),Z2666,Z2666⟩,⟨Z3683,(R (R Z7847 u64 64) u111 111),Z3683,Z3683⟩⟩,⟨⟨(R u27 Z928 27),(R (R Z5310 u60 60) u124 124),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z1959,(R Z6298 u80 80),Z1959,Z1959⟩,⟨Z2871,(R (R Z7289 u46 46) u64 64),Z2871,Z2871⟩,Z3877⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4674,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1182,(R Z5670 u106 106),Z1182,Z1182⟩,⟨Z2194,(R Z6710 u64 64),Z2194,Z2194⟩,⟨(R Z3232 u64 64),(R (R Z7484 u46 46) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4877 u78 78) u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1557 32),(R Z5812 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6878 u46 46) u111 111),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3451,(R Z7747 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z654,(R (R (R Z5044 u15 15) u60 60) u124 124),Z654,Z654⟩,⟨Z1814,(R Z6090 u111 111),Z1814,Z1814⟩,⟨(R u53 Z2732 53),(R (R Z7081 u64 64) u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3735⟩,⟨⟨(R u68 Z1012 68),(R Z5366 u26 26),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1977,Z6366,Z1977,Z1977⟩,⟨(R u57 Z2927 57),Z7353,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4001 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4739 u15 15) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1320,(R (R (R Z5714 u60 60) u106 106) u124 124),Z1320,Z1320⟩,⟨Z2239,Z6746,Z2239,Z2239⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7574 u46 46),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4903 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5837 u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6939 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3505,(R Z7792 u46 46),Z3505,Z3505⟩⟩,⟨⟨(R Z752 u80 80),(R Z5207 u26 26),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u68 Z1851 68),(R Z6158 u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,(R Z7151 u64 64),Z2753,Z2753⟩,Z3784⟩,⟨⟨(R u117 Z1069 117),(R Z5388 u26 26),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2022,Z6456,Z2022,Z2022⟩,⟨(R u121 Z2943 121),(R (R Z7407 u46 46) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R (R Z4112 u15 15) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4409 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1126 86),(R Z5534 u109 109),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2053,Z6606,Z2053,Z2053⟩,⟨(R u121 Z3039 121),(R (R Z7449 u46 46) u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z251 u22 22),(R (R Z4822 u78 78) u120 120),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1470,Z5752,Z1470,Z1470⟩,⟨(R Z2318 u46 46),(R (R Z6792 u64 64) u80 80),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3355,Z7645,Z3355,Z3355⟩⟩,⟨⟨Z523,(R (R Z5004 u15 15) u109 109),Z523,Z523⟩,⟨Z1723,Z5966,Z1723,Z1723⟩,⟨Z2634,(R Z7015 u64 64),Z2634,Z2634⟩,⟨Z3633,(R Z7826 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5282 u60 60) u124 124),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z1919 u109 109),Z6254,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2819 53),Z7220,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4604,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1164,(R (R Z5569 u60 60) u124 124),Z1164,Z1164⟩,⟨(R u57 Z2089 57),(R Z6670 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3197,(R Z7472 u80 80),Z3197,Z3197⟩⟩,⟨⟨Z329,(R Z4858 u78 78),Z329,Z329⟩,⟨(R u32 Z1503 32),(R (R (R Z5787 u60 60) u106 106) u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2409,(R Z6855 u64 64),Z2409,Z2409⟩,⟨Z3415,(R Z7672 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z619,(R Z5028 u15 15),Z619,Z619⟩,⟨Z1787,(R Z6028 u64 64),Z1787,Z1787⟩,⟨(R (R Z2690 u20 20) u60 60),Z7062,(R (R Z2690 u20 20) u60 60),(R (R Z2690 u20 20) u60 60)⟩,⟨Z3692,(R (R Z7851 u46 46) u64 64),Z3692,Z3692⟩⟩,⟨⟨Z947,(R (R Z5332 u26 26) u109 109),Z947,Z947⟩,⟨Z1964,(R Z6318 u80 80),Z1964,Z1964⟩,⟨Z2882,(R Z7297 u80 80),Z2882,Z2882⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4686,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1211 86),(R (R (R Z5684 u60 60) u109 109) u124 124),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2210,Z6725,Z2210,Z2210⟩,⟨Z3237,Z7502,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4882 u78 78) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u27 Z1564 27),Z5816,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2492,(R Z6883 u64 64),Z2492,Z2492⟩,⟨Z3470,(R Z7758 u64 64),Z3470,Z3470⟩⟩,⟨⟨Z660,(R (R (R (R Z5051 u15 15) u60 60) u120 120) u124 124),Z660,Z660⟩,⟨Z1818,Z6102,Z1818,Z1818⟩,⟨(R u117 Z2738 117),(R Z7114 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3741⟩,⟨⟨(R u53 Z1036 53),(R (R Z5373 u26 26) u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1986,(R Z6386 u46 46),Z1986,Z1986⟩,⟨(R u121 Z2931 121),(R Z7361 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4743 u15 15) u78 78) u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1335 u92 92),(R Z5721 u120 120),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2243,(R Z6763 u64 64),Z2243,Z2243⟩,⟨Z3317,(R Z7593 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z430 65),(R Z4926 u15 15),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1614 32),(R (R (R Z5847 u60 60) u120 120) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2576,(R (R Z6943 u80 80) u111 111),Z2576,Z2576⟩,⟨Z3540,Z7797,Z3540,Z3540⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R Z5232 u60 60) u124 124),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u68 Z1859 68),Z6170,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),(R Z7160 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3792⟩,⟨⟨(R u86 Z1107 86),(R (R (R (R Z5394 u26 26) u60 60) u109 109) u124 124),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z2027 u111 111),(R Z6480 u46 46),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2951 57),(R (R Z7419 u46 46) u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4214 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4502 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1132,(R (R Z5543 u106 106) u109 109),Z1132,Z1132⟩,⟨Z2061,Z6622,Z2061,Z2061⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7455 u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4840 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1474,(R (R (R Z5764 u106 106) u109 109) u120 120),Z1474,Z1474⟩,⟨Z2388,Z6821,Z2388,Z2388⟩,⟨Z3373,(R Z7649 u111 111),Z3373,Z3373⟩⟩,⟨⟨Z541,(R Z5011 u15 15),Z541,Z541⟩,⟨Z1736,Z5982,Z1736,Z1736⟩,⟨Z2647,(R Z7026 u64 64),Z2647,Z2647⟩,⟨Z3644,(R Z7834 u111 111),Z3644,Z3644⟩⟩,⟨⟨(R u86 Z891 86),(R Z5291 u109 109),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1947,Z6270,Z1947,Z1947⟩,⟨(R u117 Z2843 117),(R Z7237 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4612 u60 60) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1172,(R (R (R Z5581 u60 60) u120 120) u124 124),Z1172,Z1172⟩,⟨(R u121 Z2123 121),(R Z6686 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3202,(R (R Z7476 u80 80) u111 111),Z3202,Z3202⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u86 Z1531 86),(R Z5794 u109 109),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2418,(R Z6862 u64 64),Z2418,Z2418⟩,⟨Z3422,(R Z7681 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z639,(R (R (R (R Z5033 u15 15) u60 60) u109 109) u124 124),Z639,Z639⟩,⟨Z1792,Z6046,Z1792,Z1792⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7072 u80 80),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3713⟩,⟨⟨Z966,(R Z5339 u26 26),Z966,Z966⟩,⟨Z1969,(R (R Z6334 u46 46) u80 80),Z1969,Z1969⟩,⟨(R u57 Z2914 57),(R (R Z7304 u80 80) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4721 u60 60) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1254 57),(R (R Z5695 u60 60) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2223,Z6734,Z2223,Z2223⟩,⟨(R Z3258 u111 111),(R Z7530 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z384 u80 80),(R (R (R Z4891 u60 60) u78 78) u124 124),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1593,(R (R (R Z5825 u60 60) u109 109) u124 124),Z1593,Z1593⟩,⟨(R (R Z2503 u80 80) u111 111),(R Z6898 u111 111),(R (R Z2503 u80 80) u111 111),(R (R Z2503 u80 80) u111 111)⟩,⟨Z3488,(R Z7764 u46 46),Z3488,Z3488⟩⟩,⟨⟨Z669,(R Z5056 u15 15),Z669,Z669⟩,⟨(R u4 Z1828 4),Z6118,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2742 117),(R Z7133 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3758⟩,⟨⟨(R u53 Z1043 53),(R (R (R (R Z5379 u26 26) u60 60) u106 106) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2001,Z6418,Z2001,Z2001⟩,⟨(R u121 Z2935 121),(R Z7384 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R (R Z4039 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4774 u78 78) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1339,(R (R Z5728 u109 109) u120 120),Z1339,Z1339⟩,⟨(R (R Z2267 u12 12) u60 60),Z6774,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3321,(R Z7602 u111 111),Z3321,Z3321⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R Z4934 u15 15) u60 60) u124 124),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R (R (R Z5857 u60 60) u120 120) u124 124),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2598,(R Z6970 u64 64),Z2598,Z2598⟩,⟨Z3591,(R Z7802 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z5258 u106 106),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R u68 Z1864 68),Z6194,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),(R Z7168 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3803⟩,⟨⟨(R u86 Z1114 86),(R Z5402 u26 26),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2032,Z6538,Z2032,Z2032⟩,⟨(R u121 Z2979 121),(R Z7425 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32300 ok32300)
