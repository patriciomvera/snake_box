import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s11959 : Store4 := (node (node (node (node (node (lf 155659) (lf 5436416069) (lf 3408231) (lf 1035923578652721198)) (node (lf 7600842271574581174406) (lf 8191327264458147414166) (lf 8926216236) (lf 117656066457686)) (node (lf 794653) (lf 958547) (lf 1144040758115811430) (lf 1153006177068728342)) (node (lf 1098979476296319140) (lf 140204243140798) (lf 1144030862041055260) (lf 140752388292696))) (node (node (lf 106501) (lf 6107553867) (lf 3187075) (lf 1035941170838618166)) (node (lf 10403111059) (lf 12765696388194831515674) (lf 1144009971790233646) (lf 78074720927756)) (node (lf 3288670247) (lf 7852564533) (lf 8321859612) (lf 6789149506826970382372)) (node (lf 105016045559963) (lf 3178785) (lf 139646433460252) (lf 105016045559963))) (node (node (lf 1253511) (lf 14027448521) (lf 95666437472263) (lf 102261024571450)) (node (lf 12416393367) (lf 1892455) (lf 8926494774) (lf 14899314700)) (node (lf 1433647) (lf 16577781975) (lf 963869282075574300) (lf 1153029268558086192)) (node (lf 8523341879) (lf 3424567) (lf 7822347315643144585246) (lf 8523341879))) (node (node (lf 10403029131) (lf 134154915848402) (lf 126452897726492) (lf 954876379022393422)) (node (lf 2080595991) (lf 614443) (lf 117656670470230) (lf 140747823333396)) (node (lf 11879702673) (lf 1024123) (lf 963872580610506780) (lf 14497054808)) (node (lf 516153) (lf 3473749) (lf 116554675683372) (lf 516153)))) (node (node (node (lf 1204357) (lf 7047094345) (lf 3359083) (lf 98962489393204)) (node (lf 3288473615) (lf 53332287348821) (lf 139646903238700) (lf 8322285658)) (node (lf 97867676287139) (lf 974899) (lf 86865042718748) (lf 17181098006)) (node (lf 93696104730989123407855638) (lf 3547567) (lf 117656066375708) (lf 93696104730989123407855638))) (node (node (lf 1155205) (lf 1495237412451287052) (lf 3416479) (lf 117656066375734)) (node (lf 83418980732527781374738436) (lf 140202699514015) (lf 1035926879268028468) (lf 140746883760140)) (node (lf 15637749927) (lf 16443416757) (lf 927837185984806940) (lf 107763145932836)) (node (lf 103366643826842) (lf 3260711) (lf 7822203200455068467230) (lf 103366643826842))) (node (node (lf 1253509) (lf 5839167571) (lf 95666571690012) (lf 1144016568389992506)) (node (lf 50029859676187) (lf 135255501365446) (lf 102263507681338) (lf 82472901722126)) (node (lf 91277957943850287122169870) (lf 16577667257) (lf 1035926877187244060) (lf 17181311024)) (node (lf 34638576148527) (lf 3391803) (lf 954849988864278558) (lf 34638576148527))) (node (node (lf 79174300680324) (lf 12618104419557713788998) (lf 139647037456412) (lf 113256409333838)) (node (lf 105014032031895) (lf 7449927727) (lf 126452763508826) (lf 11811553300)) (node (lf 3959857203) (lf 208915598884980) (lf 102262903357468) (lf 17181425726)) (node (lf 13356277955) (lf 3359067) (lf 126450683084844) (lf 13356277955)))) (node (node (node (lf 1204359) (lf 14564270279) (lf 3285391) (lf 1144013269855109172)) (node (lf 11879456911) (lf 14564384921) (lf 95666437718062) (lf 126450683117664)) (node (lf 1368103) (lf 2023669) (lf 963857187447488540) (lf 101165404979226)) (node (lf 12416622745) (lf 3293449) (lf 8322236444) (lf 12416622745))) (node (node (lf 188423) (lf 122609573945487) (lf 3539325) (lf 6711672886)) (node (lf 711652314142883974) (lf 139652943691934) (lf 8926101558) (lf 1153006176397639692)) (node (lf 15637815465) (lf 7986798679) (lf 95664222879772) (lf 12617826342)) (node (lf 1548474) (lf 3522861) (lf 86867458834462) (lf 1548474))) (node (node (lf 1384593) (lf 14295916739) (lf 9060139036) (lf 117654187327564)) (node (lf 86871821664394) (lf 1621353597059530792) (lf 139646903238732) (lf 12617629710)) (node (lf 96768768655502) (lf 17248755897) (lf 117653515976732) (lf 122058408656952)) (node (lf 69823216672815) (lf 3522875) (lf 86868130218014) (lf 69823216672815))) (node (node (lf 81604190059559036492267526) (lf 122610110881991) (lf 95666437472300) (lf 963886874932985940)) (node (lf 122608365592727) (lf 1908945) (lf 9060712544) (lf 12751192084)) (node (lf 12148170899) (lf 208915598884980) (lf 139646433067036) (lf 8560262135479863541828)) (node (lf 954873085387358340) (lf 3490139) (lf 95665833558062) (lf 954873085387358340)))) (node (node (node (lf 1335443) (lf 15638077641) (lf 3424627) (lf 6443073590)) (node (lf 14027202705) (lf 1558312547387064394) (lf 95666572099630) (lf 139646433460320)) (node (lf 127005338427555) (lf 8389566565) (lf 86869740339228) (lf 118757591285786)) (node (lf 11585104751532957909018) (lf 3244303) (lf 8322285596) (lf 11585104751532957909018))) (node (node (lf 1368199) (lf 122059683840142) (lf 3441023) (lf 126452159529014)) (node (lf 204823) (lf 843875) (lf 8926216246) (lf 12617613324)) (node (lf 24741897609229) (lf 2023655) (lf 98959670804508) (lf 122058408591408)) (node (lf 4228341807) (lf 3424565) (lf 86867459014686) (lf 4228341807))) (node (node (lf 1646761) (lf 1744981) (lf 9060433948) (lf 8322285644)) (node (lf 1946378261) (lf 1908905) (lf 113258624155726) (lf 972859988789870612)) (node (lf 3288719405) (lf 1153056760913395896) (lf 8321941532) (lf 140752388030520)) (node (lf 140200551866527) (lf 3375437) (lf 86869740879902) (lf 140200551866527))) (node (node (lf 113811198828687) (lf 122609976631495) (lf 8926101548) (lf 116556554829908)) (node (lf 999903581552427150) (lf 17248690353) (lf 8926494820) (lf 15570108436)) (node (lf 103916265447603) (lf 1720444884832075838) (lf 113258019799068) (lf 17181573200)) (node (lf 127008023109831) (lf 3490145) (lf 963865984212058158) (lf 127008023109831))))) (node (node (node (node (lf 286731) (lf 5973286981) (lf 3457383) (lf 95665833902126)) (node (lf 1187857) (lf 9076798002144061571222) (lf 8926298156) (lf 1144031961552781398)) (node (lf 10625756948515482959888) (lf 958515) (lf 139646903238780) (lf 1153018271696814102)) (node (lf 1098981675319574692) (lf 2105599) (lf 117653784674332) (lf 2097374))) (node (node (lf 172037) (lf 42336231399437) (lf 3219847) (lf 113258019799094)) (node (lf 12013723795) (lf 140202699579599) (lf 98964972421172) (lf 738667307118788620)) (node (lf 7046832169) (lf 7852433461) (lf 139646432804892) (lf 1153018272636338212)) (node (lf 103916399648923) (lf 3211553) (lf 954849988058644510) (lf 103916399648923))) (node (node (lf 1384583) (lf 14027448465) (lf 86870344319004) (lf 102261293056058)) (node (lf 14563877015) (lf 57731273252903) (lf 139646903238710) (lf 127552744914956)) (node (lf 26941189316623) (lf 17249001689) (lf 98962086723612) (lf 114361021104176)) (node (lf 4228243487) (lf 3473719) (lf 927828391100006430) (lf 4228243487))) (node (node (lf 10403045515) (lf 1098997070630109380) (lf 8926494748) (lf 963883576398102606)) (node (lf 2080595983) (lf 13355992208999971373098) (lf 117656670666838) (lf 828752495148040212)) (node (lf 97318457376912) (lf 1040507) (lf 102260621656092) (lf 1818812)) (node (lf 516145) (lf 3490133) (lf 117654187327532) (lf 516145)))) (node (node (node (lf 1335429) (lf 7047159881) (lf 3391851) (lf 927840485325258804)) (node (lf 139277) (lf 12691792317210438467608) (lf 810743599364210734) (lf 139646433230938)) (node (lf 55528894341157) (lf 811091) (lf 86866519113756) (lf 140752387751958)) (node (lf 1515577) (lf 3383707) (lf 1144031961552699420) (lf 1515577))) (node (node (lf 1351813) (lf 1695823) (lf 3441021) (lf 6443188278)) (node (lf 1237015) (lf 139652943757518) (lf 98964972994612) (lf 82472767504396)) (node (lf 11879653541) (lf 8523800679) (lf 963865983540641820) (lf 1153018272770555942)) (node (lf 104466155454618) (lf 3375405) (lf 783713203023888414) (lf 104466155454618))) (node (node (lf 1384581) (lf 6107603027) (lf 98964972404764) (lf 113256140750924)) (node (lf 50031738724379) (lf 135255501365414) (lf 102263507877946) (lf 1153003977508569102)) (node (lf 91277957943849737030778894) (lf 16443580633) (lf 98964368424988) (lf 140752387964976)) (node (lf 69823216705591) (lf 3440955) (lf 954849990743326750) (lf 69823216705591))) (node (node (lf 9463480452) (lf 122610110882003) (lf 86870344859678) (lf 113258019946574)) (node (lf 105014032031887) (lf 8523735119) (lf 8926494810) (lf 104466221613076)) (node (lf 3959873587) (lf 208915598884980) (lf 1144016568389681180) (lf 140752388079678)) (node (lf 14161600707) (lf 3391835) (lf 8322285612) (lf 14161600707)))) (node (node (node (lf 1204363) (lf 15638012103) (lf 3482023) (lf 102261024309302)) (node (lf 14026940559) (lf 14564368585) (lf 954858787440328750) (lf 139646433263712)) (node (lf 56628540203047) (lf 2007251) (lf 86867458637852) (lf 12617728026)) (node (lf 101716906541208) (lf 3195149) (lf 139646433181724) (lf 101716906541208))) (node (node (lf 319495) (lf 122059751022790) (lf 3359103) (lf 126450683084854)) (node (lf 963853893275631750) (lf 6510288977) (lf 113258623778870) (lf 846766899294666764)) (node (lf 3154485291) (lf 7986798647) (lf 1035923578652311580) (lf 101166881374256)) (node (lf 1548468) (lf 3408175) (lf 86867861487646) (lf 1548468))) (node (node (lf 1646737) (lf 14430134467) (lf 9060319260) (lf 6443188300)) (node (lf 102265185853586) (lf 1908967) (lf 113258623877198) (lf 14899331086)) (node (lf 104465417232526) (lf 15638143161) (lf 6040240156) (lf 104465953177656)) (node (lf 69823216672799) (lf 3375425) (lf 86869740830750) (lf 69823216672799))) (node (node (lf 81605370651179753903570950) (lf 135804653084887) (lf 98964972404780) (lf 116554675732564)) (node (lf 122608365592719) (lf 1908913) (lf 139646903238752) (lf 13959299092)) (node (lf 12550824099) (lf 1720444884832141422) (lf 963883575726948380) (lf 17181491270)) (node (lf 116561655931012) (lf 3539291) (lf 837765194645454894) (lf 116561655931012)))) (node (node (node (lf 1597603) (lf 15638143177) (lf 3539315) (lf 8322121782)) (node (lf 1543675923) (lf 1558312547387064346) (lf 95666437914670) (lf 139646433460324)) (node (lf 783718705347707014) (lf 8389566549) (lf 1144001175226662940) (lf 14899429402)) (node (lf 11585104751532957843482) (lf 3195157) (lf 139646433230876) (lf 11585104751532957843482))) (node (node (lf 1630343) (lf 1712209) (lf 3473791) (lf 927843784262795322)) (node (lf 3825410071) (lf 57731139018789) (lf 9060483126) (lf 140750105968652)) (node (lf 1351106279510458404) (lf 2023639) (lf 837768490630152220) (lf 104465416306736)) (node (lf 4228341791) (lf 3473717) (lf 86867861667870) (lf 4228341791))) (node (node (lf 7379454317793767374980) (lf 46734814781461) (lf 8926265372) (lf 139646433230924)) (node (lf 1946378253) (lf 909387) (lf 116557158842452) (lf 10066509844)) (node (lf 3288703017) (lf 1108019664322756792) (lf 139646432886812) (lf 12752224318)) (node (lf 140200551768223) (lf 3457357) (lf 1144001175227203614) (lf 140200551768223))) (node (node (lf 6420178585566483398790) (lf 118211661586583) (lf 113258623778860) (lf 1144030862041153620)) (node (lf 253981) (lf 140753059315888) (lf 139646903238756) (lf 2097172)) (node (lf 103916265447589) (lf 14093884496544902529086) (lf 116554273030172) (lf 140752388227152)) (node (lf 7896134315035445444742) (lf 3514795) (lf 95663954804782) (lf 7896134315035445444742))))) (node (node (node (node (lf 286739) (lf 7047028805) (lf 3539303) (lf 1144009971320225838)) (node (lf 1140973581) (lf 9076798002144061472918) (lf 126452763508780) (lf 6711672922)) (node (lf 11208532131) (lf 974947) (lf 783713199668314140) (lf 12617695254)) (node (lf 31339772698647) (lf 3416479) (lf 117654187327516) (lf 31339772698647))) (node (node (lf 303109) (lf 1495239061920104516) (lf 3375485) (lf 116554675683382)) (node (lf 14161207443) (lf 122609976598687) (lf 98964972601396) (lf 9395404812)) (node (lf 11342766245) (lf 2007253) (lf 95661135872028) (lf 7231952429390097743908)) (node (lf 104466222637234) (lf 3244321) (lf 86867458752542) (lf 104466222637234))) (node (node (lf 1646727) (lf 114912791167120) (lf 86870478536732) (lf 1035930175722487866)) (node (lf 14564139161) (lf 108203214782563847118798886) (lf 102263507484730) (lf 17181016076)) (node (lf 34637904994319) (lf 17249001657) (lf 98962489376796) (lf 118759067680816)) (node (lf 8523341871) (lf 3522871) (lf 927828392979054622) (lf 8523341871))) (node (node (lf 42334217805837) (lf 1761367) (lf 9060712476) (lf 113256140849230)) (node (lf 2080563215) (lf 8523735143) (lf 9060483162) (lf 103365099159572)) (node (lf 1466419) (lf 1007707) (lf 102261024309276) (lf 2097340)) (node (lf 466993) (lf 3424599) (lf 6443188268) (lf 466993)))) (node (node (node (lf 1597573) (lf 13490512069) (lf 3457387) (lf 954862083492184116)) (node (lf 401425) (lf 14564384981) (lf 95666437537838) (lf 139646433263706)) (node (lf 92370051022980) (lf 679987) (lf 927828389891653660) (lf 91269800181786)) (node (lf 3825655861) (lf 3227913) (lf 6443188252) (lf 3825655861))) (node (node (lf 1613957) (lf 44535523106831) (lf 3473789) (lf 126450683035702)) (node (lf 84022336846697872777953286) (lf 122609909481630) (lf 1144013270325116980) (lf 84671790792716)) (node (lf 12416524453) (lf 8523800663) (lf 95663551791132) (lf 7231952430489609371686)) (node (lf 12685099188) (lf 3440941) (lf 810734800385507358) (lf 12685099188))) (node (node (lf 1646725) (lf 6107619411) (lf 98965106622492) (lf 1144027563506122828)) (node (lf 50031738740763) (lf 135255433986214) (lf 8926298188) (lf 84671925010446)) (node (lf 105015240155279) (lf 17248887001) (lf 1144013269854748700) (lf 1153049059767681072)) (node (lf 69823216705583) (lf 3473723) (lf 963857188119035934) (lf 69823216705583))) (node (node (lf 9664831620) (lf 119311441748167) (lf 86870479077406) (lf 1144027563506270286)) (node (lf 122606218076303) (lf 8523735087) (lf 126452897726560) (lf 1540116)) (node (lf 12550840499) (lf 208915598884980) (lf 6443073564) (lf 7969930296323065118788)) (node (lf 115462010077379) (lf 3440987) (lf 139646433230892) (lf 115462010077379)))) (node (node (node (lf 1335435) (lf 14564270277) (lf 3359091) (lf 113254932774966)) (node (lf 11879456909) (lf 14564368537) (lf 963865986695086126) (lf 126452159529056)) (node (lf 88858040197222780681601030) (lf 2023635) (lf 86867861291036) (lf 140750106083354)) (node (lf 1531963) (lf 3162383) (lf 6711672860) (lf 1531963))) (node (node (lf 1171591) (lf 114363102445710) (lf 3383707) (lf 8322285622)) (node (lf 963857191877664902) (lf 193520556769360) (lf 116557158711350) (lf 96766418878476)) (node (lf 3959791659) (lf 7986667575) (lf 95665833492508) (lf 999900284157624368)) (node (lf 1564735) (lf 3457327) (lf 837756398552432670) (lf 1564735))) (node (node (lf 1384601) (lf 14430134419) (lf 113258757996572) (lf 8322236492)) (node (lf 102265185853578) (lf 15638257865) (lf 113258758144078) (lf 17181032462)) (node (lf 104465350049934) (lf 1153056760913527000) (lf 6442893340) (lf 999903583229427768)) (node (lf 105015911243935) (lf 3522881) (lf 86868130267166) (lf 105015911243935))) (node (node (lf 96216999387275) (lf 122610110881943) (lf 8925921324) (lf 116554944217172)) (node (lf 855771350710796430) (lf 2105553) (lf 139647037456480) (lf 14496235540)) (node (lf 1482805) (lf 14093884496544902529086) (lf 113255738097692) (lf 8560262142076933308496)) (node (lf 56630687948871) (lf 3318163) (lf 954858784957300782) (lf 56630687948871)))) (node (node (node (lf 7158066364012550996100) (lf 5302231115) (lf 3252619) (lf 954876376337989686)) (node (lf 1812111379) (lf 1558312547386998810) (lf 1035923580733145134) (lf 792710506875322380)) (node (lf 1035920284480454790) (lf 8389566517) (lf 6442811420) (lf 17181130778)) (node (lf 94905178124557991190806554) (lf 3227927) (lf 139646433263644) (lf 94905178124557991190806554))) (node (node (lf 79791760605869320014184452) (lf 53331750412365) (lf 3506559) (lf 954865382027067450)) (node (lf 204821) (lf 13134604255219359170596) (lf 8926298166) (lf 104463000387596)) (node (lf 1351106279510458380) (lf 17114783975) (lf 98961147199516) (lf 999903582692556848)) (node (lf 8523341883) (lf 3522869) (lf 1035914782559535134) (lf 8523341883))) (node (node (lf 1006739467) (lf 48933972254741) (lf 9060483100) (lf 139646433460300)) (node (lf 1946329101) (lf 909355) (lf 116557159039060) (lf 10334978068)) (node (lf 3288702993) (lf 1153056760108089528) (lf 102259682131996) (lf 13289095238)) (node (lf 105015844126878) (lf 3244369) (lf 86869740912670) (lf 105015844126878))) (node (node (lf 7600770206283894702214) (lf 135804653068487) (lf 116557158711340) (lf 117654187360342)) (node (lf 794655) (lf 974965) (lf 139647037456484) (lf 17181687828)) (node (lf 9002857885867424759972) (lf 140754603131102) (lf 116554675683356) (lf 14899937368)) (node (lf 8486430125394151096454) (lf 3424613) (lf 95665833852974) (lf 8486430125394151096454))))) (node (node (node (node (lf 1138821) (lf 5973352521) (lf 3309929) (lf 1144009971320455214)) (node (lf 139279) (lf 1777753) (lf 8926494764) (lf 126450683084890)) (node (lf 12013854883) (lf 974931) (lf 810734797835190300) (lf 14899396630)) (node (lf 93696104730989123407855654) (lf 3514795) (lf 117654455762972) (lf 93696104730989123407855654))) (node (node (lf 565253) (lf 1495239061920104460) (lf 3391869) (lf 117654187327542)) (node (lf 46732801187861) (lf 140202699579551) (lf 98964972798004) (lf 122055186087948)) (node (lf 12416524455) (lf 2007221) (lf 837765192095219740) (lf 7305739405685070168100)) (node (lf 104466222637210) (lf 3227943) (lf 86867861405726) (lf 104466222637210))) (node (node (lf 1187973) (lf 1728595) (lf 95666437472284) (lf 102262903668794)) (node (lf 1269787) (lf 108203214782563297027211302) (lf 102263507599418) (lf 9529622542)) (node (lf 91277957943850287122169894) (lf 16577798361) (lf 98962757812252) (lf 14899609648)) (node (lf 8523341855) (lf 3359035) (lf 954849988461625374) (lf 8523341855))) (node (node (lf 81000833945388945089052676) (lf 48934106488855) (lf 139646903238684) (lf 1144027563506221134)) (node (lf 87421577519247) (lf 7449927759) (lf 8926298202) (lf 11140382740)) (node (lf 3691421747) (lf 1007675) (lf 1035930175722176540) (lf 17181687996)) (node (lf 175926021652528) (lf 3277145) (lf 6711672876) (lf 175926021652528)))) (node (node (node (lf 1138823) (lf 14027399367) (lf 3539307) (lf 1035926877187604532)) (node (lf 9731956877) (lf 14564384969) (lf 837765197128482862) (lf 139646433460314)) (node (lf 98967322140804) (lf 111830139851395718072385586) (lf 954849988058529820) (lf 96767358402586)) (node (lf 12416622761) (lf 3260681) (lf 126450683035676) (lf 12416622761))) (node (node (lf 122887) (lf 122609573945543) (lf 3506557) (lf 8322236470)) (node (lf 84023517438318590189256710) (lf 139652943757470) (lf 102263507337270) (lf 999883789067042828)) (node (lf 12416589993) (lf 8523800631) (lf 95663954444316) (lf 8560118003799113007142)) (node (lf 12685099188) (lf 3457325) (lf 810734800788160542) (lf 12685099188))) (node (node (lf 1253521) (lf 14430150867) (lf 8925921308) (lf 116554675683404)) (node (lf 102815008776331) (lf 1908841) (lf 8926494796) (lf 1153006176531857422)) (node (lf 104465417232550) (lf 17248886969) (lf 113254932594716) (lf 12617973816)) (node (lf 69823216705567) (lf 3506491) (lf 86867861782558) (lf 69823216705567))) (node (node (lf 43433863667727) (lf 119311441748119) (lf 86870345089054) (lf 1144027563506499662)) (node (lf 122608365592731) (lf 7449731119) (lf 8926494816) (lf 17181409300)) (node (lf 12148170915) (lf 25502392442) (lf 8322121756) (lf 8560226106682844512324)) (node (lf 55531042086981) (lf 3473755) (lf 95663954509870) (lf 55531042086981)))) (node (node (node (lf 1597579) (lf 14564335817) (lf 3391859) (lf 6040420406)) (node (lf 14026940557) (lf 977398781112287384) (lf 95666437881902) (lf 1144040757645852768)) (node (lf 127005338443943) (lf 135256306499762) (lf 86868129726492) (lf 114359544709146)) (node (lf 11585104751532957909034) (lf 3211535) (lf 126450683084828) (lf 11585104751532957909034))) (node (node (lf 1237127) (lf 122059751022734) (lf 3408255) (lf 139646433230902)) (node (lf 1677910037) (lf 827491) (lf 117656670355510) (lf 855787292689154060)) (node (lf 3959808043) (lf 2089207) (lf 1144009971319816220) (lf 12617908272)) (node (lf 4228341815) (lf 3522863) (lf 927828389892030494) (lf 4228341815))) (node (node (lf 1646745) (lf 963886882651390098) (lf 117656804573212) (lf 139646433181772)) (node (lf 102264984453258) (lf 1908937) (lf 113258623959118) (lf 140752387686414)) (node (lf 1450033) (lf 1153056760913526968) (lf 126450682740764) (lf 14899675192)) (node (lf 140200551866543) (lf 3547567) (lf 1035914782559698974) (lf 140200551866543))) (node (node (lf 96217938927759) (lf 135804250415303) (lf 102263507337260) (lf 1035944469373648980)) (node (lf 999886538786652302) (lf 2105521) (lf 126452763508836) (lf 1818644)) (node (lf 11363716797751741530148) (lf 1720444884832141374) (lf 113256140750876) (lf 14899871824)) (node (lf 127008023060679) (lf 3375457) (lf 954858786836348974) (lf 127008023060679)))) (node (node (node (lf 1089541) (lf 6107537483) (lf 3449251) (lf 113255738097718)) (node (lf 1812127763) (lf 12765696388194831515674) (lf 95666438111278) (lf 792710508485935116)) (node (lf 1035923583082487942) (lf 7852564565) (lf 6711246876) (lf 140752387784730)) (node (lf 105016045559987) (lf 3277079) (lf 126452159528988) (lf 105016045559987))) (node (node (lf 1187975) (lf 12396644407632502259728) (lf 3539327) (lf 963872581281824826)) (node (lf 729113) (lf 13134604253569890156580) (lf 126452763508790) (lf 118756651761676)) (node (lf 1351104630041640972) (lf 17114783959) (lf 927840484519739420) (lf 107763951239216)) (node (lf 4228309039) (lf 3408183) (lf 86869740716062) (lf 4228309039))) (node (node (lf 1812062219) (lf 12544308436063486623812) (lf 8926298140) (lf 954876377143345230)) (node (lf 1302559) (lf 811051) (lf 117656804655190) (lf 122056125661204)) (node (lf 11879702697) (lf 1153055660596461752) (lf 927843783054671900) (lf 13960183888)) (node (lf 139650795946142) (lf 3424597) (lf 1035914784036143134) (lf 139650795946142))) (node (node (lf 7600842263877932630150) (lf 135804116066455) (lf 117656670355500) (lf 1035945568885276758)) (node (lf 237593) (lf 958563) (lf 126452763689062) (lf 84672461881366)) (node (lf 1098981675520925874) (lf 140754603131070) (lf 116556554731548) (lf 17181638744)) (node (lf 8486466154191170060422) (lf 3457381) (lf 95664223289390) (lf 8486466154191170060422))))))
set_option maxRecDepth 524288 in
private def p11959 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf8c21742b586da08f415a842e87c3097c11283db07c10f963e5829880f7018c03d40c181420304058426984d20f941f6435f86be1d2a207c4370f9605d2206c38506e101f6031807c880f0fec1c3c7b906d902060498080856b0e1c15a43fb849a0fe610f829887eb088414c43d7866e0df20bac21f0f11029e0ba80a685430d9c150438186c20e0206ac36701a90dc61b0837087a70d8c1e9409b8062026a1bac36306e9066e1b287e0822b0d8c1fc40af86ce066a033c02100cd02b601880ae80e300c4056402f805e01c2039c02f00e500ce01981148153008c054437786c60dda1d4c41107510e9e20e83a6873b10741ce43bd87ae0ef21d8c3d707610f8e1fd83e287d7104c20643b9883e0ee21efc41f07bd0e461fa8406861f106c18742e3881e0b8a01ec39100790c360e780cd03320c341b1819b05c20c2416e87c1086e10a41f5829e8f330d8c3d6419786ce065a0cec367033906661b3819886df0d841b7429d86ca0a7214cc36505310a6e1b2829a853f0d9414f42bf856e0afa3acc09500d11c9e09287b4823700e408d411d807204720ffc03b03fd07f601d81fc83f700ec0fd411f8072047a086c02b021901ae014806a80ff00d403f40b3806e02ca05ac0370169020601a808080f700d403d407d806a01f2036c02900d902c601b80b0821f00ac08741f1805a07c20f9c02d03e51c861b087988e070d843ac42c3830a1c0a12ac25304aa007215ec18d057a042c39382c30e411fc601a803902a104ee085813a8eb30d941b1868e88670cec169843283d707ac01d828086bf07943ac41eb86760a0414181eb03f90d761ae831106bd1bc635e80dd0de11ab606c80dd0d591fbe1aa8357018a064a360c6f701ba1b023f6c00f002203423f5c7eb01f603f42cc47eb8bb2040428c43c786c20f1a162c2b905d20ccc16247e9826e1f9e0e687e6858b044c16247e785da0dae1b0836a8fcb0c641b647a9866e0dfa3d0c33708150ebe20983ae8f170f04215472f84421e22280c31906d110d619387a085bf0cd416f440586d212fa1e2c501037e059c0c682b705d20ccc0898435030e0b3c1e282c507ae1012396c13708290db61b0836c876b0b4c19c82ca86eb093414d436b86d60ed41ba43c78f160f1a1ffc43107aa079a1fec26d062d0af608582bc8787042c1fe43bb878613f215ec2b70642059c0c682bd02ee0ffc20983ba8dcb04d420a43fd86420adc0ac8133057a04ec1fe841f07590fde0ac83f689fb059c0c6818689df040427743cd87460f3227dc7a9061d029e01580a703661b9221ac02b005a1c8439782bb0e59108e153837c87ef04cc0a343e987d210d41fb82b4884313bc07e846e871b104c1ff423f847e0e3401e441987fa107c215441788060fba1eec429082e0c3a1d2c103074a0e7204dc09b015d0f0620f83c08743107c20c830e872b0e842108394874b10741d2439388460e4a1c6c38d083a0f721f8c4fb09fa016a1e8c09300b50dee062805a81ab0cb4126829b07e20fec1e7843d03360b741bd40d381aa004c069437186360dc2150c19b05420f441eb83f28fc70cf41bf43e5883e0f923ddc3d707a10f0e1e184038826100a219c1f905910dd621983c706c60dd418481968f0f1e94212441586ce06dc3dd41bb86ce06ec066878703320b8420a47e1849a0a623c3c1bb0f0d0b1e15c82c68f8f0cac172837287170e2c3e3438f871e00f23efc7d306e5103620682e28fbb0cfc1be442786c20cb41bb4385870a109a3e9c3650fa51eae1b2821f0f551f6e1c5842f0f9e1f1a3ecc43507d11f1e1b2829d05360b6c3e3437986c60de23d6c2eb06f10fe6197837687170d84219843707160e1421283eb0f590e1e1c383f887031f4c1b9428583b20e02140c285062a0a020e8c2ed06c60cbc0e8837486d30d8c1b483b70faf0d8c19582e506e91f560fc834105991f4e1db836e8817075c1bf44098716102417143b385c6051c205842907651f461718425086a10223e7c38707e11f361b187cd06d210941c583e908661e723e6c22105d60d8c17e830106e61e8c14c47cb88520faa3e4c3730f471e8c1f547c7860e0dca3e2c32d06e51f0e21683db88260f6a3d5c437070a0fac219838b084a1eaa3e0c36306e91efe03c87bd83aa054a1dbc3b508650e261c483b6858f07d416347ab8f560a623ddc16b032d0dce1b1837287b30fa421a83d88f730fa41dac43508490e8e20983b4871f10441c7439b8736108c1d147b782da0692139c26b04e60c5a3dac105021909f6193817e84f309f413c831683070c9c0c14069805201a23d9c1250072041408e47b186c21ebc14e819907d20c0c3c547af86c20f1c1e7838b070e10941f887ad85361eae1808370882b0c3414f42198432016a16fc371084a0e2c1e38415032e0b7c18747a98832107c1e547a7809e0a5a3d2c435078d1e8e1c284368f230adc19087908f4305b40c1479f873a10741cc479d86c60bac1108373060e0a621eac38907a91e6e3c283f68f330c741b5479786c61e5a3c9c3630f251e5e1bb82fd06d51e4e3c9838b084a0db417e830306ee06643cac437079310a41e4479386c60f1c219819906120dda3c8c10b057d1e3e11e82b48f1b0d8c1f4878b871610941b4478986ca092c14c478786ca03340cd43d382b20bb40e281e706ea0f4c3c2c4350865) (ReplayFast.packedGroup 6 0x1cb2191c2210336105c163409782ce0c8c0c6809683930ba40e4438b839a0cc61768340853f037435b419d849a0f3c14f819d086e0e2a163c331058d1c2e15b87d10fc90f36212836e83470dc420c81a286d70c641f6434186d60d0418187f686831f0417e836a86131f3c21e83f30f7606f418441c983921cb408983cd028d0ae6099815905710b9e3c287d9049a0d043e242c785ce0b1a36bc1bd077f02dc1df836c87c70c9c015818085771d0415d8722810b07bc1b883e30109104e3ec841285a31cbc3d182d08c8b07141bc43b783820452171c1c505c50b861db837882730b8409c45678f121f3c3cb430986f20ddc16e8308881f04dc1cf43cb865a10421bec2a906f908fe100823e85a30bac1b94139827208a201ec03d05a1084610881fe878f0cec1ad43a78dae0394385439d85520f9a058c0b10c890e261c2836e8543093c1468282853b0a9c1f340b5853a1e8c08a40b18202159a002c39d074e0012051c0b501620cec0514281849a0fd2122c3c70dc908f610f83ea841b093410641cf839e0a820d1c31f034508e610b8244841f07bc107422580f208e2107c23d044907f6140820f03f9094e1e08252853f0f243e5829e81eb01e407a429f87120a7a186c40f0f810b561e582d485430c343ca82a0879f1eec21f83cf0f9e09343e0834185b60a7a0ccc0cb03310b5617587c083ef0b541a081f7059112660898498902300dc01a80f480ef01dc0a9480f85da0dd43d187c4843b0bbc10e8408873f08841cf47fb8f0a1e943fd47e7826a1f9a406c3870e5d09fe13f859a8f5b04cc0ac87ac8f931e141d543b3838a1f8215cc2b905d2044c1d941758f9205d22e1c7cf02e90f2e3d183f484a70f2c21c87fa8427084c14041fd85060a0412981fc813f021c04f433f82d21822165c6fb01ba1b12142c33f054e0a12151c2cb0b860a8c2e642cb81be0aa416546198c3207bc318421583ae06920f9c21503e50fa611e83e902e9201e1b681590266201c21642df826605643fe420d86c206dc0b582de8357082c10641a78356069c0b681b28e670e54399473b83aa069a1d4c16d0d650e7e17783ea83771e943ec81ba859b00e401d82cc806700cc1d4839e872b078439d407380e6040e1ca810289f70d9c0b586e5066a13ea057c1b9026e02ba405c1b70331201e1d7813c8ffb019409e47dd8dda037435c47a783ae06aa3cec1770ab51e1e04a806c8e8b07543db473f8dd20364387472784960a7a1eec36504960f7212ec7450dd2097439f46b383aa06aa331c1c706f10f963e2824d07ca10da030c06100d514ce19787850f4a1f0416e841487170b743e0417381920e2a00cc01902e504ee0ac81330275149e09b87e50f0e10521f6c36d084a1e940de832f082a0b7405b43bf884a0b741df42a1819a0de41bb82dd05b60c1c1504019802a006406843b180ca1aca124c3b1086102de1f687c080df0bbc03740a9817a02a2042c31b0491019e0428066813702dc04d4423867e108a1a5c34b0a4d1136015872687cf0cdc1f343bf8f4a065a1bdc12f06f5025e1ee83bf030d024e04b806c80fb024c11880ed00f9086604a839280ff024c03f412582620862082c10502490f9e1c1837c871f076c1bf4225843a0892165c5c3054e198a145c2cb03fd08361c783e7051507c619c82c883d307a410681f087770174042807283f708440fd40a1814202ca1d2c32702da09ca1cdc0090022016a003c007001e016a03dc0eb00f50e460ed811a84cf0a8c3ee409f8172027c07083a500e1014e02987a684c7093c146832504c502a6081839b0151086604c8218815b099c04380ac807b0e4401e4333866606fc16281130775112e225844d00b514a6223844900b514160de81c10c2509fe07d85da84f709ec13f831686970d2c29b8505100e14aa1a5c34b100a0cdc14245058a6614dc28285288a670d2c1c187dc8a531ff429a4505884a1f643c287c70a6610cc294879d0a590ca61a083288697202c295880d0a6e14c429a852f01fa1414152852905d60fb41a5480d901614ac1538805900a1412194c24f0651202e4028505100e14dc404c1d90f530e0c3d44807865a14c4296824d083a14d2402c0fd0a5d200e1b687b907e92006154828486970d2c1b947ff8256058a3fec53106d91fee3e082dd032d0c3e0bb8167061d1fe63e7842f06dd14c629a83190a610d2e1978524868f0d2c1a340a58166028e05280a3062d046608c814e82e705cc0d4478185661e02002c071000a00ca1cbc297064a0ce418b4125824a046a1a3c347062d0e4e030806880cf0174039806707260e5a3fbc795032d05de0b3818d02ed02b607280b900be027c1cc839d01590c26184819680bf017c03947438e8a0acc3a147f5876e0dba3f9c08f00d91f8617687c085330c1c16d8298831306340b381888f2f10f4217879686530ca418b41d383a604521c4c2e103390b8e1768378857f092c14d41a383de0afa0a5c1a3062d01be037821d02960e2417147b581960ef23d7c0cb01a91eb60898146833305ac0cc43bd8f5e0662187c3bd061d047e093811e82ff05b40bf478d86360db43dc81748493092412f442982da0c5a208c24b0821107e0e38798883b1e3414c82db08370db41db837288230c6c206878d053210dc20844138f0a0a64208c2db06e50fb61db836c87c7)) (q (ReplayFast.packedGroup 6 0x11da005c00d003e00ac004800b00961ea41f3811b08ea077415382a908d611fc1e4847a801b00ac00681b9037e12ba006c0090efe0564014802b001a13241ff84af00960024005811b003e00ac3d4838307ce077407882c30e550036099815900520024005804b001a1f9408d84bd028e04e2006c00d084a10c43d283d5032e079c0b2818b07c5007e00f84f28057007c01584d1003e00ac233802909120024250802d85be0ebc216836e805720242214029803e00240148503093e133c015802d090e118c099815900ca0b7c34e869f0756087426c8421066e2002016c02d0996130402580090016046c24f8147076a13fa016c009093e0564243402b80121dfa006c02b001a12ac1b080090916007c256802d07060b4c25384a906320bcc17484a508e604cc0ac88070e16088c3a0402b801a00ac004848b003e12b41c1877f08e605643a6402b803e00342568009091600ac01684a707061dfc239815905750036004800d093e13e419084870276042c1d683b902ee1302006c00d008e012426d878d09cd012602380090092124c05384708093012423e878d0901012618e813b0216029c1d683b902ee12d2023c31d001211e412b8490801b00b41318325003e0024024804700160034025804d0236064c1da81ff02b6057426183c507e105760258383066e1fbc167804b0012002c08d815d078604e419984bc82bb012c004800b023611d4199846a82b7012c004800b02360ed4015849b091a127415e8470828f04dc0e4413f841e0f64397413582260b1a00fc01f026a071409f813305da05640ad83b308760e8c0a38111076a13fc08984c082b7007c19784c0827f007c2434135801203fe0248047009601342948101092d03260e681a2803f007c09a80090192122c238849b0216002423880290056111c0d983b08193032424187e5084a1e140e884748193007c06484a70e4210943c281d10979032609982ed026a0d8c0248047009601343f2870b085a0e34064806504461e4422540c98fca10943c281d1085a0ebc099813f0216128a00fc009003e0b8400f82ed0192120c26481330681032600f831901921fa423b40c986321f9c3f284250f0a0744257401f82da0f8c0c581350192002400f82fd088211c4249849b088e0c3c3a487e5085a0f6c0328319016e0ffc08082db05d605740ad80ff044e08fc11442fd82da0f8c0c581350652120c22f83d300ca0bf44034329838a0bb40b683e30316032418c850107fe02dc0ac832d08fa1214194847e861f0024016832d04c6125209ac13508f1068e09b8330826b068c004813502da0f8c0c58491099a05640e283fe826b131409a838b061d0d060e68340861f002424842e18936123c1b5848c834700240d1848b094e0bb40e282e10fc9068e004831d0346126c1b6810b08560ee40bb848c84af1da426641a385da1c8421287850c890326064831b001212340e2804b0016046c1da840482730ed427b40c98382012c004800b02360cbc18d836d084a1e141d987d7076a1272053c1ef083100260648009063e0c6c27c4009814e002423180a7001213ba04bc1c10dca1eec21f8114801304e404b8327019209643d18009001a12e419781c1048a02dc1b484c705d613a40b684d306720c5c219825682730db421287d901921e8c1e5872f027212f427084d703820da421984f682730db4212842d07b60c3c06487d90f461cbc25983cb096e0adc1b18433096212fc0f781a3043e0b9409c8408861f03243d1825b865e1042053c0c90f4611d40e084870636120c2808481090a20341e581f108f607e423f409781921e8c1b1846f056e0c7c053847308ea0cbc0e081670902092c1ee8097086e04443eb846a814f11bc27180a70216032418f82b70092012c0c9825b089d029e08580a70191096e06487a306c600ac016832f031a0c3c371825b0e49138e255846f01920c7c3d1836d084a1e141db84a288df129c27c84eb0979106639084190f21032606484bd08de032427c87a3038200b413184e309c113ae3d181c10e420c742158369078213dc20081110769138e3d1836f084f10943c2842689bb055c3df446f8192136a07ac33905a60d52064c7c509ba03243f284c081930124004802d04c602cc3e884370fca13ac016826309c61f2c12682810536118c26c80c701960324265846f03aa03d226ec7c50fca13723e2c7a3084a1e143e283b709691f461db87a28f8b1f143d1832f084a1e140e083768f8b00b413184250fb212dc25883fb097111ae1da848488b707bc085872887cb087c1f2444388b611ac22d81010885116e07e80fb08b51e8e27987a30f8a040407d846a8f471e8c3e2c1db0f511e8e22d80fd088513ce279810108cd112617c835480e30cbc0b5819c806700cc038407b812201ea0a6c113089101ee0a6807a8e930704246427f8e9209fa3cac1a1035d0ef606683bc823b04a408e478981de06a23bfc04b008e058a1ffc3ff0fc91da61b6824902751d2607e81010a350f4610b83d08e471dfc15987788d6f1d240f1876889fb0a341aa43f985ae0b6402d433d8f960e141fc830186020db2166c33d059907c616981f0860b04cc0e282ed06c6087c1b7842d084a0fac3c283050fc1100619781c109f90f3e0e287f50fc101ce0e087d680bb037402e80728793044c16384010792) (ReplayFast.packedGroup 6 0xcec148828f04ca06cc19380910146026a040c0750101029e193809101460392040c2b10f0501d60d8800b03660a4419d828f02aa05b4095826f04460e9407b401d82be058402d400b851a0cec0058075003a0e0c1bf83e70846099c3d0819f034209ac13a834705f6020405385d90b9e083c2e44075803a002c146833b07060dfc1f3842304ce1e840cf81a104d609d41d2834705f6020411c81f3014e014408780750b9616a42d185c702d2170203ac0750ba216942d6845b0b7101d6107813f0b89007605b800b07ce09c40f8826b07060cec1bf8291051a07cc0d681ed064e09cc0ee817902e205bc3f88357023a00740cb807502a102de14e800b80160a3405b80f90b9203ec2be40f9820203f428740b7801609fc05b80f90d12173c0e38371084a1e1420f87d70cca10cc34340f981fa174c1b884250f0a0edc2d840b7801609fc05b8175038e03e40e4840d0ace10dc16d8662839319ac21986950cb20b94195830c81f3002c13f80b702ea071c1108567049603e431a417584960a1c2ec831b06e210ac2dd83df04be07bc2ea40b781fa02dc219817508221e3419585bc82eb177c0ba85be82430d4c17d40b785620ae2005c00b016e048414681c9057618720e4c3b7086e0e14146836f0541048614681210cf21f34339419d863a1832090c28d024204042bd4121851a1f34080857e81f30cbc0ce40b7801606c414380b701f2048418d836d085610941ef87850392097c183824b076619943df85fa83930af421987bf0c3207040e887d70c0104861b186350cd61a2432c84330f7e087c34a8603039217aa07cc1b1001602dc0908371085610941e08785047608cc21980f884670cec119861f076a07c4088826d08020554305423b8f1a0ae41db82a50c29048615d8120846704841b884250f0a0edc3e38620824304042bc40b780160bac090823306361f34315832f038202da119c6350d12196419781c10619048600582eb050e048418d87cd056a185c19783808243048432a862f0f1e1e6c1db412187d20b44197861a81f30dc421287850f8e0edc316400b851a002c33d828d0585002e00581b10e0603e4345866d0c6e10cc3df86970c0a196c10f81c90bd903e600581b106760a1c0d983a502aa09b414c823304760a7a005c1b10e0603e434582210c6e1a6419d81b30bda05540b6826d001607c406386970d660b1a07cc287024103de07c81a101ed0b1e0e4860482eb0b940ba42c38202160215fc1bd00071fd400142a18576198214fc2bf054204043c6857082430a7c09042bf8202164a15ec64b03de19a215dc2a505731e0c116c74706a208b2150c24b0d36197418f821f03de0f8214fc72f07d21f3c32e842f06e10486347868d0cae04841b842998cce19bc3c6864c82cb1f940b2842c8517063c02d422d83ca1d5a107c78d02ba16da09fc5bf027e1772090c7c3041d024601a8090820f1b543b98779045a026a072c70701ca1b4a05ec1070241017605e805c817302f405c405d811601720e4c1bf057105d6195817481470a44051409b8d8a1bec36a87090392026a054c0a90e6a078c3aa4261806e03dc22242298dda036438942258e36036437b40e384521b8406e86b0801b025400640e181c21b3c072870081c3038c07086ca8123024400640a784c2089405341a78df6036438e40bb834e06c2059c74f03ca1cda009c0130165000605d8000816702cc07b42698df2037436141e183c21b1a131c6b501ba1ba20c2c1a1036100060c2800084c3089437f411b82360a2a12bc6f301b21c5a12ac1e30ea508fe35686dd01b61a9211ec6ab01ba1b6a117c0fb020211b20f0c0dd0d4102a60f281e10e79008e06180a08043008c01280210d45027604e80a8844700d4111412b825604bc03c40b9817202fc36c40b3818602ca000c143000108a606d80d90d5106e60dc85af0202141a0dcc0fd01f615120b4c13306c20884177816907d60fbc216830107e905a618582ff100505261268269050104f615f87b906e1019e1d783a3037204f40338148801300d400440c182d20c74060422788260f32112c0e101ca1b32111c09100b508763eb867684271e043bd41ff86760a820c3c33b04260d5202cc32f030d001e003839b01ad015602c8055052d07e614f86ea839b075c3d441318bce040428f4129830604b413e4127809e064a090c11b024e04a41ab411582620f3205ac21f016900ce3fc83fa805f08bc15540058b860452001c11506ee0de43e78298800304840028399005e00040018032828f04ac0a341158f2e10f41bc81f9087a0bac1bb8115065a07320fcc43d0fae045431c41cd8c5210cc31141c98f3e0eea0dcc3650479068e0de87f50f8106760e082d483330cdc1c7400980120f420cbc00907f10606004837a824b0024092417f8012095200ec0090039016e004805a82fb032c3d840b5838202d20bbc32d033905961b2840e82bb0c6c406404b854a012a0adc32702fd05561938428828f0c9c0be413b86ca0e7a09cc1e5072904c60e0853281ff06dc0cc40c1865a1b5a053c0e30d910126127828d009101e61938180809b01e40ea8154809707e41124049864a0982023c33b064a13f2015c6ef01ba1aea014c0e90181007e3dd843106dd0036004805b06f604c41ab400b86360e1c3934009801203fc005802b001a))) (q (q (ReplayFast.packedGroup 6 0x22613b83fc80e302240388775040a1db2044c207040208243b840718406082c3b7406b824606aa033c625038219ea028c051024d0196080801280ab1bd406e86be80a708fc0d086f0809f06fc17487ac805b0c9c043835880370cb41268226802f0adc0b24015802a20240098565002600542cc801703b61554297872d0f7610c400987e50b29005e3d4801480270054404801500260f9c3d482a9036a076c033863f0c8218ec3098017082e0a0200bc0b1026a17ca009c01500260f9c3d4838301de076407a83270151005600a858d00e2005c0b6859b0b0a0cb400d84250f0a0b9c1d980c70d6614ba00dc36f0b31005e0298015802e196c34180150d3217b4345824d003605b407286b3005a181200dc65b0366028c2f686990c2206cc390873b085a18141d782de802f0054038809f02da005c35980c700c2006c340867d0fb60dba00dc1d500d6015416e82eb00360b9c05083ab0cb2013c335401b8ca6019400d86bc80d717ac05085e4802f0234044806b002e1094176836f0c05022634083cf0bf102060c683d280e306cc009801e80db0d3c048406b865a1e141b982ed0bf609342094055865a0dcc00b843707121a22027c4dd0ff9006e0e0862a802f1f7c0534015802a192432385050c8618fc32484270fc9005600a801b0d31005600a8637009e10ac341833502d60d9c34982b70632005c1d0404f8fca1a4a00ac015009e02740da807106061fec1e64015809e06d4009806d013e0ed4169833902220054193806b06b5005600a805480db013c009809f036a0c94036406b831601ac3138625079618aa027c505009e01c418c86910d0a1f4c3eb407187da18cc2808630809f013c0098505064e027c036c3b505a60ce4088835b031601ac313862b01960282035c16b04a60162027c04f013e1414035805587da0cfc1df404f809e00541f6806c809f0154009804e80db189c0608608809f0ed41698339064a045c1ad81930a0a06bc027806d03f101ae18e860f05ca068a02ac0c90bde0dac2ff401b8c6a072c038401586360672009c013002a0aa414387a9036a07640ed801b00d616142bb85550aca14bc1e4859680371ea40ed8383076a07c40fd8081003601541c840818526094405e406b80ce18fc31d86130c8202c419a80be80cf019c33e86810112189a033c067049a032c14d83f30f7602bc04d40678c5617ec34383c90cc9005600a80ad002a16642cd8585065a004c06f82950526147403582ab0b1a035429782ed02660ecc0ac806680d70054029c5850b3615942c6830907f615b200bc24d0d150056040823f002a014c036401581e60204009801501c61fcc049878700d60aac17d801701f208d200ac293069a0d0c11f87f3012601b43c3806b055601443df8017002a046c11a40f3810203ca07cc2d3042103ce0d88228815306bc114409d865a0cac33f408d8cfa0cb405440818026031c04e859b0b0a03cc2b282ab0b1a02342c682950526035404040f3813a166c2c280c7037a16340bb816b0aa90276063809d01e619ec345813d0d3103ce00980ef013a014c1c980c70de2070431a862b0142189a04ec09d0d061a2c12680e5818e1a6406dc7f90535028e05180610d7103563df804d00720072054c6530bca17ec1d987c905bd02760098293052a03bc063809d04320354054867d09be19442f1801d060a17e206ac4f10bd6196400e80650c06071435e40a9865a0284272801d079e17ea050c7f906e9027604883510d6d026e40585ee80270f9c009402386a20242009c0230026166c2c2858d011a0a54149859b065a11740ab80df0b32007428e852f076604cc1768067838a10ec20d82ff00cd02362be83cb0b310206407852e8027020401180130135020601182190d81008e011822d01020a5c062835e8047008c12c80df0152028438f874b011a027437e40a986a202842cd85850b321634054832d036a0ddc05bc7ab0ad9028611280238046166c063859901421d2c3b381e30ed61e4c0d0856481430d440548185016d008e01187670142008e1a880b70362008c07b87f30d81028614a81b105961fcc05080f680271fcc0098758817b0c9414a83b5067202f41cb408982d61ed2000c089000102fe0fa8148816f1d440f28738815b16642cd85850b1a0f2c2be40a787ca1962038c6890d02191c31a80cb00e1027e196832f0c4d021e0c8828a80bf0c4c18a835480bb065c1aa402f8eee0acc3be401f803e00bc3b182ab04560abc06f805f00c203b435c86d100ba1bb202fc73b045214742cc858d0b3615b4182852e805f1d84159875f05ea1d9200fc01f0eca1d84159875f0ec60be415782ab005e08c439b822b0eba1b440f1875b01de03c438980ad0e09007e3b080bf003e1a0432386890d320cb412681bd05aa1d8c3ad80d50f5e0abc07980cd0da2021c081805e803f007c31f86490c820cb4126841d0632190a00fc09f0d16166c00f80ff0c6d027e08a862b037a04543c980cb0eb61d8c3c982af01e203cc382809f0da1028e32d80650bd9026e04d86df01b61a9a04dc0dd01b21aba033c13b00cd024609c82550e65022e046808b0d69020610d821705f501d62b3840d05b610dc1bc400b8362002c04083e68017002c17b81b100ea02061d281b280eb002c03a808106760a441478091014e06ca048c7870456) (ReplayFast.packedGroup 6 0x70421c843f07820f5402c81e70222055c0a74005800a15ba01ac5ed0a0217a2019c1c10be1005e03483830066005c01a85230ab6091418c859c806b005c08a82bf0aa500ce0348383002e16842ac80970a41005e00b856b070601a200bc5690aba00cc2af80350ac610943d5821f0fb21f1c0cd80b10866005a019c0330ad100d61b7856880671f342b1402d8e860974033402b8b0202cc2c54029824600f200fc0650019007619d800b0059006606180a4801b0034008c0330071003e0bd811f0211003607d803880130024006816d05f60044004800d0f6e05b40d48019001e10d200cc2fb05a60b5c07580e901de08dc0f5806e80230d4c13e400d801a05b403a87b70306076400c810c801b05b40d487b702da0044006801d00a20cec0ef816100590076004800d02da09f4014807b0426007c0068009042605b40c180df0e8a0114064802a801b0044132816d04fa00a403d8009064e031401a827301120c5404d801d001a077c06f8106806b0d2418b401182da00443b3401f874e011a008c051055d003e0b6801902520432004c0090322056a004c00f031e002419382d9078e0d741c1801e801f00240b68327001e0cec0d487b7062e00440c1803504f2017403e81f10f6605440ef838305e2017a01ac2f50f05004601a8448801f003c1f38009003d003e01d80110482003a01dc243001f0aac05187a8801305b41938217010209f40c180c5007604b4008800904860d4422687b702a2077c00783d681031edc04080ef0ec502060b681a880eb04bc0a3406f84260052034c1b10ec901760b6805080b71ba437381430d8d015e085879c80a7014c2a68057076e14e202bc54b086e0e143f2854680a70e0c0dc8053033201fa029c0530a8206e41ce853f0a72015c2a481130646150a02bc1b90a721f8c0ec853b0a8604dc29e80530a820fec06083f280a70e0c21181b8809b013404f8262805b0c9c016404d80a61f7201fc33b013900ce07e858d0b3200fc2c280330ad900fe2cc8045007e166c2c681c700ea019c02b8565049e0cec0aa804c807f00fc03f8057039a159202bc1950362011406f819501a6163406681cf0e2a0e0c2cd404d8a8a02f42aa403f807e166c17680450b32163405b8662807f01140e1859906c20e0c2aa8595007e0adc18c856d0a3a04cc037857704ce16342038584808b011c06a8045054a15dc054859b0b1a1f342cc404581aa01142aa83e70b3607042cc832f0676013412781ff02aa02ac2a2831d03121e2c1b6404d8aaa0f9c2cd81c10b32163403a8066808b0f9c2cd85650b3204542aa403f8222044c1da8596807300e402340178ac215440b581b70b1201142c58583077a00fc19b838306fa0e3c00b40458b1201142b0404983821542022c1150aa10106197808080730404020402d805a015c01c4043820201fa020c519007e146c1b784250f0a0edc284403f870600fc285804100921442020c5130a32101c18c8516807f143c01f851104ce1434289872f0f9e10bc1b88518807f011c28782890a32145c042850a800f001c056403b800e0262016c007005900e6003805c806f001c043401d800e0072006c007001900d600381248023001c02d400f84e6028a003c0a1007e0104021803b008a001c007801101a201a40538039006a00dc00a84e50f9a135402682a50faa03dc06d873080d3035c05084f4807700ec01f800f00d208fa06dc4ed093212ea06bc3e701ae028405440d7845e00ea053c03b020213c2050c101007711940508469007611843e3843708a60cf422c403b807607c2050c2cd08c2029c22b80d707ce0aa406d845908aa20440ed80a10645036e06b80ef0f51035e22287ed006a00dc06b40a78022003c01a8037014e111406880d787060382053c011001e037c14282a701ae029a023c5b30bb2011c2e685d506320adc2d380db0b6a13ec12685ce81b7036c2ed8383066e102c2d585150bb217542d385bb05be09243f2404781b6176c1c185cf07ce099415182210baa1ea40da85150fca05740be842d00ce16d42018325051a011c0eb80f50b660b3c2d582c50bad036e2ea80db084a1e141db85b281b71f942ec40d5802a1452065c02700fd032604a87fe817f002c1e3406780ce1782054c2a70029019e2be86750cf2019c21687e480cf019c2fa815902660ebc3fe864e80cf02fc2be8673015219ec33c801b0f9a0dbc338865f084a1f643c281730b92012c033821c815302a431e867902da0c9c10a87a7066e031c0a5824701b619ca054c679019219ec31283830cea149c05485f4819319e408a862481530cdc1c785c9015219ca060c7bb082902fe013857c817b0c741b684250f0a074a059c33b064a093c18b407f8a5a0d2c03f8537057e14d203fc07f053a2012057c7dd00c208a200bc0170a5502b619d817f02a9005e2c485730b06158400b858680ff14d4295834b0a621494106852c80c7018c03f40a983760f3204dc28f0135029e01a82608137026c0c340998132085c0c040a3855a076415540a1829a114204fc14503c102760058358804f06cc013876480a31e240d2402785ee0142012c027004a1ca2028c09f013a014404e80b30f2a024204fc1b30fb901460288392813b06cc114400180021c4204dc31106260a0a000c6ff0d9a1c3c000870c811b0acc37a80d90e31)) (q (ReplayFast.packedGroup 4 0x34008800101de06843b14011836202ba000c23f001a00441148001101206c2008c027045202540d8816d0d660042000c2290002002c0498257011a009c1148017036200040b680bb036a1cfc1128027064e09e40f881590bd600d4098400180260004049825700320d44046401982421c8a000c013004e08a400b81b102da02ec0a0832701be1fcc03c81050126069c00080f1005e0d0c00c400180b603640004017804e08a40d883a90009004609581628007003400b80030b22000c00885a10a42006c03f82ed038a0b8c21d83a307ee04442ac804f0055006e001801b02da1acc0638559000600442d080b50add00ae1da859e8037000c2908053002216842ac8041031a059c1db807f03aa00e2008c0030fd6202400b40038036004401585830092000a00dc01100360dbc2128785076e154a015c00d0056004401981c1065e0dbc2128785076601cc3cc807f0b1e012c2ba40338aa600ae008800307121f340e084370a9e1f1c21985568023003400b88090ae2164c1b784250fb2005c008816d07f61e3401540118022005c40480530a460c74390859d08560ee402b4005800a2024065816d0086181400a80b30bde17ec12d8066800b0014032807e800b032c1428607006605b405986030bfa17dc080800480770c9c00780be8073) (ReplayFast.packedGroup 3 0xc013801100020034067816d064e001400481a1003e001c00e803f001603d4007816100ed001617b801300da0014008816d0026005c19381a50016000400680cf000e099405f817b002a00643de87bf0232039c3f981fd0172022c02a802104d2098c11e802f006201aa00cc327017e05ec0008011019e001c005816d016600ec1608433059207dc13d81e9006e03dc05c80250106018c047802d00e209a411e8031005100560088001019e001c0b6832701da09e40a981f1007500160098011001a000400a80ed02a60014030804c802b003417a8015005e004c011401780260d1417b80908027))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11959 : (runProg 6 (evenMask 217) (s11959,get4 s11959 0) p11959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h47 h64 h74 h78 h91 h96 h109 h112 h118 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u114 := (R u120 (R u118 (R u117 Z2780 117) 118) 120)
  have u126 := (R u120 (R u118 (R u117 Z2781 117) 118) 120)
  have u102 := (R u120 (R u118 (R u117 Z2782 117) 118) 120)
  have u86 := (R u120 (R u118 (R u117 Z2783 117) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u110 := (R (R (R (R (R Z2398 u78 78) u102 102) u109 109) u112 112) u126 126)
  have good : Claims4 f s11959 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u4 Z1831 4),Z3786,(R Z5293 u112 112)⟩,⟨Z332,Z2237,(R (R Z4158 u86 86) u109 109),(R (R Z5800 u112 112) u126 126)⟩,⟨(R u32 (R u16 Z774 16) 32),(R u57 Z2917 57),Z4706,(R Z7187 u64 64)⟩,⟨(R Z1338 u74 74),(R (R Z3263 u119 119) u125 125),(R Z4867 u78 78),(R (R Z7847 u47 47) u64 64)⟩⟩,⟨⟨(R u4 (R u1 Z36 1) 4),(R u53 Z1885 53),Z3866,(R Z5459 u91 91)⟩,⟨(R u65 Z424 65),(R Z2321 u47 47),Z4250,(R (R Z6727 u46 46) u110 110)⟩,⟨(R u4 Z976 4),(R u57 Z2955 57),(R (R (R Z4766 u78 78) u86 86) u126 126),Z7490⟩,⟨Z1476,Z3469,(R (R Z4903 u78 78) u126 126),Z1476⟩⟩,⟨⟨(R u68 Z161 68),(R u120 Z2062 120),Z3907,(R (R Z5559 u109 109) u112 112)⟩,⟨(R u68 Z580 68),Z2613,(R (R Z4362 u91 91) u126 126),(R (R (R Z6878 u46 46) u47 47) u110 110)⟩,⟨Z1129,(R u121 Z3039 121),(R Z4790 u78 78),(R Z7666 u64 64)⟩,⟨(R u32 Z1560 32),Z3575,Z5002,(R u32 Z1560 32)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z2185 u74 74) u110 110),(R Z4032 u78 78),(R Z5715 u126 126)⟩,⟨(R u16 Z706 16),(R u53 Z2735 53),(R Z4598 u114 114),(R (R Z7067 u64 64) u74 74)⟩,⟨(R u120 Z1218 120),(R u57 (R u53 Z3110 53) 57),(R Z4817 u78 78),(R (R (R Z7759 u30 30) u46 46) u110 110)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z3712,(R (R Z5150 u86 86) u112 112),(R u32 (R u16 Z1612 16) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u4 Z1837 4),Z3801,(R (R Z5320 u91 91) u112 112)⟩,⟨(R u4 Z340 4),Z2243,(R Z4186 u86 86),(R (R (R Z5821 u109 109) u112 112) u126 126)⟩,⟨(R (R Z859 u85 85) u113 113),(R u57 Z2922 57),(R (R Z4736 u78 78) u91 91),(R (R (R Z7289 u46 46) u64 64) u110 110)⟩,⟨Z1364,Z3339,(R (R Z4874 u78 78) u126 126),Z1364⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z1949 u46 46) u54 54),Z3875,(R (R Z5479 u91 91) u126 126)⟩,⟨Z462,Z2447,Z4294,(R (R Z6747 u64 64) u74 74)⟩,⟨(R u68 Z1006 68),(R u121 Z2982 121),(R Z4773 u78 78),(R (R Z7542 u46 46) u110 110)⟩,⟨(R (R Z1498 u85 85) u125 125),Z3503,Z4927,(R (R Z1498 u85 85) u125 125)⟩⟩,⟨⟨(R u68 Z165 68),(R u57 Z2086 57),(R Z3984 u78 78),(R Z5571 u112 112)⟩,⟨Z603,(R (R Z2660 u113 113) u119 119),(R Z4398 u114 114),(R (R Z6913 u46 46) u110 110)⟩,⟨Z1153,(R u124 Z3088 124),(R Z4794 u78 78),(R (R (R Z7684 u46 46) u64 64) u110 110)⟩,⟨Z1564,Z3591,(R Z5014 u112 112),Z1564⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z2210 u47 47),(R Z4048 u78 78),(R (R Z5732 u112 112) u114 114)⟩,⟨Z743,(R u53 Z2819 53),(R Z4630 u109 109),(R (R (R Z7114 u46 46) u74 74) u110 110)⟩,⟨(R u57 Z1242 57),(R (R (R Z3179 u46 46) u54 54) u64 64),(R (R Z4824 u78 78) u126 126),(R (R (R Z7793 u46 46) u64 64) u110 110)⟩,⟨(R u65 Z1689 65),Z3733,(R (R Z5173 u86 86) u112 112),(R u65 Z1689 65)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u68 Z1853 68),Z3823,(R Z5402 u112 112)⟩,⟨(R u68 Z366 68),(R u124 Z2278 124),(R Z4206 u102 102),(R (R Z5838 u112 112) u114 114)⟩,⟨Z917,(R u121 Z2930 121),(R Z4742 u78 78),(R (R Z7349 u46 46) u110 110)⟩,⟨(R u124 Z1436 124),Z3357,(R (R (R Z4881 u78 78) u109 109) u126 126),(R u124 Z1436 124)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),Z2012,Z3879,(R (R (R Z5488 u91 91) u112 112) u114 114)⟩,⟨(R Z540 u91 91),(R (R Z2451 u109 109) u112 112),(R (R Z4322 u91 91) u102 102),(R Z6778 u64 64)⟩,⟨(R u68 Z1015 68),(R u57 Z3013 57),(R (R Z4778 u78 78) u114 114),(R (R (R Z7593 u30 30) u46 46) u110 110)⟩,⟨(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126),Z3534,(R (R Z4958 u91 91) u109 109),(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126)⟩⟩,⟨⟨(R u68 Z169 68),(R u121 Z2117 121),(R (R Z3992 u78 78) u91 91),(R (R Z5673 u102 102) u112 112)⟩,⟨(R (R Z647 u78 78) u109 109),(R (R Z2691 u56 56) u60 60),(R Z4510 u102 102),(R (R (R Z6997 u30 30) u46 46) u110 110)⟩,⟨(R (R Z1178 u85 85) u119 119),(R u124 Z3097 124),(R (R Z4804 u78 78) u91 91),(R (R Z7694 u30 30) u47 47)⟩,⟨Z1571,Z3596,(R (R Z5030 u109 109) u114 114),Z1571⟩⟩,⟨⟨Z302,Z2220,(R Z4122 u86 86),(R Z5754 u112 112)⟩,⟨Z750,(R u120 (R u118 Z2897 118) 120),(R (R Z4668 u112 112) u126 126),(R (R (R Z7141 u46 46) u74 74) u110 110)⟩,⟨(R u121 Z1271 121),(R (R (R Z3183 u30 30) u46 46) u54 54),(R (R Z4848 u78 78) u102 102),Z7810⟩,⟨(R Z1762 u114 114),Z3739,(R (R Z5220 u91 91) u126 126),(R Z1762 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u68 Z1863 68),Z3837,(R (R (R Z5447 u91 91) u102 102) u112 112)⟩,⟨(R u68 Z379 68),(R (R Z2316 u46 46) u47 47),(R Z4228 u112 112),(R (R Z5852 u112 112) u126 126)⟩,⟨Z956,(R u57 Z2951 57),(R (R Z4749 u78 78) u126 126),(R (R Z7388 u46 46) u110 110)⟩,⟨(R Z1470 u30 30),Z3385,(R (R (R Z4887 u78 78) u112 112) u126 126),(R Z1470 u30 30)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z2029 u101 101) u119 119),Z3883,(R (R Z5501 u91 91) u126 126)⟩,⟨(R u16 (R u4 Z551 4) 16),(R u57 (R u53 Z2518 53) 57),(R (R Z4338 u91 91) u109 109),(R (R (R Z6844 u30 30) u46 46) u110 110)⟩,⟨Z1082,(R u124 (R u121 Z3027 121) 124),(R (R Z4784 u78 78) u91 91),(R (R Z7649 u30 30) u47 47)⟩,⟨(R u32 Z1555 32),Z3566,(R (R Z4994 u102 102) u109 109),(R u32 Z1555 32)⟩⟩,⟨⟨(R u68 Z173 68),Z2136,(R (R Z4020 u78 78) u109 109),(R (R (R Z5691 u102 102) u112 112) u126 126)⟩,⟨(R u16 Z653 16),(R u124 (R u120 Z2710 120) 124),(R Z4546 u126 126),(R Z7048 u74 74)⟩,⟨(R u32 Z1184 32),(R u124 Z3101 124),(R (R (R Z4811 u78 78) u91 91) u126 126),(R (R Z7731 u47 47) u64 64)⟩,⟨Z1595,Z3671,(R (R Z5040 u112 112) u126 126),Z1595⟩⟩,⟨⟨Z327,Z2226,(R (R Z4142 u86 86) u102 102),(R (R Z5772 u112 112) u126 126)⟩,⟨(R Z756 u80 80),(R u120 Z2905 120),(R (R Z4686 u114 114) u126 126),(R (R (R Z7168 u46 46) u74 74) u110 110)⟩,⟨Z1315,(R (R Z3235 u47 47) u64 64),(R (R Z4857 u78 78) u126 126),(R (R (R Z7839 u46 46) u64 64) u110 110)⟩,⟨Z1808,Z3762,(R Z5278 u112 112),Z1808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u4 Z1833 4),Z3789,(R (R Z5296 u112 112) u126 126)⟩,⟨Z334,Z2238,(R (R Z4166 u86 86) u114 114),(R Z5801 u112 112)⟩,⟨(R u16 Z780 16),(R u57 Z2918 57),(R Z4730 u126 126),(R Z7237 u64 64)⟩,⟨(R Z1339 u74 74),(R u124 (R u120 Z3295 120) 124),(R (R Z4868 u78 78) u109 109),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u110 110)⟩⟩,⟨⟨(R u4 (R u1 Z37 1) 4),Z1931,Z3868,(R (R Z5462 u91 91) u126 126)⟩,⟨(R u65 Z427 65),Z2444,(R Z4254 u91 91),(R Z6734 u74 74)⟩,⟨(R u4 Z989 4),(R u57 Z2956 57),(R (R Z4767 u78 78) u86 86),(R Z7511 u64 64)⟩,⟨Z1479,Z3470,(R Z4911 u86 86),Z1479⟩⟩,⟨⟨(R u68 Z162 68),(R u120 Z2066 120),(R Z3974 u78 78),(R (R Z5566 u112 112) u114 114)⟩,⟨(R u68 Z581 68),Z2623,(R Z4366 u91 91),(R (R Z6879 u46 46) u110 110)⟩,⟨Z1135,(R u124 Z3084 124),(R (R Z4791 u78 78) u109 109),(R (R Z7674 u46 46) u110 110)⟩,⟨(R u32 Z1561 32),Z3577,(R Z5005 u112 112),(R u32 Z1561 32)⟩⟩,⟨⟨(R u65 Z212 65),(R Z2186 u74 74),(R (R Z4042 u78 78) u126 126),(R Z5718 u112 112)⟩,⟨(R u16 Z707 16),(R (R u53 Z2736 53) u54 54),(R Z4614 u126 126),(R Z7084 u74 74)⟩,⟨(R (R Z1229 u86 86) u96 96),(R u57 (R u53 Z3116 53) 57),(R (R Z4818 u78 78) u109 109),(R (R (R (R Z7763 u30 30) u46 46) u47 47) u110 110)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z3713,(R (R Z5158 u86 86) u112 112),(R u32 (R u16 Z1614 16) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u4 Z1838 4),Z3803,(R Z5365 u109 109)⟩,⟨(R u16 (R u4 Z345 4) 16),(R Z2267 u60 60),Z4190,(R (R Z5822 u109 109) u112 112)⟩,⟨Z882,(R u57 Z2926 57),(R (R Z4739 u78 78) u102 102),(R (R Z7291 u47 47) u64 64)⟩,⟨Z1394,Z3341,(R Z4875 u78 78),Z1394⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),Z1977,Z3876,(R (R (R Z5481 u91 91) u109 109) u112 112)⟩,⟨Z493,(R (R Z2448 u109 109) u112 112),(R Z4306 u126 126),(R (R Z6760 u46 46) u110 110)⟩,⟨(R u68 Z1008 68),(R u57 Z3010 57),(R Z4775 u78 78),(R Z7577 u64 64)⟩,⟨(R (R Z1499 u85 85) u125 125),Z3527,(R Z4930 u112 112),(R (R Z1499 u85 85) u125 125)⟩⟩,⟨⟨(R u68 Z166 68),(R u57 Z2089 57),(R Z3986 u78 78),(R (R Z5656 u102 102) u112 112)⟩,⟨Z609,(R (R Z2661 u113 113) u119 119),(R Z4414 u126 126),(R Z6916 u64 64)⟩,⟨Z1155,(R u124 Z3092 124),(R (R Z4797 u78 78) u126 126),(R (R Z7686 u47 47) u64 64)⟩,⟨Z1566,Z3593,(R Z5019 u126 126),Z1566⟩⟩,⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),Z2216,(R Z4094 u112 112),(R (R Z5736 u112 112) u126 126)⟩,⟨Z745,(R u53 Z2820 53),(R (R Z4642 u109 109) u126 126),(R (R Z7128 u30 30) u74 74)⟩,⟨(R u57 Z1248 57),(R (R (R Z3180 u30 30) u54 54) u64 64),(R Z4825 u78 78),(R (R Z7795 u47 47) u64 64)⟩,⟨(R u65 Z1700 65),Z3735,(R (R (R Z5176 u86 86) u112 112) u126 126),(R u65 Z1700 65)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u68 Z1854 68),Z3830,(R (R Z5424 u91 91) u112 112)⟩,⟨(R u68 Z367 68),(R u124 Z2282 124),Z4214,(R (R Z5842 u112 112) u114 114)⟩,⟨Z935,(R u121 Z2933 121),(R (R Z4743 u78 78) u109 109),(R (R (R Z7358 u30 30) u46 46) u110 110)⟩,⟨(R (R Z1441 u91 91) u96 96),Z3373,(R (R Z4882 u78 78) u109 109),(R (R Z1441 u91 91) u96 96)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z2024 u101 101) u119 119),Z3880,(R (R Z5489 u91 91) u112 112)⟩,⟨(R Z543 u91 91),(R u16 Z2472 16),(R Z4326 u91 91),(R Z6796 u30 30)⟩,⟨(R u53 Z1027 53),(R u57 Z3014 57),(R Z4779 u78 78),(R (R Z7639 u46 46) u110 110)⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126),Z3538,(R (R Z4959 u91 91) u112 112),(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126)⟩⟩,⟨⟨(R u68 Z170 68),(R u121 Z2123 121),(R (R Z4004 u78 78) u102 102),(R (R (R Z5680 u102 102) u109 109) u112 112)⟩,⟨(R (R Z648 u78 78) u109 109),(R u124 (R u120 Z2697 120) 124),(R Z4522 u109 109),(R (R (R Z7031 u46 46) u47 47) u110 110)⟩,⟨(R (R Z1179 u85 85) u119 119),(R u124 Z3098 124),(R (R (R Z4805 u78 78) u91 91) u109 109),(R (R Z7701 u46 46) u110 110)⟩,⟨Z1572,Z3614,(R (R Z5034 u109 109) u126 126),Z1572⟩⟩,⟨⟨Z303,Z2221,(R Z4126 u86 86),(R (R Z5761 u109 109) u112 112)⟩,⟨Z751,(R u120 (R u118 Z2898 118) 120),(R Z4670 u112 112),(R (R (R Z7159 u46 46) u74 74) u110 110)⟩,⟨(R u121 Z1279 121),(R (R Z3232 u47 47) u64 64),(R Z4850 u78 78),(R (R (R Z7829 u46 46) u64 64) u110 110)⟩,⟨(R (R Z1764 u102 102) u114 114),Z3741,(R Z5228 u112 112),(R (R Z1764 u102 102) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u68 Z1864 68),Z3841,(R (R (R Z5452 u91 91) u102 102) u126 126)⟩,⟨(R u1 Z389 1),(R (R Z2318 u46 46) u47 47),(R Z4230 u114 114),(R (R Z5862 u114 114) u126 126)⟩,⟨(R Z964 u91 91),(R u57 Z2952 57),(R Z4750 u78 78),(R (R (R Z7392 u46 46) u47 47) u110 110)⟩,⟨(R Z1471 u30 30),Z3413,(R (R Z4888 u78 78) u112 112),(R Z1471 u30 30)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z2030,Z3884,(R Z5535 u112 112)⟩,⟨(R u4 Z554 4),Z2576,(R (R Z4344 u91 91) u112 112),(R (R Z6847 u30 30) u64 64)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u124 (R u121 Z3028 121) 124),(R Z4785 u78 78),(R (R Z7656 u46 46) u110 110)⟩,⟨(R u32 Z1556 32),Z3568,(R (R Z4995 u102 102) u112 112),(R u32 Z1556 32)⟩⟩,⟨⟨(R u68 Z174 68),Z2145,(R (R Z4022 u78 78) u112 112),(R (R Z5692 u102 102) u112 112)⟩,⟨(R u16 Z654 16),(R u53 Z2728 53),(R Z4566 u114 114),(R (R (R Z7049 u46 46) u74 74) u110 110)⟩,⟨(R u32 Z1193 32),(R u124 Z3102 124),(R (R Z4812 u78 78) u91 91),(R (R (R Z7737 u30 30) u46 46) u110 110)⟩,⟨Z1599,Z3675,(R Z5041 u112 112),Z1599⟩⟩,⟨⟨Z328,Z2230,(R Z4146 u86 86),(R Z5773 u112 112)⟩,⟨(R u32 (R u16 Z761 16) 32),(R u120 (R Z2910 u119 119) 120),(R Z4690 u114 114),(R (R (R (R Z7169 u46 46) u64 64) u74 74) u110 110)⟩,⟨Z1325,(R Z3237 u47 47),(R (R Z4860 u78 78) u109 109),(R (R Z7841 u47 47) u64 64)⟩,⟨Z1813,Z3763,(R (R Z5285 u109 109) u112 112),Z1813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u4 Z1834 4),Z3792,(R Z5297 u112 112)⟩,⟨(R u4 Z335 4),Z2240,(R Z4170 u86 86),(R (R (R Z5817 u109 109) u112 112) u114 114)⟩,⟨(R u65 Z840 65),(R u57 Z2920 57),(R Z4734 u78 78),(R (R (R Z7253 u30 30) u46 46) u110 110)⟩,⟨Z1349,Z3331,(R (R Z4869 u78 78) u112 112),Z1349⟩⟩,⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z1945 u46 46) u54 54),Z3873,(R (R Z5466 u91 91) u112 112)⟩,⟨(R u65 Z428 65),Z2445,(R Z4266 u102 102),(R (R (R Z6744 u46 46) u74 74) u110 110)⟩,⟨(R u68 Z999 68),(R u124 (R u121 Z2975 121) 124),(R (R Z4769 u78 78) u91 91),Z7514⟩,⟨(R (R Z1495 u85 85) u125 125),Z3471,(R (R Z4913 u86 86) u109 109),(R (R Z1495 u85 85) u125 125)⟩⟩,⟨⟨(R u68 Z163 68),(R (R Z2078 u102 102) u112 112),(R Z3976 u78 78),(R Z5567 u112 112)⟩,⟨(R u68 Z592 68),Z2635,(R Z4374 u102 102),(R (R (R Z6880 u46 46) u64 64) u110 110)⟩,⟨Z1137,(R u124 Z3085 124),(R (R Z4792 u78 78) u112 112),(R (R Z7678 u46 46) u110 110)⟩,⟨(R u32 Z1562 32),Z3579,(R Z5010 u126 126),(R u32 Z1562 32)⟩⟩,⟨⟨Z248,Z2189,(R (R Z4044 u78 78) u126 126),(R (R Z5725 u109 109) u112 112)⟩,⟨(R u16 Z710 16),(R u53 Z2817 53),(R (R Z4624 u109 109) u112 112),(R (R Z7085 u30 30) u74 74)⟩,⟨Z1235,(R u57 (R u53 Z3122 53) 57),(R (R Z4819 u78 78) u112 112),(R (R (R (R Z7765 u30 30) u46 46) u64 64) u110 110)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z3719,(R (R (R Z5165 u86 86) u109 109) u112 112),(R u32 (R u16 Z1623 16) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u68 Z1848 68),Z3806,(R Z5375 u112 112)⟩,⟨(R u16 (R u4 Z351 4) 16),(R u124 Z2271 124),(R Z4194 u91 91),(R (R Z5827 u109 109) u114 114)⟩,⟨(R (R Z913 u86 86) u114 114),(R u57 Z2928 57),(R Z4740 u78 78),(R (R Z7328 u46 46) u110 110)⟩,⟨(R u32 Z1395 32),Z3353,(R (R (R Z4876 u78 78) u109 109) u112 112),(R u32 Z1395 32)⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),Z1984,Z3877,(R (R Z5483 u91 91) u109 109)⟩,⟨Z514,(R (R Z2449 u109 109) u112 112),Z4310,(R (R Z6775 u46 46) u110 110)⟩,⟨(R u68 Z1010 68),(R u57 Z3011 57),(R (R Z4776 u78 78) u109 109),Z7580⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),Z3530,(R Z4944 u109 109),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩⟩,⟨⟨(R u68 Z167 68),(R u57 Z2095 57),(R Z3988 u78 78),(R Z5662 u102 102)⟩,⟨Z615,(R (R Z2665 u113 113) u119 119),(R (R Z4490 u102 102) u114 114),(R (R Z6928 u46 46) u110 110)⟩,⟨Z1163,(R u124 Z3095 124),(R Z4798 u78 78),(R Z7687 u64 64)⟩,⟨Z1568,Z3594,(R Z5022 u112 112),Z1568⟩⟩,⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),Z2217,(R Z4096 u112 112),(R Z5737 u112 112)⟩,⟨Z746,(R u53 Z2821 53),(R Z4656 u112 112),(R (R (R (R Z7133 u30 30) u46 46) u74 74) u110 110)⟩,⟨(R u121 Z1268 121),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z4842 u78 78) u102 102) u112 112),Z7803⟩,⟨(R (R Z1706 u101 101) u113 113),Z3737,(R (R Z5177 u86 86) u112 112),(R (R Z1706 u101 101) u113 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u68 Z1859 68),Z3833,(R (R Z5443 u91 91) u102 102)⟩,⟨(R u68 Z372 68),(R u124 Z2284 124),Z4218,(R (R Z5845 u112 112) u126 126)⟩,⟨Z938,(R u121 Z2937 121),(R (R Z4744 u78 78) u112 112),(R (R Z7361 u30 30) u64 64)⟩,⟨Z1447,Z3382,(R (R (R Z4883 u78 78) u112 112) u114 114),Z1447⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z2026 u101 101) u119 119),Z3881,(R (R (R Z5492 u91 91) u112 112) u126 126)⟩,⟨(R Z544 u91 91),(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z4330 u91 91),(R (R Z6825 u46 46) u110 110)⟩,⟨(R u53 Z1032 53),(R u57 Z3015 57),(R (R Z4782 u78 78) u126 126),(R Z7640 u47 47)⟩,⟨Z1553,Z3540,(R Z4972 u112 112),Z1553⟩⟩,⟨⟨(R u68 Z171 68),(R u121 Z2125 121),(R Z4008 u78 78),(R (R (R Z5685 u102 102) u109 109) u126 126)⟩,⟨(R (R Z649 u78 78) u109 109),(R u120 Z2698 120),(R Z4528 u112 112),(R (R (R Z7033 u46 46) u64 64) u110 110)⟩,⟨(R (R Z1181 u85 85) u119 119),(R u124 Z3099 124),(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z7702 u47 47)⟩,⟨Z1593,Z3619,(R (R Z5036 u112 112) u114 114),Z1593⟩⟩,⟨⟨Z310,Z2222,(R (R Z4130 u86 86) u91 91),(R (R Z5768 u112 112) u114 114)⟩,⟨(R Z752 u80 80),(R u120 (R u118 Z2899 118) 120),(R Z4672 u112 112),(R (R (R Z7163 u46 46) u74 74) u110 110)⟩,⟨Z1288,(R Z3233 u64 64),(R (R Z4851 u78 78) u109 109),Z7835⟩,⟨Z1782,Z3756,(R Z5270 u112 112),Z1782⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u53 Z1874 53),Z3854,(R Z5454 u91 91)⟩,⟨(R u1 Z392 1),(R (R Z2319 u46 46) u47 47),Z4234,Z5981⟩,⟨(R Z967 u91 91),(R u57 Z2953 57),(R (R (R Z4761 u78 78) u86 86) u112 112),(R (R (R Z7394 u46 46) u64 64) u110 110)⟩,⟨Z1473,Z3425,(R (R Z4893 u78 78) u114 114),Z1473⟩⟩,⟨⟨(R u4 Z158 4),Z2032,Z3885,(R Z5544 u112 112)⟩,⟨(R u16 (R u4 Z557 4) 16),(R Z2582 u54 54),(R (R Z4346 u91 91) u114 114),(R (R Z6852 u46 46) u110 110)⟩,⟨(R (R Z1100 u30 30) u54 54),(R u121 Z3036 121),(R (R Z4787 u78 78) u102 102),(R Z7657 u47 47)⟩,⟨(R u32 Z1557 32),Z3570,(R Z4997 u102 102),(R u32 Z1557 32)⟩⟩,⟨⟨(R u1 Z176 1),Z2151,(R (R Z4024 u78 78) u112 112),(R (R Z5707 u102 102) u126 126)⟩,⟨(R u16 Z663 16),(R u53 Z2729 53),(R Z4582 u126 126),(R (R (R Z7064 u46 46) u74 74) u110 110)⟩,⟨(R u32 Z1196 32),(R u124 Z3103 124),(R (R Z4814 u78 78) u102 102),(R (R (R Z7750 u30 30) u46 46) u110 110)⟩,⟨(R (R Z1600 u91 91) u96 96),Z3691,(R (R Z5045 u114 114) u126 126),(R (R Z1600 u91 91) u96 96)⟩⟩,⟨⟨Z329,Z2232,(R Z4150 u86 86),(R (R Z5789 u109 109) u112 112)⟩,⟨(R u32 (R u16 Z768 16) 32),(R u57 Z2914 57),(R Z4692 u114 114),(R (R (R Z7171 u47 47) u64 64) u74 74)⟩,⟨Z1336,(R (R Z3258 u119 119) u125 125),(R (R Z4861 u78 78) u112 112),(R (R (R Z7843 u46 46) u47 47) u110 110)⟩,⟨Z1814,Z3778,(R (R Z5290 u109 109) u126 126),Z1814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u4 Z1836 4),Z3799,(R Z5312 u126 126)⟩,⟨(R u16 (R u4 Z339 4) 16),Z2242,(R (R Z4182 u86 86) u126 126),(R (R Z5818 u109 109) u112 112)⟩,⟨(R u65 Z851 65),(R u57 Z2921 57),(R Z4735 u78 78),(R (R (R Z7287 u46 46) u47 47) u110 110)⟩,⟨Z1363,Z3337,(R (R Z4870 u78 78) u114 114),Z1363⟩⟩,⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z1948 u46 46) u54 54),Z3874,(R (R Z5474 u91 91) u112 112)⟩,⟨Z459,Z2446,(R Z4290 u114 114),(R (R Z6745 u47 47) u74 74)⟩,⟨(R u68 Z1004 68),(R u124 (R u121 Z2976 121) 124),(R Z4770 u78 78),Z7515⟩,⟨(R (R Z1497 u85 85) u125 125),Z3501,(R (R Z4914 u86 86) u112 112),(R (R Z1497 u85 85) u125 125)⟩⟩,⟨⟨(R u68 Z164 68),Z2083,(R Z3982 u78 78),(R (R Z5570 u112 112) u126 126)⟩,⟨Z599,Z2639,(R Z4390 u109 109),(R (R (R Z6897 u46 46) u74 74) u110 110)⟩,⟨Z1151,(R u124 Z3086 124),(R (R Z4793 u78 78) u114 114),(R (R (R Z7682 u46 46) u47 47) u110 110)⟩,⟨(R u32 Z1563 32),Z3589,(R Z5013 u109 109),(R u32 Z1563 32)⟩⟩,⟨⟨Z250,Z2198,(R Z4046 u78 78),(R Z5731 u109 109)⟩,⟨Z742,(R u53 Z2818 53),(R (R Z4626 u109 109) u114 114),(R (R (R Z7103 u46 46) u74 74) u110 110)⟩,⟨(R u57 Z1239 57),(R u57 (R u53 Z3123 53) 57),(R Z4821 u78 78),(R (R (R Z7767 u30 30) u47 47) u64 64)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z3729,(R (R (R Z5172 u86 86) u112 112) u114 114),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u68 Z1851 68),Z3809,(R Z5398 u112 112)⟩,⟨(R u68 Z361 68),(R u124 Z2276 124),Z4198,(R (R Z5837 u109 109) u126 126)⟩,⟨(R (R Z916 u86 86) u114 114),(R u57 Z2929 57),(R Z4741 u78 78),(R (R Z7339 u46 46) u110 110)⟩,⟨(R u124 Z1435 124),Z3355,(R (R Z4878 u78 78) u109 109),(R u124 Z1435 124)⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),Z2008,Z3878,(R (R (R Z5486 u91 91) u109 109) u126 126)⟩,⟨Z515,(R (R Z2450 u109 109) u112 112),(R Z4314 u91 91),(R Z6776 u47 47)⟩,⟨(R u68 Z1013 68),(R u57 Z3012 57),(R (R Z4777 u78 78) u112 112),Z7586⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),Z3531,(R Z4945 u112 112),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩⟩,⟨⟨(R u68 Z168 68),(R u121 Z2112 121),(R (R Z3990 u78 78) u91 91),(R (R Z5665 u102 102) u112 112)⟩,⟨Z639,Z2666,(R (R Z4506 u102 102) u126 126),(R Z6931 u64 64)⟩,⟨(R (R Z1177 u85 85) u119 119),(R u124 Z3096 124),(R (R Z4802 u78 78) u91 91),(R (R (R Z7693 u30 30) u46 46) u110 110)⟩,⟨Z1569,Z3595,(R (R Z5029 u109 109) u112 112),Z1569⟩⟩,⟨⟨Z301,Z2219,(R Z4114 u126 126),(R Z5752 u126 126)⟩,⟨Z747,(R u53 Z2822 53),(R (R Z4666 u112 112) u126 126),(R (R (R Z7136 u30 30) u64 64) u74 74)⟩,⟨(R u121 Z1270 121),(R (R (R (R Z3182 u30 30) u46 46) u54 54) u64 64),(R (R (R Z4847 u78 78) u102 102) u126 126),Z7806⟩,⟨Z1729,Z3738,(R (R Z5215 u91 91) u112 112),Z1729⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u68 Z1862 68),Z3835,(R (R (R Z5446 u91 91) u102 102) u109 109)⟩,⟨(R u68 Z373 68),(R Z2290 u112 112),(R Z4226 u112 112),(R Z5846 u112 112)⟩,⟨Z950,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R Z4745 u78 78) u114 114),(R (R Z7384 u46 46) u110 110)⟩,⟨(R Z1469 u30 30),Z3384,(R (R Z4884 u78 78) u112 112),(R Z1469 u30 30)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z2027 u101 101) u119 119),Z3882,(R (R Z5493 u91 91) u112 112)⟩,⟨(R u4 Z548 4),(R u57 (R u53 Z2512 53) 57),(R Z4334 u91 91),(R Z6839 u30 30)⟩,⟨(R u53 Z1038 53),(R u124 (R u121 Z3026 121) 124),(R Z4783 u78 78),(R (R (R Z7648 u30 30) u46 46) u110 110)⟩,⟨(R u32 Z1554 32),Z3543,(R Z4991 u102 102),(R u32 Z1554 32)⟩⟩,⟨⟨(R u68 Z172 68),(R Z2131 u109 109),(R Z4016 u78 78),(R (R Z5686 u102 102) u109 109)⟩,⟨(R (R Z650 u78 78) u109 109),(R u124 (R u120 Z2709 120) 124),(R Z4530 u114 114),(R (R Z7035 u47 47) u64 64)⟩,⟨Z1182,(R u124 Z3100 124),(R (R Z4808 u78 78) u91 91),(R (R (R Z7727 u46 46) u47 47) u110 110)⟩,⟨Z1594,Z3620,(R Z5037 u112 112),Z1594⟩⟩,⟨⟨Z315,Z2223,(R Z4134 u86 86),(R Z5769 u112 112)⟩,⟨(R Z753 u80 80),(R u120 (R u118 Z2900 118) 120),(R Z4674 u114 114),(R (R (R (R Z7167 u46 46) u47 47) u74 74) u110 110)⟩,⟨(R Z1310 u30 30),(R (R Z3234 u47 47) u64 64),(R (R Z4852 u78 78) u112 112),(R (R (R Z7837 u46 46) u47 47) u110 110)⟩,⟨Z1799,Z3758,(R Z5275 u126 126),Z1799⟩⟩⟩,⟨⟨⟨Z35,(R u53 Z1879 53),Z3861,(R (R Z5456 u91 91) u109 109)⟩,⟨(R u1 Z398 1),(R Z2320 u46 46),(R Z4246 u126 126),Z5983⟩,⟨(R Z968 u91 91),(R u57 Z2954 57),(R (R (R Z4762 u78 78) u86 86) u114 114),(R (R Z7396 u47 47) u64 64)⟩,⟨Z1474,Z3427,(R (R Z4896 u78 78) u126 126),Z1474⟩⟩,⟨⟨(R u68 Z160 68),(R Z2055 u56 56),Z3886,(R Z5552 u112 112)⟩,⟨(R u16 (R u4 Z564 4) 16),(R Z2585 u54 54),(R Z4350 u91 91),(R (R Z6874 u46 46) u110 110)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u121 Z3037 121),(R Z4788 u78 78),(R (R Z7663 u46 46) u110 110)⟩,⟨(R u32 Z1558 32),Z3574,(R (R Z5000 u102 102) u126 126),(R u32 Z1558 32)⟩⟩,⟨⟨(R u1 Z186 1),(R Z2157 u46 46),(R (R Z4026 u78 78) u114 114),(R Z5710 u112 112)⟩,⟨Z705,(R u53 Z2732 53),(R Z4596 u112 112),(R (R Z7065 u47 47) u74 74)⟩,⟨(R u120 Z1215 120),(R u124 Z3104 124),(R Z4815 u78 78),(R (R (R Z7755 u30 30) u46 46) u110 110)⟩,⟨(R (R Z1604 u91 91) u96 96),Z3710,(R Z5049 u126 126),(R (R Z1604 u91 91) u96 96)⟩⟩,⟨⟨Z330,Z2235,(R Z4154 u86 86),(R Z5797 u112 112)⟩,⟨(R u32 (R u16 Z770 16) 32),(R u57 Z2916 57),(R Z4702 u126 126),(R (R Z7184 u46 46) u110 110)⟩,⟨(R Z1337 u74 74),(R (R Z3259 u119 119) u125 125),(R (R Z4866 u78 78) u126 126),(R (R (R Z7845 u46 46) u64 64) u110 110)⟩,⟨Z1815,Z3780,(R (R Z5292 u112 112) u114 114),Z1815⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p11959 ok11959)
