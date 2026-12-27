import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s29057 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441023) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 12482936890) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 1022431476434206768) (lf 14698504387) (lf 14698504387)) (node (lf 62129722695761) (lf 120958896832544) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1138699) (lf 8926396500) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 9371972923417646891086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448521) (lf 6051198665889813790732) (lf 14027448521) (lf 14027448521)) (node (lf 1711436586065756268) (lf 891809489551409200) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3422724115) (lf 963882476215304220) (lf 3422724115) (lf 3422724115)) (node (lf 16577454265) (lf 1135032458745348196) (lf 16577454265) (lf 16577454265)) (node (lf 138553297944780) (lf 846773496498749454) (lf 138553297944780) (lf 138553297944780)) (node (lf 3211543) (lf 1044956072983199812) (lf 3211543) (lf 3211543))) (node (node (lf 12550627475) (lf 11543412780) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 1022405086409916438) (lf 14161600707) (lf 14161600707)) (node (lf 13282160193960348811304) (lf 1153030366190682132) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3260753))) (node (node (node (lf 1335431) (lf 927836090164428844) (lf 1335431) (lf 1335431)) (node (lf 7046897705) (lf 9372080998813587701818) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301325) (lf 124808529936464) (lf 121510062301325) (lf 121510062301325)) (node (lf 679987) (lf 936836689732173856) (lf 679987) (lf 679987))) (node (node (lf 42334217674763) (lf 14630821978) (lf 42334217674763) (lf 42334217674763)) (node (lf 925745) (lf 1035947767908483156) (lf 925745) (lf 925745)) (node (lf 12544308436063486623812) (lf 7674566187574735667212) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9445872513899808129212) (lf 855785090578890808) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 83417800140907063963435012) (lf 126450682986524) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416622761) (lf 1022399588180606988) (lf 12416622761) (lf 12416622761)) (node (lf 17248755873) (lf 990906276760911886) (lf 17248755873) (lf 17248755873)) (node (lf 3178789) (lf 1044956074325377112) (lf 3178789) (lf 3178789))) (node (node (lf 12819112091) (lf 1144008871808729132) (lf 12819112091) (lf 12819112091)) (node (lf 98531217821732469624815622) (lf 124807187480602) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 990893083158052886) (lf 811051) (lf 811051)) (lf 3490139))) (node (node (node (lf 1613957) (lf 1144013270325116980) (lf 1613957) (lf 1613957)) (node (lf 12550774955) (lf 119860458373196) (lf 12550774955) (lf 12550774955)) (node (lf 52232104534031) (lf 1044959921273897028) (lf 52232104534031) (lf 52232104534031)) (node (lf 9224480056518695862450) (lf 7674701308757696561188) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1171471) (lf 1106032) (lf 1171471) (lf 1171471)) (node (lf 1482931) (lf 1144052852273938516) (lf 1482931) (lf 1482931)) (node (lf 1108004270019068102) (lf 120958896668684) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17249067261) (lf 140750643232836) (lf 17249067261) (lf 17249067261))) (node (node (lf 14429659287) (lf 1135033558256893980) (lf 14429659287) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 1044959917515800588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280612) (lf 6789122476433113088020) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424565)) (node (node (lf 2214830097) (lf 963869282075836468) (lf 2214830097) (lf 2214830097)) (node (lf 7047028807) (lf 1022431475360464928) (lf 7047028807) (lf 7047028807)) (node (lf 7584194661) (lf 1153009475872096282) (lf 7584194661) (lf 7584194661)) (lf 3211625))) (node (node (node (lf 79791760605869320014184452) (lf 1144026463994478599) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292621) (lf 113257214541902) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071971074416623758) (lf 1044959922616074328) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 17114783975) (lf 8560118009296671146032) (lf 17114783975) (lf 17114783975))) (node (node (lf 5436088337) (lf 94565516541980) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447589) (lf 8486529214475047567450) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765696389844703002698) (lf 140746884366348) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326217) (lf 1153035866567475262) (lf 3326217) (lf 3326217))) (node (node (lf 5973155865) (lf 918828887621337132) (lf 5973155865) (lf 5973155865)) (node (lf 17114325179) (lf 124804099981326) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777063) (lf 1153018271562596372) (lf 131407277777063) (lf 131407277777063)) (lf 3227973)) (node (node (lf 88255274414894044227608580) (lf 12080513076) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15638143177) (lf 124805576376356) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 846766900636844064) (lf 1957999) (lf 1957999)) (lf 3424627)))) (node (node (node (node (lf 286727) (lf 112159112134684) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 117660227125306) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 1044959919931719728) (lf 44535388921869) (lf 44535388921869)) (node (lf 111225344864161882050265136) (lf 7674701306558673305632) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9597722763) (lf 139646903238740) (lf 9597722763) (lf 9597722763)) (node (lf 4228259879) (lf 13825343566) (lf 4228259879) (lf 4228259879)) (node (lf 941365585509941392) (lf 990873291277369356) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 208915598835820) (lf 1153035865627951152) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12013707411) (lf 1144026463994478620) (lf 12013707411) (lf 12013707411)) (node (lf 12819259543) (lf 9372081021903331885156) (lf 12819259543) (lf 12819259543)) (node (lf 69825364418639) (lf 1153018271159943182) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326231) (lf 990906280519008326) (lf 3326231) (lf 3326231))) (node (node (lf 14698373275) (lf 117659287601196) (lf 14698373275) (lf 14698373275)) (node (lf 55531042086981) (lf 1022424877619511318) (lf 55531042086981) (lf 55531042086981)) (node (lf 1049465172316979368) (lf 1044956069761974292) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490133))) (node (node (node (lf 1597579) (lf 94566926385196) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 113263388508236) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132676) (lf 17181409379) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007251) (lf 1044956070567280672) (lf 2007251) (lf 2007251))) (node (node (lf 42334217805837) (lf 1035953267547095140) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879678120) (lf 1144034160575987796) (lf 11879678120) (lf 11879678120)) (node (lf 1761367) (lf 990883186882166796) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529118) (lf 1153029269094957112) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 810731505810817156) (lf 139646433132572) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751532957909034) (lf 1022408384273760268) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140752254075040) (lf 140747018584078) (lf 140752254075040) (lf 140752254075040)) (node (lf 3326245) (lf 17181671518) (lf 3326245) (lf 3326245))) (node (node (lf 10403111055) (lf 102266661453876) (lf 10403111055) (lf 10403111055)) (node (lf 118211393151171) (lf 1022435873004388378) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941731) (lf 120958896750614) (lf 1941731) (lf 1941731)) (lf 3277151))) (node (node (node (lf 581639) (lf 963872583764852794) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 9371972922318135263308) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 1022435875957178438) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566517) (lf 6789194543922755797030) (lf 8389566517) (lf 8389566517))) (node (node (lf 13892722831) (lf 16912523388) (lf 13892722831) (lf 13892722831)) (node (lf 1532083) (lf 9371927891819419615318) (lf 1532083) (lf 1532083)) (node (lf 1108004270018969750) (lf 7674701295563557027852) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3227907) (lf 140751448539216) (lf 3227907) (lf 3227907))) (node (node (lf 14429642899) (lf 16912449564) (lf 14429642899) (lf 14429642899)) (node (lf 139100905971885) (lf 1022399588314824718) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108474179749) (lf 990879888884105236) (lf 128108474179749) (lf 128108474179749)) (lf 3359035)) (node (node (lf 2617548835) (lf 8043744285419708792884) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 1044959918857977888) (lf 5973352521) (lf 5973352521)) (node (lf 8389501029) (lf 846777895350632474) (lf 8389501029) (lf 8389501029)) (lf 3457387))) (node (node (node (lf 1646727) (lf 113258758275150) (lf 1646727) (lf 1646727)) (node (lf 97318390243469) (lf 8043744299713359953998) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523155985) (lf 17181728988) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023655) (lf 891816092124102704) (lf 2023655) (lf 2023655))) (node (node (lf 11879456911) (lf 918833285130780700) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025301) (lf 1035947768579670106) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825607806998102042) (lf 990873291411587086) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293453) (lf 1044939574134685758) (lf 3293453) (lf 3293453))) (node (node (lf 14563877015) (lf 112161729380396) (lf 14563877015) (lf 14563877015)) (node (lf 4228259873) (lf 1022408384810631188) (lf 4228259873) (lf 4228259873)) (node (lf 9076870068535266394278) (lf 855787293226024980) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260743)) (node (node (lf 99517413499043) (lf 918836584202731578) (lf 99517413499043) (lf 99517413499043)) (node (lf 5167996995) (lf 1022413883576811558) (lf 5167996995) (lf 5167996995)) (node (lf 925807) (lf 846773497706709024) (lf 925807) (lf 925807)) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 117656804573212) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 119859250413626) (lf 3288670247) (lf 3288670247)) (node (lf 100344827885064449117683724) (lf 124807187726392) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 958563) (lf 990899680899006496) (lf 958563) (lf 958563))) (node (node (lf 10403045515) (lf 14362001413) (lf 10403045515) (lf 10403045515)) (node (lf 4228177935) (lf 139651802185806) (lf 4228177935) (lf 4228177935)) (node (lf 6107619411) (lf 846761401736445964) (lf 6107619411) (lf 6107619411)) (node (lf 141304224653501) (lf 120958090985520) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12013756563) (lf 1026933971449659420) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287270038) (lf 139653412798566) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14832836817) (lf 7674701296663068655630) (lf 14832836817) (lf 14832836817)) (node (lf 3440925) (lf 140750776680518) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236565) (lf 9371927868729675431980) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412634141899923931268) (lf 124809334931478) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909421) (lf 990876590483390486) (lf 909421) (lf 909421)) (lf 3211609))) (node (node (node (lf 7158066364012550996100) (lf 1144008872278605868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 112157702914124) (lf 12416589993) (lf 12416589993)) (node (lf 8707854107422429315212) (lf 1022431477373730878) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 1153012775078117412) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017453136398098436) (lf 1144039658604183652) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318323159184) (lf 126451354222676) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232641372183) (lf 990888684440387596) (lf 52232641372183) (lf 52232641372183)) (node (lf 115457101795695841518534718) (lf 1153040264211398712) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 98966248267908) (lf 1135024762163740700) (lf 98966248267908) (lf 98966248267908)) (node (lf 94905178124557991190806554) (lf 124807187365900) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827491) (lf 7969669061156398088212) (lf 827491) (lf 827491)) (lf 3391789)) (node (node (lf 855771900466610318) (lf 9371864822732938641460) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 7896134315035445444742) (lf 140752723329050) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958115) (lf 1153029266813255702) (lf 1958115) (lf 1958115)) (lf 3375461))) (node (node (node (lf 1630343) (lf 12483338298) (lf 1630343) (lf 1630343)) (node (lf 11068262641749675245580) (lf 1144026463994773580) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912858267791) (lf 140752723689542) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980549861) (lf 8560118003799113007142) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140973581) (lf 17046741118) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 1035945569556414550) (lf 12550824083) (lf 12550824083)) (node (lf 12691760790363645214744) (lf 882782499087351820) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3514795) (lf 14765490270) (lf 3514795) (lf 3514795))) (node (node (lf 2214797335) (lf 7527109346167288709164) (lf 2214797335) (lf 2214797335)) (node (lf 138551150149804) (lf 1022413881966198798) (lf 138551150149804) (lf 138551150149804)) (node (lf 8707908163813707907236) (lf 6494001592850987663380) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3506491)) (node (node (lf 12013838499) (lf 9371909858729212428340) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 1022418281489170468) (lf 14027399367) (lf 14027399367)) (node (lf 8389500973) (lf 140750106083354) (lf 8389500973) (lf 8389500973)) (lf 3375473))) (node (node (node (lf 1646725) (lf 1135020364117164037) (lf 1646725) (lf 1646725)) (node (lf 130304007577741) (lf 117661569302606) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418129) (lf 140753059471464) (lf 62127843418129) (lf 62127843418129)) (node (lf 1007707) (lf 140750106263600) (lf 1007707) (lf 1007707))) (node (node (lf 14026940557) (lf 12080021532) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 14630649946) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126020867820241050) (lf 990876589946519566) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3260687) (lf 891820484667686980) (lf 3260687) (lf 3260687))) (node (node (lf 12416458905) (lf 8043708252224643252268) (lf 12416458905) (lf 12416458905)) (node (lf 175926021586976) (lf 1022425976996937748) (lf 175926021586976) (lf 175926021586976)) (node (lf 62129454243941) (lf 103364025892884) (lf 62129454243941) (lf 62129454243941)) (lf 3457357)) (node (node (lf 125905692598437) (lf 9371864826031473524794) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107521035) (lf 1022425978204897318) (lf 6107521035) (lf 6107521035)) (node (lf 8523735119) (lf 8560081971703559094304) (lf 8523735119) (lf 8523735119)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 1089564) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 12483166266) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082829) (lf 1044959920468590648) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 7674737335355692335136) (lf 974931) (lf 974931))) (node (node (lf 13624369291) (lf 1144031961552699397) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567661928462) (lf 117655261069396) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 14698569923) (lf 6125039685380314759180) (lf 14698569923) (lf 14698569923)) (node (lf 139104127525053) (lf 140749300285488) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 29139004465171) (lf 1144027563506122780) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 1144052852273938544) (lf 1515577) (lf 1515577)) (node (lf 14832771233) (lf 7674728318260832927758) (lf 14832771233) (lf 14832771233)) (node (lf 3211553) (lf 120960238469200) (lf 3211553) (lf 3211553))) (node (node (lf 1279039888305635348) (lf 126455380754476) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1630279) (lf 140754333909014) (lf 1630279) (lf 1630279)) (node (lf 909411) (lf 1153011674626949142) (lf 909411) (lf 909411)) (lf 3359067))) (node (node (node (lf 565253) (lf 981883683739484212) (lf 565253) (lf 565253)) (node (lf 368683) (lf 117661435084876) (lf 368683) (lf 368683)) (node (lf 44535523139599) (lf 1022431477776384068) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056371) (lf 8560081973902582349860) (lf 2056371) (lf 2056371))) (node (node (lf 774698310208405636) (lf 15435874311) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187603) (lf 917588) (lf 3557187603) (lf 3557187603)) (node (lf 135804250415303) (lf 1153022669072302092) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445881521099734106302) (lf 1153049060304551992) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1252047977019793414) (lf 1135026961187029020) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 9224227824150620029098) (lf 1022431474018287628) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859779) (lf 7010456383720266088468) (lf 1859779) (lf 1859779)) (lf 3522861)) (node (node (lf 104464343285902) (lf 927840486801653812) (lf 104464343285902) (lf 104464343285902)) (node (lf 8486466157489704943750) (lf 1022418281220735008) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859755) (lf 1153049058022850582) (lf 1859755) (lf 1859755)) (lf 3506533))) (node (node (node (lf 598033) (lf 13690830855) (lf 598033) (lf 598033)) (node (lf 11068532857727317475340) (lf 963883575726997582) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1071971074416656582) (lf 1044959922079203408) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023543) (lf 891803991993270310) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 927836086473162780) (lf 2214731789) (lf 2214731789)) (node (lf 11363716797751741530148) (lf 1144031961552912470) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564384921) (lf 1153035863212032012) (lf 14564384921) (lf 14564384921)) (node (lf 3211529) (lf 140753059151976) (lf 3211529) (lf 3211529))) (node (node (lf 3825410069) (lf 837764096207568940) (lf 3825410069) (lf 3825410069)) (node (lf 1040447) (lf 936826794463068174) (lf 1040447) (lf 1040447)) (node (lf 108203214782563847118798918) (lf 7231916391796985692180) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408193)) (node (node (lf 55528894308389) (lf 125356405981236) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270277) (lf 936838889090973732) (lf 14564270277) (lf 14564270277)) (node (lf 15906676909) (lf 990910675612794906) (lf 15906676909) (lf 15906676909)) (lf 3482023))) (node (node (node (lf 1384601) (lf 1144027563506122759) (lf 1384601) (lf 1384601)) (node (lf 6936768500368374268044) (lf 119860592590926) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396716465226540220432) (lf 7305550241306580729868) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056411) (lf 1153025970023153712) (lf 2056411) (lf 2056411))) (node (node (lf 7674638256168252850316) (lf 12482723868) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819308723) (lf 139652607492186) (lf 12819308723) (lf 12819308723)) (node (lf 14832853197) (lf 1153009475066789902) (lf 14832853197) (lf 14832853197)) (node (lf 3227925) (lf 936856480941473860) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 9371873825534146887724) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 124804502634516) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243881) (lf 7674701299961603538964) (lf 62129454243881) (lf 62129454243881)) (lf 3457359)) (node (node (lf 8412490009117514285188) (lf 927843785336537146) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980235) (lf 1022418282294476848) (lf 13758980235) (lf 13758980235)) (node (lf 16040911055) (lf 855787294031331360) (lf 16040911055) (lf 16040911055)) (lf 3539325))))) (node (node (node (node (node (lf 155653) (lf 3473791) (lf 155653) (lf 155653)) (node (lf 10847144904496058220550) (lf 1144016568389894202) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698504331) (lf 1022435874480783408) (lf 14698504331) (lf 14698504331)) (node (lf 62129454063665) (lf 103364831199264) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1006739467) (lf 688133) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 1035941171509903438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448465) (lf 846758103201513484) (lf 14027448465) (lf 14027448465)) (node (lf 208915598884980) (lf 8560181059691454447664) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1812127763) (lf 981896874993221660) (lf 1812127763) (lf 1812127763)) (node (lf 12416508055) (lf 1144039658134306916) (lf 12416508055) (lf 12416508055)) (node (lf 52232909938767) (lf 7674638246268285353998) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227927) (lf 140752253911108) (lf 3227927) (lf 3227927))) (node (node (lf 14698111123) (lf 1144008871808499756) (lf 14698111123) (lf 14698111123)) (node (lf 14161633475) (lf 1022407285433204758) (lf 14161633475) (lf 14161633475)) (node (lf 128108608659625) (lf 990906277163565076) (lf 128108608659625) (lf 128108608659625)) (lf 3342673))) (node (node (node (lf 1597575) (lf 94566926155820) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 927853679062138956) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323533) (lf 124809066807384) (lf 130306155323533) (lf 130306155323533)) (node (lf 111830139851395718072385586) (lf 8560226086891635212320) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 24740957921293) (lf 14630469639) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703057) (lf 119854284357716) (lf 7583703057) (lf 7583703057)) (node (lf 12544308436063486623764) (lf 990879888347234316) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9335178535360133824700) (lf 8560145035292481929272) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 83418980732527781374738436) (lf 7516880924) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416622745) (lf 1022401787203895308) (lf 12416622745) (lf 12416622745)) (node (lf 17248690337) (lf 1153035863346249742) (lf 17248690337) (lf 17248690337)) (node (lf 3195173) (lf 140752254074968) (lf 3195173) (lf 3195173))) (node (node (lf 10805764239) (lf 138550008840236) (lf 10805764239) (lf 10805764239)) (node (lf 118211393167559) (lf 1022424877887946778) (lf 118211393167559) (lf 118211393167559)) (node (lf 614443) (lf 1153022669743390742) (lf 614443) (lf 614443)) (lf 3539291))) (node (node (node (lf 122887) (lf 918836587491065914) (lf 122887) (lf 122887)) (node (lf 11611234443) (lf 9371927886321861476428) (lf 11611234443) (lf 11611234443)) (node (lf 52232104501263) (lf 140752723673156) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007157) (lf 1153025969217847332) (lf 2007157) (lf 2007157))) (node (node (lf 5301739535) (lf 138547391594608) (lf 5301739535) (lf 5301739535)) (node (lf 12550840499) (lf 981902374027870294) (lf 12550840499) (lf 12550840499)) (node (lf 972895731106496662) (lf 103363489021964) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17249059068) (lf 972886383780364358) (lf 17249059068) (lf 17249059068))) (node (node (lf 14429659287) (lf 1144040757645852700) (lf 14429659287) (lf 14429659287)) (node (lf 103916399665325) (lf 140752723214348) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598382910851810972958756) (lf 846764700808249364) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3522869)) (node (node (lf 1297054836503805968) (lf 981883680853753908) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 5436416069) (lf 1022435873407041568) (lf 5436416069) (lf 5436416069)) (node (lf 8389533805) (lf 846773497304055834) (lf 8389533805) (lf 8389533805)) (lf 3342697))) (node (node (node (lf 1187975) (lf 113258623828046) (lf 1187975) (lf 1187975)) (node (lf 103915460059301) (lf 13825114190) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071970524325265550) (lf 140752723837016) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114783959) (lf 1153022671488221232) (lf 17114783959) (lf 17114783959))) (node (node (lf 5436219409) (lf 11543085084) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447573) (lf 125358956118106) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696389844703002650) (lf 1153049057351761932) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195149) (lf 1153040264614051902) (lf 3195149) (lf 3195149))) (node (node (lf 10268893333) (lf 7896125292435443646508) (lf 10268893333) (lf 10268893333)) (node (lf 2089151) (lf 1044959917650018318) (lf 2089151) (lf 2089151)) (node (lf 128108608413863) (lf 846777894947979284) (lf 128108608413863) (lf 128108608413863)) (lf 3260741)) (node (node (lf 95119098552483) (lf 1144013269855240244) (lf 95119098552483) (lf 95119098552483)) (node (lf 8560262142083443769540) (lf 1044959919126413348) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584211047) (lf 6494001599448057430048) (lf 7584211047) (lf 7584211047)) (lf 3539315)))) (node (node (node (node (lf 548871) (lf 113254932381703) (lf 548871) (lf 548871)) (node (lf 1035920284480454790) (lf 9371909862027747311674) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 42336231399437) (lf 140749300326448) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312605488510795824) (lf 990896382364074016) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403029131) (lf 1026938371710943318) (lf 10403029131) (lf 10403029131)) (node (lf 3288653839) (lf 1135020364117442638) (lf 3288653839) (lf 3288653839)) (node (lf 1728595) (lf 1153002877862707212) (lf 1728595) (lf 1728595)) (node (lf 141304224719069) (lf 990910677089189936) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161191059) (lf 113255335444508) (lf 14161191059) (lf 14161191059)) (node (lf 12819161239) (lf 15435956326) (lf 12819161239) (lf 12819161239)) (node (lf 1576312102422495310) (lf 1153022669206519822) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3277083) (lf 1153035867104346182) (lf 3277083) (lf 3277083))) (node (node (lf 120409073868947) (lf 9371909854331165917228) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926090784102505085681668) (lf 1022425977131155478) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1049465172316979368) (lf 140752253517844) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539285))) (node (node (node (lf 1335443) (lf 11543085061) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 9298086866831360507980) (lf 11879653541) (lf 11879653541)) (node (lf 8117504253868195217548) (lf 17181728956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007219) (lf 140752253616160) (lf 2007219) (lf 2007219))) (node (node (lf 80999653353768227677749252) (lf 125353251962980) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318323159184) (lf 125351842578516) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232775721031) (lf 846773496364531724) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544902529086) (lf 990906279579484216) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 83572884127876) (lf 981902372551442460) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957909018) (lf 792710506875322380) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140752254009504) (lf 5903633724897170210836) (lf 140752254009504) (lf 140752254009504)) (node (lf 3162407) (lf 140753059414120) (lf 3162407) (lf 3162407))) (node (node (lf 12819062935) (lf 7600977391653600460852) (lf 12819062935) (lf 12819062935)) (node (lf 127007486173379) (lf 124809334964250) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056429) (lf 103364160110614) (lf 2056429) (lf 2056429)) (lf 3318163))) (node (node (node (lf 1171591) (lf 1026922978548154426) (lf 1171591) (lf 1171591)) (node (lf 26941055131685) (lf 1035940071998275660) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858300615) (lf 124809335324742) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852564565) (lf 990888686185218086) (lf 7852564565) (lf 7852564565))) (node (node (lf 13892706443) (lf 16912449543) (lf 13892706443) (lf 13892706443)) (node (lf 1466531) (lf 8486529212276024311894) (lf 1466531) (lf 1466531)) (node (lf 1108003719927611542) (lf 990896381021896716) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326211) (lf 120960776110168) (lf 3326211) (lf 3326211))) (node (node (lf 1761431) (lf 17046683676) (lf 1761431) (lf 1761431)) (node (lf 103916332548268) (lf 1022405085873045518) (lf 103916332548268) (lf 103916332548268)) (node (lf 134705543946405) (lf 1153009475469443092) (lf 134705543946405) (lf 134705543946405)) (lf 3391803)) (node (node (lf 2885984291) (lf 963869283820683316) (lf 2885984291) (lf 2885984291)) (node (lf 7047094345) (lf 140752723378208) (lf 7047094345) (lf 7047094345)) (node (lf 7315693645) (lf 990893083426488346) (lf 7315693645) (lf 7315693645)) (lf 3506539))) (node (node (node (lf 1187973) (lf 13825064965) (lf 1187973) (lf 1187973)) (node (lf 130304007577765) (lf 8412679181188222074958) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434569) (lf 17181925596) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023639) (lf 936852088397889584) (lf 2023639) (lf 2023639))) (node (node (lf 14026940559) (lf 1026919677798285340) (lf 14026940559) (lf 14026940559)) (node (lf 103915996881045) (lf 126458467762266) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510733439131) (lf 6124994650483552600078) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162383) (lf 140750239809598) (lf 3162383) (lf 3162383))) (node (node (lf 10805780629) (lf 9371864818334892130348) (lf 10805780629) (lf 10805780629)) (node (lf 3825606689) (lf 1022413882368851988) (lf 3825606689) (lf 3825606689)) (node (lf 9076843046387410583718) (lf 936852086518841364) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342663)) (node (node (lf 125905692565667) (lf 7896125300132025040954) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107537483) (lf 1022418281623388198) (lf 6107537483) (lf 6107537483)) (node (lf 8523735143) (lf 7010555469509138186272) (lf 8523735143) (lf 8523735143)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126450682527751) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 9371927876426256826426) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531386380) (lf 1022424879901212728) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958547) (lf 882793494203629600) (lf 958547) (lf 958547))) (node (node (lf 11476787339) (lf 14362386518) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567661961254) (lf 9372081009808703979598) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 14698602707) (lf 7010456379322219577356) (lf 14698602707) (lf 14698602707)) (node (lf 141304224522429) (lf 1044956071641022512) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14161240211) (lf 113257214492700) (lf 14161240211) (lf 14161240211)) (node (lf 1107986675349635222) (lf 9372081023002843512934) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 17248788697) (lf 990896381156114446) (lf 17248788697) (lf 17248788697)) (node (lf 3490077) (lf 990910679236673616) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236557) (lf 1026915280557473836) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026930679425286276) (lf 124804636852246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893027) (lf 6789122477532624715798) (lf 893027) (lf 893027)) (lf 3227993))) (node (node (node (lf 106501) (lf 927840488210939956) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 13690896460) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898083468) (lf 124809335259198) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023603) (lf 6789194542823244169252) (lf 2023603) (lf 2023603))) (node (node (lf 95117487743115) (lf 1144039658738401380) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 15435874388) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1153018271025725452) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304358953151) (lf 120958627856440) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1237015) (lf 1144031961552699420) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 1022421578413490188) (lf 105016045559963) (lf 105016045559963)) (node (lf 843875) (lf 990874391325884436) (lf 843875) (lf 843875)) (lf 3440941)) (node (node (lf 87971266216078) (lf 7896134304032744914996) (lf 87971266216078) (lf 87971266216078)) (node (lf 8486430125394151096454) (lf 1022407286104293408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958091) (lf 1153035863883120662) (lf 1958091) (lf 1958091)) (lf 3391845))) (node (node (node (lf 139271) (lf 12483354682) (lf 139271) (lf 139271)) (node (lf 11068532859376786292772) (lf 138552156323916) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 131405666967695) (lf 1022435876628267088) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980549813) (lf 140750106181670) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214731791) (lf 17046683655) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 126458199326806) (lf 1482805) (lf 1482805)) (node (lf 1549287205854838808) (lf 1153029266142167052) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3547567) (lf 127558114312296) (lf 3547567) (lf 3547567))) (node (node (lf 3825410071) (lf 837764094328520748) (lf 3825410071) (lf 3825410071)) (node (lf 1564735) (lf 124807187382286) (lf 1564735) (lf 1564735)) (node (lf 9003056068993060733092) (lf 990883187419037716) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522875)) (node (node (lf 11476983971) (lf 981883682330198068) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 124807187562532) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 1153025968546758682) (lf 7315497005) (lf 7315497005)) (lf 3408241))) (node (node (node (lf 1253521) (lf 1135020364117164039) (lf 1253521) (lf 1253521)) (node (lf 103915460010125) (lf 9298122896727891165262) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716465226540220488) (lf 140754334580840) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1007675) (lf 990896383437815856) (lf 1007675) (lf 1007675))) (node (node (lf 11879587985) (lf 1135006070465789980) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 1135026961187209306) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126020867820175514) (lf 6493974567954688507918) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3326223) (lf 8560181070686570725444) (lf 3326223) (lf 3326223))) (node (node (lf 14563942553) (lf 927836088755142700) (lf 14563942553) (lf 14563942553)) (node (lf 175925618933792) (lf 1022431474555158548) (lf 175925618933792) (lf 175925618933792)) (node (lf 57731273498697) (lf 1044938477575929876) (lf 57731273498697) (lf 57731273498697)) (lf 3490125)) (node (node (lf 125906229469349) (lf 927843783457488954) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893214411) (lf 1022435873809694758) (lf 13893214411) (lf 13893214411)) (node (lf 1040495) (lf 1153018272367902752) (lf 1040495) (lf 1040495)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 1105948) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 1144016568390123578) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849485) (lf 140752723574840) (lf 121509793849485) (lf 121509793849485)) (node (lf 974899) (lf 990900780410650656) (lf 974899) (lf 974899))) (node (node (lf 7453250302387237781643) (lf 1144031961552699399) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 14362001492) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 6493974566855176880140) (lf 14698569875) (lf 14698569875)) (node (lf 9445872513900345131228) (lf 936852088934760504) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 46732801122323) (lf 117653516222492) (lf 46732801122323) (lf 46732801122323)) (node (lf 3825639465) (lf 139654889193596) (lf 3825639465) (lf 3825639465)) (node (lf 17248788641) (lf 882783598598979598) (lf 17248788641) (lf 17248788641)) (node (lf 3244321) (lf 1044956073788506192) (lf 3244321) (lf 3244321))) (node (node (lf 1279038238836817932) (lf 9371981911925203976236) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 56630687948871) (lf 1022405086678351898) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 1153012774138593302) (lf 909387) (lf 909387)) (lf 3391835))) (node (node (node (lf 1155205) (lf 98964972896308) (lf 1155205) (lf 1155205)) (node (lf 3959791659) (lf 9298122895628379537484) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784583) (lf 1022435875822960708) (lf 52232238784583) (lf 52232238784583)) (node (lf 1859795) (lf 1153018272636338212) (lf 1859795) (lf 1859795))) (node (node (lf 918813498284261508) (lf 917509) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959840803) (lf 139646433362004) (lf 3959840803) (lf 3959840803)) (node (lf 119311441649815) (lf 855787292689154060) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153061709118619838) (lf 140750240579646) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1252047976952643590) (lf 1144034160575987740) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 9224227824150620029082) (lf 1022435872064864268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859747) (lf 990876590349172756) (lf 1859747) (lf 1859747)) (lf 3359023)) (node (node (lf 104463940632718) (lf 113261777895476) (lf 104463940632718) (lf 104463940632718)) (node (lf 1646665) (lf 124807187529760) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 846764701210902554) (lf 1663147) (lf 1663147)) (lf 3359079))) (node (node (node (lf 335897) (lf 13691314252) (lf 335897) (lf 335897)) (node (lf 11068532859376786243596) (lf 981897974504915022) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 936862535504150670) (lf 140752723771472) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523800679) (lf 140748629196838) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473613) (lf 963864884028997660) (lf 3288473613) (lf 3288473613)) (node (lf 11363716797751741530132) (lf 138552827412566) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311374549144) (lf 120955675066380) (lf 119311374549144) (lf 119311374549144)) (node (lf 3227913) (lf 882809986878046270) (lf 3227913) (lf 3227913))) (node (node (lf 5972893717) (lf 102266124582956) (lf 5972893717) (lf 5972893717)) (node (lf 8523341883) (lf 1022431474152505358) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 7674638249566820237332) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473729)) (node (node (lf 55528894341157) (lf 9371972909123995729972) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012101) (lf 936838890701586468) (lf 15638012101) (lf 15638012101)) (node (lf 16980484301) (lf 120956614590490) (lf 16980484301) (lf 16980484301)) (lf 3506545))) (node (node (node (lf 1646745) (lf 119852807913477) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486564) (lf 9298140911126400680014) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716465226540187664) (lf 7674485122781442850828) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056379) (lf 990899681972748336) (lf 2056379) (lf 2056379))) (node (node (lf 1204243) (lf 1144016568389681180) (lf 1204243) (lf 1204243)) (node (lf 12416606359) (lf 9372081016405773746266) (lf 12416606359) (lf 12416606359)) (node (lf 16980353243) (lf 7674584203072756809742) (lf 16980353243) (lf 16980353243)) (node (lf 3277077) (lf 8560226106682844512324) (lf 3277077) (lf 3277077))) (node (node (lf 32437539397643) (lf 963864884029325356) (lf 32437539397643) (lf 32437539397643)) (node (lf 13624713411) (lf 1044959918052671508) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 990896381558767636) (lf 62129454227529) (lf 62129454227529)) (lf 3178833)) (node (node (lf 8412526037914533249156) (lf 113262180548666) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893198019) (lf 124807187660848) (lf 13893198019) (lf 13893198019)) (node (lf 17114718415) (lf 882808891795603488) (lf 17114718415) (lf 17114718415)) (lf 3359103))))) (node (node (node (node (node (lf 90119) (lf 3506559) (lf 90119) (lf 90119)) (node (lf 11342766243) (lf 8043744288718243676218) (lf 11342766243) (lf 11342766243)) (node (lf 8043708269824413548682) (lf 124809335144496) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577312605488510992464) (lf 1044938478381236256) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812045835) (lf 1089620) (lf 1812045835) (lf 1812045835)) (node (lf 4228259883) (lf 126457662455886) (lf 4228259883) (lf 4228259883)) (node (lf 14027432137) (lf 7010429357724455305228) (lf 14027432137) (lf 14027432137)) (node (lf 208915598884972) (lf 1153030368069730352) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10134659219) (lf 112157702848540) (lf 10134659219) (lf 10134659219)) (node (lf 16577405079) (lf 138553766936676) (lf 16577405079) (lf 16577405079)) (node (lf 69825364451415) (lf 990888684574605326) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277079) (lf 140750642462788) (lf 3277079) (lf 3277079))) (node (node (lf 12550627467) (lf 8043744281021662281772) (lf 12550627467) (lf 12550627467)) (node (lf 8338874188302428700867) (lf 1022408384944848918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108541542600) (lf 1153035863748902932) (lf 128108541542600) (lf 128108541542600)) (lf 3424597))) (node (node (node (lf 1204363) (lf 963864887183458348) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 7896134317226884448332) (lf 11879653543) (lf 11879653543)) (node (lf 121509793800333) (lf 15235514556) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023669) (lf 1153035864554209312) (lf 2023669) (lf 2023669))) (node (node (lf 42333143965709) (lf 1144034160575987717) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703085) (lf 14630469716) (lf 7583703085) (lf 7583703085)) (node (lf 102762974708232082422267924) (lf 1153009474932572172) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2089087) (lf 1153025970560024632) (lf 2089087) (lf 2089087))) (node (node (lf 83418980840614172431630340) (lf 688156) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716906541208) (lf 1022405085738827788) (lf 101716906541208) (lf 101716906541208)) (node (lf 140752254075088) (lf 120955809284110) (lf 140752254075088) (lf 140752254075088)) (node (lf 3260709) (lf 140751984640088) (lf 3260709) (lf 3260709))) (node (node (lf 12819112087) (lf 139649520484396) (lf 12819112087) (lf 12819112087)) (node (lf 127007486189767) (lf 1022425977399590938) (lf 127007486189767) (lf 127007486189767)) (node (lf 109412288176133264657432618) (lf 891816090379272214) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3162463))) (node (node (node (lf 188423) (lf 927843786745823290) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 1026932872743518284) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644900102929465414) (lf 140754334285892) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566565) (lf 1153035864822644772) (lf 8389566565) (lf 8389566565))) (node (node (lf 9961593089371192508422) (lf 139646903238768) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12148170915) (lf 119861129461846) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270019068054) (lf 1044938477039058956) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3162371) (lf 108864268386374) (lf 3162371) (lf 3162371))) (node (node (lf 1237139) (lf 917532) (lf 1237139) (lf 1237139)) (node (lf 139100906021045) (lf 140754333827084) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076771388835266596) (lf 7010483405318030360596) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277113)) (node (node (lf 1319065) (lf 12080283700) (lf 1319065) (lf 1319065)) (node (lf 5973286981) (lf 124809335013408) (lf 5973286981) (lf 5973286981)) (node (lf 7584194637) (lf 990888685379911706) (lf 7584194637) (lf 7584194637)) (lf 3359083))) (node (node (node (lf 1253511) (lf 963883579015348302) (lf 1253511) (lf 1253511)) (node (lf 103915460059277) (lf 1135020364117213262) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 15235514462) (lf 1712209) (lf 1712209)) (node (lf 2089207) (lf 855787295105073200) (lf 2089207) (lf 2089207))) (node (node (lf 9731956877) (lf 1144008871808172060) (lf 9731956877) (lf 9731956877)) (node (lf 134702859493557) (lf 9298185953719744233562) (lf 134702859493557) (lf 134702859493557)) (node (lf 12765696389844702937114) (lf 6493920524759159963662) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244301) (lf 120959030509630) (lf 3244301) (lf 3244301))) (node (node (lf 10805780631) (lf 8043699245025388494892) (lf 10805780631) (lf 10805780631)) (node (lf 4228325425) (lf 1022401787740766228) (lf 4228325425) (lf 4228325425)) (node (lf 131407143297191) (lf 990893083023835156) (lf 131407143297191) (lf 131407143297191)) (lf 3162439)) (node (node (lf 99517145063587) (lf 138550545711156) (lf 99517145063587) (lf 99517145063587)) (node (lf 1663051) (lf 140752723410980) (lf 1663051) (lf 1663051)) (node (lf 8523751535) (lf 990883188224344096) (lf 8523751535) (lf 8523751535)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 5637373957) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 8412697184591615311930) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 140752723509296) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312604388730732592) (lf 1153025968949411872) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11476770955) (lf 1035945571099918422) (lf 11476770955) (lf 11476770955)) (node (lf 4228259855) (lf 1144027563506401358) (lf 4228259855) (lf 4228259855)) (node (lf 5839167571) (lf 990874390789013516) (lf 5839167571) (lf 5839167571)) (node (lf 141304224719037) (lf 8560262124484747264048) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10403111059) (lf 963883575726948380) (lf 10403111059) (lf 10403111059)) (node (lf 855785096216887446) (lf 1144040757645934694) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1576329145188302934) (lf 140750105985038) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3375389) (lf 120959567380550) (lf 3375389) (lf 3375389))) (node (node (lf 120409073868939) (lf 981879284283686956) (lf 120409073868939) (lf 120409073868939)) (node (lf 125907840311491) (lf 1022431474689376278) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108541313192) (lf 140747421237268) (lf 128108541313192) (lf 128108541313192)) (lf 3424599))) (node (node (node (lf 1597587) (lf 11543814188) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 9371873843126332932172) (lf 12416524453) (lf 12416524453)) (node (lf 8707800064226900869260) (lf 17181925564) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056439) (lf 140748226543648) (lf 2056439) (lf 2056439))) (node (node (lf 81000833945388945089052676) (lf 15301640197) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879678096) (lf 15301640276) (lf 11879678096) (lf 11879678096)) (node (lf 52232775720983) (lf 7231916387398939181068) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902398014) (lf 1153035866164822072) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 810731505810817156) (lf 117655261069340) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751532957843482) (lf 1022413881831981068) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140751985574048) (lf 6789077440436839301140) (lf 140751985574048) (lf 140751985574048)) (node (lf 3309863) (lf 140753058463838) (lf 3309863) (lf 3309863))) (node (node (lf 12819062927) (lf 7896125296833490157620) (lf 12819062927) (lf 12819062927)) (node (lf 127008023044291) (lf 124804905287706) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941707) (lf 140750106050582) (lf 1941707) (lf 1941707)) (lf 3342687))) (node (node (node (lf 1237127) (lf 102263507779642) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 126457528238156) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300559) (lf 124807858077766) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852564533) (lf 8560081975002093977638) (lf 7852564533) (lf 7852564533))) (node (node (lf 927820697673220230) (lf 16912539772) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466515) (lf 125358687682646) (lf 1466515) (lf 1466515)) (node (lf 1777753) (lf 855760901323079692) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 118759873036376) (lf 3416479) (lf 3416479))) (node (node (lf 1253401) (lf 8043591158634331406380) (lf 1253401) (lf 1253401)) (node (lf 138551150198964) (lf 1022407284896333838) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003074085041039229124) (lf 7231862348601457147924) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3440955)) (node (node (lf 3422855203) (lf 117659824472116) (lf 3422855203) (lf 3422855203)) (node (lf 7047159881) (lf 140754333990944) (lf 7047159881) (lf 7047159881)) (node (lf 7315693613) (lf 1153022670011826202) (lf 7315693613) (lf 7315693613)) (lf 3539307))) (node (node (node (lf 1253509) (lf 13825515598) (lf 1253509) (lf 1253509)) (node (lf 103915728511117) (lf 8486466157483194499150) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434513) (lf 127558583386206) (lf 62127843434513) (lf 62127843434513)) (node (lf 1024123) (lf 120958896963632) (lf 1024123) (lf 1024123))) (node (node (lf 10805715085) (lf 1035926877187244060) (lf 10805715085) (lf 10805715085)) (node (lf 134702859460773) (lf 9298194960918998990938) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510733373595) (lf 846759202847375374) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 1153049060707205182) (lf 3211535) (lf 3211535))) (node (node (lf 12416393365) (lf 927836086876094508) (lf 12416393365) (lf 12416393365)) (node (lf 175926021652528) (lf 124807187431444) (lf 175926021652528) (lf 175926021652528)) (node (lf 9076870067985174806694) (lf 972880883537870868) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375437)) (node (node (lf 125906229436579) (lf 8043699252721969889338) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107553867) (lf 124807187578918) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 7674638256163890004000) (lf 7449927759) (lf 7449927759)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 8926396444) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 125356808634426) (lf 7046766631) (lf 7046766631)) (node (lf 12249124496039062568972) (lf 1022435875017654328) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958515) (lf 8560172043696106668064) (lf 958515) (lf 958515))) (node (node (lf 13624270987) (lf 14362001415) (lf 13624270987) (lf 13624270987)) (node (lf 11142328842870677880846) (lf 981902372551442516) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 14430134467) (lf 990876589812301836) (lf 14430134467) (lf 14430134467)) (node (lf 139104664527037) (lf 140752253747248) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7748434236364146507923) (lf 13825064988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974287171734) (lf 16912449648) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14832836769) (lf 1153025967741452302) (lf 14832836769) (lf 14832836769)) (node (lf 3522845) (lf 8560262142076933308496) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 125355869110316) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878448541828) (lf 1044959918186889238) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893003) (lf 7969714098252183502870) (lf 893003) (lf 893003)) (lf 3277145))) (node (node (node (lf 172037) (lf 98964972666932) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 1144026463994544204) (lf 15637881001) (lf 15637881001)) (node (lf 1695823) (lf 124807321206846) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 846773497975144484) (lf 2056419) (lf 2056419))) (node (node (lf 112711552835723) (lf 15435874309) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959857203) (lf 1135033558256894036) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 846777894411108364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304358887615) (lf 140752253812792) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1252013892092182534) (lf 119854284357660) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 103916399648923) (lf 1022424876948422668) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876195) (lf 1153003977911222292) (lf 1876195) (lf 1876195)) (lf 3457325)) (node (node (lf 104464343318678) (lf 8043708256622689763380) (lf 104464343318678) (lf 104464343318678)) (node (lf 8486466154191170060422) (lf 1022408385615937568) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958059) (lf 140752253534230) (lf 1958059) (lf 1958059)) (lf 3424613))) (node (node (node (lf 204817) (lf 13690830853) (lf 204817) (lf 204817)) (node (lf 90673421184014633310388236) (lf 139651667968076) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 113813078204559) (lf 124809335406672) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443547829) (lf 990896382766727206) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288473615) (lf 17046757502) (lf 3288473615) (lf 3288473615)) (node (lf 31339638579221) (lf 9298194958719975735382) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549287205720621080) (lf 1153030365653811212) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3383707) (lf 17181671612) (lf 3383707) (lf 3383707))) (node (node (lf 5972893719) (lf 7896044227642150830124) (lf 5972893719) (lf 5972893719)) (node (lf 516155) (lf 1022424877082640398) (lf 516155) (lf 516155)) (node (lf 9003074083391570215076) (lf 846773496901402644) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3350935)) (node (node (lf 8338730055520019054755) (lf 119858847760436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 1022424878559035428) (lf 15638012103) (lf 15638012103)) (node (lf 16980484325) (lf 990906277566218266) (lf 16980484325) (lf 16980484325)) (lf 3441009))) (node (node (node (lf 1384593) (lf 1135020364855738446) (lf 1384593) (lf 1384593)) (node (lf 130304812884133) (lf 9371909873022863589454) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396576851988690042896) (lf 5903597691702104670220) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2072827) (lf 855780692532379696) (lf 2072827) (lf 2072827))) (node (node (lf 14027071633) (lf 927843783054671900) (lf 14027071633) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 1144034160576168026) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224362949183415074970) (lf 7674566188674247294990) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178773) (lf 7969930296323065118788) (lf 3178773) (lf 3178773))) (node (node (lf 14564139161) (lf 113261241024556) (lf 14564139161) (lf 14564139161)) (node (lf 1597507) (lf 1022435872601735188) (lf 1597507) (lf 1597507)) (node (lf 57731273498665) (lf 140750106034196) (lf 57731273498665) (lf 57731273498665)) (lf 3539277)) (node (node (lf 125906229502117) (lf 7896134307331279798330) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980291) (lf 1044959919260631078) (lf 13758980291) (lf 13758980291)) (node (lf 909391) (lf 990893083829141536) (lf 909391) (lf 909391)) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 139646903238684) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 138550948364346) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301381) (lf 140754334187576) (lf 121510062301381) (lf 121510062301381)) (node (lf 811091) (lf 1153030366995988512) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 1026940570734198874) (lf 1155085) (lf 1155085)) (node (lf 401453) (lf 1135024762163740756) (lf 401453) (lf 401453)) (node (lf 981902380672499858) (lf 846764700271378444) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9445872513900345131196) (lf 140750106329144) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 46731190542357) (lf 119852807913500) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639449) (lf 1022395190134030348) (lf 3825639449) (lf 3825639449)) (node (lf 17248755921) (lf 990900779202691086) (lf 17248755921) (lf 17248755921)) (node (lf 3277089) (lf 140752254009424) (lf 3277089) (lf 3277089))) (node (node (lf 10805797015) (lf 11543642156) (lf 10805797015) (lf 10805797015)) (node (lf 98530627489893313900199942) (lf 1022407285701640218) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 990888685111476246) (lf 909355) (lf 909355)) (lf 3440987))) (node (node (node (lf 1220741) (lf 12080021509) (lf 1220741) (lf 1220741)) (node (lf 483371) (lf 9371909871923351961676) (lf 483371) (lf 483371)) (node (lf 44535523106831) (lf 124809335308356) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859763) (lf 8560118002699601379364) (lf 1859763) (lf 1859763))) (node (node (lf 918828891447050372) (lf 1089648) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959840787) (lf 16912449620) (lf 3959840787) (lf 3959840787)) (node (lf 118211661586583) (lf 936852085981970444) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061709118554302) (lf 120959433932868) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 118207768879251) (lf 15301640220) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150619963546) (lf 124809334849548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731139018789) (lf 1153006176934510612) (lf 57731139018789) (lf 57731139018789)) (lf 3457327)) (node (node (lf 1318945) (lf 9298086853637220974644) (lf 1318945) (lf 1318945)) (node (lf 5436416071) (lf 1022424878290599968) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023323630321834) (lf 7010483408616565243930) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424615))) (node (node (node (lf 598041) (lf 1144026463994478597) (lf 598041) (lf 598041)) (node (lf 97318390292645) (lf 1026933971449708622) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781587041621250719886) (lf 124809335472216) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800663) (lf 7674674293757002055728) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957261) (lf 981879282806915100) (lf 5435957261) (lf 5435957261)) (node (lf 11363716796102272647188) (lf 139652339056726) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794139) (lf 1044956069225103372) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 1153029269497610302) (lf 3260681) (lf 3260681))) (node (node (lf 3825475609) (lf 9371783753541599313964) (lf 3825475609) (lf 3825475609)) (node (lf 1564859) (lf 1022435872199081998) (lf 1564859) (lf 1564859)) (node (lf 108203214782563297027211302) (lf 990888684977258516) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522881)) (node (node (lf 88253503491431971867082756) (lf 126455917625396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564335817) (lf 1022435873675477028) (lf 14564335817) (lf 14564335817)) (node (lf 16980484269) (lf 140752253567002) (lf 16980484269) (lf 16980484269)) (lf 3539313))) (node (node (node (lf 1646761) (lf 119852807913479) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 9371927887421373104206) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226405969936) (lf 990869992742436876) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2072701) (lf 8560172052492199690288) (lf 2072701) (lf 2072701))) (node (node (lf 1543675923) (lf 927853678659469340) (lf 1543675923) (lf 1543675923)) (node (lf 12819308711) (lf 126459138850916) (lf 12819308711) (lf 12819308711)) (node (lf 139103053766861) (lf 990883187016384526) (lf 139103053766861) (lf 139103053766861)) (node (lf 3293461) (lf 1153035866970128452) (lf 3293461) (lf 3293461))) (node (node (lf 50031738724379) (lf 981879282807242796) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 140752723279892) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227497) (lf 1153025968144105492) (lf 62129454227497) (lf 62129454227497)) (lf 3211601)) (node (node (lf 8412526040113556504708) (lf 981886979388637242) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698537163) (lf 1022424879364341808) (lf 14698537163) (lf 14698537163)) (node (lf 139654017630414) (lf 936852087324147744) (lf 139654017630414) (lf 139654017630414)) (lf 3383707))))) (node (node (node (node (node (lf 155655) (lf 3539327) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 963872582355566650) (lf 15503532199) (lf 15503532199)) (node (lf 1679437) (lf 96763667791920) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992432) (lf 140750106132512) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812062219) (lf 688135) (lf 1812062219) (lf 1812062219)) (node (lf 3288686607) (lf 9371981930616901648462) (lf 3288686607) (lf 3288686607)) (node (lf 14027432081) (lf 7231790286609372577804) (lf 14027432081) (lf 14027432081)) (node (lf 1711436586065756268) (lf 8560226095687728234544) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10403094675) (lf 13690830876) (lf 10403094675) (lf 10403094675)) (node (lf 12819259559) (lf 139653278580836) (lf 12819259559) (lf 12819259559)) (node (lf 69825364451407) (lf 792711606051405838) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293463) (lf 1153049061109858372) (lf 3293463) (lf 3293463))) (node (node (lf 14698111115) (lf 963864885774172204) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 124807187447830) (lf 1613893) (lf 1613893)) (node (lf 128108541542568) (lf 120956211937300) (lf 128108541542568) (lf 128108541542568)) (lf 3473749))) (node (node (node (lf 1335435) (lf 981879285692973100) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 927853680941187148) (lf 12416524455) (lf 12416524455)) (node (lf 130306960629901) (lf 127558584074344) (lf 130306960629901) (lf 130306960629901)) (node (lf 2007267) (lf 120957017243680) (lf 2007267) (lf 2007267))) (node (node (lf 42334217707533) (lf 1144034160575987719) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318323159184) (lf 1135026961187029076) (lf 97318323159184) (lf 97318323159184)) (node (lf 12544308434414017740820) (lf 7231862344203410636812) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 69826975096895) (lf 990899682509619256) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 83418980840616371656237060) (lf 138546787287068) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1531963) (lf 1022407284762116108) (lf 1531963) (lf 1531963)) (node (lf 120960776274080) (lf 140752253468686) (lf 120960776274080) (lf 120960776274080)) (node (lf 3309861) (lf 127558113624158) (lf 3309861) (lf 3309861))) (node (node (lf 12819112079) (lf 9372080991117006307372) (lf 12819112079) (lf 12819112079)) (node (lf 127008023060679) (lf 1022431474957811738) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958125) (lf 972880883672088598) (lf 1958125) (lf 1958125)) (lf 3244383))) (node (node (node (lf 319495) (lf 102263507550266) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 125358016593996) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 1022431477910601798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566549) (lf 1153049058962374692) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731956875) (lf 16912449541) (lf 9731956875) (lf 9731956875)) (node (lf 12148170899) (lf 9298140915524447191126) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 140750105968652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3187075) (lf 140750777450566) (lf 3187075) (lf 3187075))) (node (node (lf 14429642899) (lf 139646433361948) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021037) (lf 1022398488803180558) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307766132901) (lf 7969714097152671875092) (lf 130307766132901) (lf 130307766132901)) (lf 3309881)) (node (node (lf 1319057) (lf 1144013269855010868) (lf 1319057) (lf 1319057)) (node (lf 7047028805) (lf 124805307940896) (lf 7047028805) (lf 7047028805)) (node (lf 7584194605) (lf 1153018271965249562) (lf 7584194605) (lf 7584194605)) (lf 3391851))) (node (node (node (lf 1384583) (lf 113258624057422) (lf 1384583) (lf 1384583)) (node (lf 103915728511141) (lf 1144027563506171982) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843434573) (lf 127558584336488) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577781975) (lf 882808892869345328) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715087) (lf 837768490630152220) (lf 10805715087) (lf 10805715087)) (node (lf 101716973625493) (lf 9371972930014716657754) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388194831515674) (lf 7010429358823966933006) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260685) (lf 140752253861950) (lf 3260685) (lf 3260685))) (node (node (lf 12416393367) (lf 918828889500385324) (lf 12416393367) (lf 12416393367)) (node (lf 4228325409) (lf 1022405086275698708) (lf 4228325409) (lf 4228325409)) (node (lf 9076870068535266394310) (lf 1153022669609173012) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227975)) (node (node (lf 125905424130211) (lf 139650057355316) (lf 125905424130211) (lf 125905424130211)) (node (lf 5302231115) (lf 140754334023716) (lf 5302231115) (lf 5302231115)) (node (lf 7584211023) (lf 1153012774809681952) (lf 7584211023) (lf 7584211023)) (lf 3449251)))) (node (node (node (node (lf 548875) (lf 5637373959) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 981886980865081402) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386436) (lf 140754334122032) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974965) (lf 7674728328156437577760) (lf 974965) (lf 974965))) (node (node (lf 13624254603) (lf 117656804786262) (lf 13624254603) (lf 13624254603)) (node (lf 4228210703) (lf 138552290541646) (lf 4228210703) (lf 4228210703)) (node (lf 6107603027) (lf 1153003977374351372) (lf 6107603027) (lf 6107603027)) (node (lf 141304224653533) (lf 1153040263674527792) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14161207443) (lf 981897974504865820) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287270054) (lf 138553901154406) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1576329145188270158) (lf 7231979438893234110478) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3391773) (lf 140752253927494) (lf 3391773) (lf 3391773))) (node (node (lf 981886983751221386) (lf 119858310889516) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 918844288368394372) (lf 1022435872735952918) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108407095464) (lf 1153049057888632852) (lf 128108407095464) (lf 128108407095464)) (lf 3178841))) (node (node (node (lf 1597603) (lf 11543085063) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 963882476215369804) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 1022424880303865918) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023651) (lf 1153049058693939232) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 15301910628) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879645328) (lf 1144039658134208596) (lf 11879645328) (lf 11879645328)) (node (lf 48934106488855) (lf 7674638245168773726220) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544365527102) (lf 990910677626060856) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 98966046916740) (lf 14362001436) (lf 98966046916740) (lf 98966046916740)) (node (lf 11585104749883086422042) (lf 1022418279878557708) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859683) (lf 846759203250028564) (lf 1859683) (lf 1859683)) (lf 3375405)) (node (node (lf 12819030159) (lf 112162266251316) (lf 12819030159) (lf 12819030159)) (node (lf 127008023109831) (lf 1044959918455324698) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941675) (lf 1153025968278323222) (lf 1941675) (lf 1941675)) (lf 3514795))) (node (node (node (lf 1368199) (lf 12482723845) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 13691125836) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967751) (lf 1044959921408114758) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852433461) (lf 1153018272770555942) (lf 7852433461) (lf 7852433461))) (node (node (lf 1187857) (lf 17046683653) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 9371972927815693402198) (lf 12550824099) (lf 12550824099)) (node (lf 48934106603545) (lf 1153025967607234572) (lf 48934106603545) (lf 48934106603545)) (node (lf 3449251) (lf 140751985410136) (lf 3449251) (lf 3449251))) (node (node (lf 1677910037) (lf 9371756731943835041836) (lf 1677910037) (lf 1677910037)) (node (lf 138551150198956) (lf 1022408384407977998) (lf 138551150198956) (lf 138551150198956)) (node (lf 9003074085041039229092) (lf 990882087907393556) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473723)) (node (node (lf 11208532131) (lf 9298122882434240004148) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 1022408385884373028) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 120958896783386) (lf 8389501005) (lf 8389501005)) (lf 3285391))) (node (node (node (lf 1384581) (lf 13825064967) (lf 1384581) (lf 1384581)) (node (lf 130304812916909) (lf 963883577471844430) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843418185) (lf 17181728862) (lf 62127843418185) (lf 62127843418185)) (node (lf 1040507) (lf 103365904941104) (lf 1040507) (lf 1040507))) (node (node (lf 11879456909) (lf 98963563118620) (lf 11879456909) (lf 11879456909)) (node (lf 134702859460757) (lf 9371981937213971415130) (lf 134702859460757) (lf 134702859460757)) (node (lf 1126020867820241098) (lf 1153003977508569102) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3244303) (lf 7674737355146901635140) (lf 3244303) (lf 3244303))) (node (node (lf 14563877013) (lf 7896134299634698403884) (lf 14563877013) (lf 14563877013)) (node (lf 175926021652512) (lf 1022424877485293588) (lf 175926021652512) (lf 175926021652512)) (node (lf 1908841) (lf 120958896734228) (lf 1908841) (lf 1908841)) (lf 3440973)) (node (node (lf 99517413531813) (lf 112162668904506) (lf 99517413531813) (lf 99517413531813)) (node (lf 6107521091) (lf 1022424878693253158) (lf 6107521091) (lf 6107521091)) (node (lf 909415) (lf 990888685782564896) (lf 909415) (lf 909415)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 229381) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 126456320278586) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531337228) (lf 124809335210040) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974947) (lf 1153029267484344352) (lf 974947) (lf 974947))) (node (node (lf 11476885643) (lf 14362402902) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567661961230) (lf 1026938369496236116) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 14430134419) (lf 1153006176397639692) (lf 14430134419) (lf 14430134419)) (node (lf 139104664395965) (lf 1044931877553291312) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1220629) (lf 1135020364117164060) (lf 1220629) (lf 1220629)) (node (lf 1107989973884518550) (lf 17046683760) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 17248788689) (lf 7305793436785970806798) (lf 17248788689) (lf 17248788689)) (node (lf 3178785) (lf 1153040265822011472) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 1035922479812231212) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878649892996) (lf 140752723296278) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 892971) (lf 1153009475603660822) (lf 892971) (lf 892971)) (lf 3342681))) (node (node (node (lf 303109) (lf 963869285229969460) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 8486466156383682871372) (lf 1400875) (lf 1400875)) (node (lf 52232238784587) (lf 1022425980218163268) (lf 52232238784587) (lf 52232238784587)) (node (lf 2056403) (lf 990888686051000356) (lf 2056403) (lf 2056403))) (node (node (lf 112711552868493) (lf 15436128358) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557187619) (lf 1144040757645852756) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748167) (lf 990893082486964236) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153061709118619886) (lf 140749837156408) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10256777027746147745798) (lf 14630469660) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916399583387) (lf 1022425976460066828) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892579) (lf 846761402273316884) (lf 1892579) (lf 1892579)) (lf 3506477)) (node (node (lf 104464343318670) (lf 8412643138097551884340) (lf 104464343318670) (lf 104464343318670)) (node (lf 8486466157489772093574) (lf 1022413883174158368) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859787) (lf 140747555454998) (lf 1859787) (lf 1859787)) (lf 3457381))) (node (node (node (lf 335889) (lf 13691297868) (lf 335889) (lf 335889)) (node (lf 11068532859376786292748) (lf 9372081008709192351820) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 131405532684431) (lf 124808529166416) (lf 131405532684431) (lf 131405532684431)) (node (lf 138554908639412) (lf 1153025969352065062) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 5435957263) (lf 1144052852877934716) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 14362214486) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384969) (lf 990906276626694156) (lf 14564384969) (lf 14564384969)) (node (lf 3178761) (lf 17181409374) (lf 3178761) (lf 3178761))) (node (node (lf 2214797333) (lf 8043618180232095678508) (lf 2214797333) (lf 2214797333)) (node (lf 8523341883) (lf 1022425976594284558) (lf 8523341883) (lf 8523341883)) (node (lf 57731273252903) (lf 7010555462912068419604) (lf 57731273252903) (lf 57731273252903)) (lf 3375425)) (node (node (lf 1351717) (lf 9371927873127721943092) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 1022425978070679588) (lf 14027399365) (lf 14027399365)) (node (lf 15906676941) (lf 1153035864151556122) (lf 15906676941) (lf 15906676941)) (lf 3457393))) (node (node (node (lf 1646737) (lf 1144027563506122757) (lf 1646737) (lf 1646737)) (node (lf 130304812884109) (lf 981897975981359182) (lf 130304812884109) (lf 130304812884109)) (node (lf 101553901283135817486237712) (lf 7010402336126691033100) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2089211) (lf 8560145030894435418160) (lf 2089211) (lf 2089211))) (node (node (lf 14027202705) (lf 102260219002908) (lf 14027202705) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 138553095848026) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126020317460381850) (lf 990879888481452046) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195157) (lf 990906280384790596) (lf 3195157) (lf 3195157))) (node (node (lf 7969822190145161576596) (lf 9298086849239174463532) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4765294659) (lf 124809334915092) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243913) (lf 7305766418486741418004) (lf 62129454243913) (lf 62129454243913)) (lf 3359055)) (node (node (lf 6641602578041397330052) (lf 8043708259921224646714) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698520779) (lf 140752723427366) (lf 14698520779) (lf 14698520779)) (node (lf 17114718439) (lf 1153022670414479392) (lf 17114718439) (lf 17114718439)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 810742499852582956) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 139650460008506) (lf 7046832169) (lf 7046832169)) (node (lf 114912724033677) (lf 124807724630084) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 990906277968871456) (lf 811059) (lf 811059))) (node (node (lf 24740957888523) (lf 14630469637) (lf 24740957888523) (lf 24740957888523)) (node (lf 7583703085) (lf 1144031961552699476) (lf 7583703085) (lf 7583703085)) (node (lf 48933972254741) (lf 7010483400919983849484) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445872513900345000124) (lf 990896383974686776) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 46732801187861) (lf 125351037141020) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405154423310975000) (lf 1022398488668962828) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14564335777) (lf 1153030365788028942) (lf 14564335777) (lf 14564335777)) (node (lf 3326241) (lf 140751447769168) (lf 3326241) (lf 3326241))) (node (node (lf 10805797007) (lf 1135001672419770412) (lf 10805797007) (lf 10805797007)) (node (lf 98531217785703672605851654) (lf 1022413882771505178) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811083) (lf 1153018271696814102) (lf 811083) (lf 811083)) (lf 3473755))) (node (node (node (lf 1351813) (lf 12080685108) (lf 1351813) (lf 1351813)) (node (lf 11611234467) (lf 8486484170782192386124) (lf 11611234467) (lf 11611234467)) (node (lf 52232238784527) (lf 124807723860036) (lf 52232238784527) (lf 52232238784527)) (node (lf 1728691) (lf 140750106165284) (lf 1728691) (lf 1728691))) (node (node (lf 918828891648401540) (lf 917511) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11289668610479358230546) (lf 17046683732) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 135804116066455) (lf 972880883000999948) (lf 135804116066455) (lf 135804116066455)) (node (lf 1148555360443678910) (lf 1044942878306795588) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1253527) (lf 15435874332) (lf 1253527) (lf 1253527)) (node (lf 9224218816401005428890) (lf 124803965763596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280644) (lf 6051252713483388846100) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162419)) (node (node (lf 2214830105) (lf 9371873829932193398836) (lf 2214830105) (lf 2214830105)) (node (lf 5973286983) (lf 1022425977802244128) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 990879889286758426) (lf 1941613) (lf 1941613)) (lf 3457383))) (node (node (node (lf 598057) (lf 1144026464464650316) (lf 598057) (lf 598057)) (node (lf 103915728511147) (lf 1035941170838667342) (lf 103915728511147) (lf 103915728511147)) (node (lf 1071971074416656526) (lf 124809066037336) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7986798679) (lf 990893084902883376) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288604689) (lf 1035922479140667420) (lf 3288604689) (lf 3288604689)) (node (lf 11363716797751741415444) (lf 9372081014206750490710) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 52232909840411) (lf 140752253452300) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 990906279982137406) (lf 3293449) (lf 3293449))) (node (node (lf 5972959257) (lf 7600977387255553949740) (lf 5972959257) (lf 5972959257)) (node (lf 17114325179) (lf 124809334865934) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777095) (lf 8560081965106489327636) (lf 131407277777095) (lf 131407277777095)) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 9371981916323250487348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638077641) (lf 124809335046180) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 1153049058291286042) (lf 15906480301) (lf 15906480301)) (lf 3359091))) (node (node (node (lf 7379454317793767374980) (lf 125353251864660) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486540) (lf 125358150811726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448525) (lf 639588119208902668) (lf 14027448525) (lf 14027448525)) (node (lf 1711436586065756268) (lf 1153029268558086192) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1812111379) (lf 112155823800348) (lf 1812111379) (lf 1812111379)) (node (lf 12819308695) (lf 9298194966416557129828) (lf 12819308695) (lf 12819308695)) (node (lf 16980353229) (lf 1153012773601722382) (lf 16980353229) (lf 16980353229)) (node (lf 3162391) (lf 8560262135479863541828) (lf 3162391) (lf 3162391))) (node (node (lf 10404224881745549475850) (lf 94565516869676) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 13624729795) (lf 140754333892628) (lf 13624729795) (lf 13624729795)) (node (lf 13282128667113555558440) (lf 1153029266679037972) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3244369)) (node (node (lf 8412526040113757855876) (lf 102262098264122) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13893197963) (lf 936845486160740400) (lf 13893197963) (lf 13893197963)) (node (lf 62129856913489) (lf 972880884343177248) (lf 62129856913489) (lf 62129856913489)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p29057 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ce38b86eb8fd21baa563c7e50e3529ee53d9073158d29ee282850914f51df63be90838fd61b8a840c14b062541fe079807ea0fb1b8c3f58700a0f701840ef90798e461b6226ac4d50dbb018436e8794916722cc36d50778f2622ce3f2877e916322c4459807ea0eb05d403f47a18cba141424884e30f421ebc3a88805065a167435850738a0e29ca838c23b065941be0a9816109693e1679e86471f0941b6196875309d141ae2498381076141a610b81dca0cf174434247538ea61d7c3d1478d8fce1e32832c0f700fd3e0e339817d1f05418e3af87528f7f1f643df5061853a0a5a3fdc7fb0e921aae33786ab0c360ca282fcf750fd916ae2d585a706c63cba82ec67b0d3a18ac19c505b8b8e3fa23bbc7fd0eed3f6e2998fdaa0b3196c2f586a88ab30e6c2ac50578ae2181a82ac2310649414e3fe8756a0a30fcc214504f87b601fa826c6dd00c13cd633d85bb048a091c79a504b845e16323a3c7ab0e8d41262b1858a8dab1b543975047888e1aa23e4c7c90b49411627d869f0c5213ba821c6630d6d404633d863f059e0b4480884f6a083126401847ef8cf613c431f83408d9b1b343f7503f88ce182a3cdc2c91fc5111e33887fb0ffe1b5436687ed0f36111c2ca8684a07b05e481947998ffa1e627b8c67b031a100c7b8903c8d5f19bc357503d8cf6091c0c6833ea07717c435750398cda174414e868506e240de3f787f10eb13e1e33687fb0ffe1b5436687ed0f363e1a81ac247030a40061ae9000a06719ec164835d067540c62da902ca05f052c0da42ad9f861cea154c2ad00ea0aa2816c67b06be3cba815c67b06be1afa814c67b03123d02813c66b02960c5a812c66b062d13260a584c3899218c426143fb87fe0fec018467f8cde19fc7f090238cde196c2f586aa8abb14cc2ae50218a6e17e41d786670ad93fbe1f98feea03f191c4e2501d8b9e1a263238688a03708a4111854ea03314dc29d820a8f8b1b543e285a48d0f1a1c2d287ed0ffa1f1239bc7730f5e1cda368c6d10f41405e283866f202a19fc3f686d50f321fec7b050158a0e0fb42f8866f0c1e184c3548f7309c1404e3f8879aa0231004018500f84823f4633d82c91fa140361fc83f50061402e3548f739ee61e6a804c0990706044c0185007868e177413d5005854a181a2adc5710ab51ef63de8800a00714e429d8030a00319ec16483409fff197428486a89ffb1fd43b8c7d90ee13fee27f85db0d413fe62e3846707ce02a42094ff78c0e3fd63f787f10fa51b1e36386eb01893fce79c87d09fe3171c7ee86070e761ff43e84fef8bbe3e827f6c5e51fd719bc3554fe9854a182a7f3c5350ca217542a74fe59c1a35f40cb8cce9fc719ac0a583109fc33f0c3fd47bd8fce1ef27efc23d05253f7611c829f05251f1e3e385a49fb70e6c2ae4fd988ca182a7ebc2811fab03bc1574fd38b4a1e7c3ec87c89fa30d7419c4f6b9ed61ac2223c67109c2184c34142878b2e168c3058287088d3f362d885a71f993f3e249866b0296132a354c66f0d513f36328854e9f97138420987990ffa1db27e4c17506493f1e11e82a105253f163cc8fc38ffa1fb239ec7d90e793f0639e87d910051b763e786dc821f0b34320810f06213efe1bc83b29f7b013c2b0820a9f7700fc11181cf03f502e601d826d01713ee637b8fb78fd61c627dac49309e1042608581090c813ece16183389f630f4422784889f5f18cc31f84c09c330efc1e48e189f5b14dc2b285bc9f57073c0fc4fa980a20dfc1f983b09f4f013c11f820a9c4714d429c83909c2b0894111827a9c1f383c70a83c31c453e965df83bd1781383e1e583c71c1d3e8e1e783d108513e8633d82410b793e7e2fc8f9d87e616f27cdc04f044e01fa094c10702513e66083816d02513e5e71786031c493e5613682b09f2709cc7c74f919f1e02ec2ef827a9f1f00ec05c47238fd61c8a7c6c00f000a0004030839d0dae1d963f487649f17121403f4f898fda1a1a7c3c4e309ca184c7c2c5950d0d3e0e197862109cd1b3e0ed86ce9f0319d42ea86510d393dfe1ef807e8b27164c34387ed0daa1d243ef83290b42188a2c9c5930b2e188c1948f7d8fc21f9c3a64f7b820a04ba7adc6791eb51b3e1c4864b015214c42a287b50d9e3de6399876f1ea2168c20a47cb8ee6169436887ca9eef060c0c380309e87124c33c8f4309ee10041d94f758ffa1d227b9c6cd0ffd3dc631f84f69e673ccc27b4f6f875200c27a8c5d31ea13db6337835b0be608f43578f6b9eae0cb27a6c5310c9a17347a64f69829613127b3c1bd018206da7b2c2c305ed153629a854c9ec719ac3204f618cde17c41f686a90c3213823aec80706e21b4e369875c9ebf0b243204f378cde3cda7aec67909263d6e1fe84ee9eb319242e886809ea719ec16483388e9719bc7a986d50fda3d2c3a586cd0ffe1ab4357860f0b221a027a5c32b0c2a3d2a7abc7ff1eab1fc43a54f538cde1d243fd832b0c361ab27a8c0a904b13d3e15a83289e9b076c2a24f4b865a165c3404f4987b616327a3c66f0f321e6c36a86cd0fda1ffc33f85910d513d1637587e90ef53d0e1fe8f41892613da79fc5a50ffe1f1e3f887c69e7b19c424784e09e771d5c79cc7fd0ff53cde2f983590d5d3cd627a8f338932126c0184f3186fe0ee2797c6650d7d161e0398079056116162c2807d0b0d) (ReplayFast.packedGroup 6 0xec2875c68120be0caa874c7710f0d431627f90c4a1cf17dc33083d321cb0f842b350e38ada159c114858ea1c3404c27050df8baa194434d50cb8baa432a343c3e70d0d4376241852ca1b708d42c450d9846a163286bc16d02593e462e58f90a1ab11fc869c4ff0a5543463ff90131e79433e2e88680958f404c3668ac6a19b04dc37f86caa19719442a650c58bb61a6a851c5ad0d3541c623f83f308b141b629f906989421e243dc50678b9e1a02822c3fd09f613ba821c5fb20853fc61f584e09fbb13e427746878cda08f434341ff845607fa7e5c3ed09c13ede24984ee9f230e2429f4f85846616327c1c2390f59116e2d9845a9ed30de41da4f618d8a1b2a79ec3eb1e793d2e02490c4816300cc0584f438ce641b2143c5f5050d3cce3388fca8b2719b42c94dc187d63e0a3d0c6730f412b1e3368f848ffb0a7c7f847f18cf23cca3f4c03b1f211f9e3368f4a8ab3197c2ac47e58cf241123f1c0511e851f7e2838f608fb319ac7b447d78ce637023e7c0451f6d1f361188ac68f9319bc85147c38ce641c23ddc03720d11ed633690668f6717a47ee432d8ce60cb229fc5310a7d048601a812083bf00dc0ef41dd806e07721c5c039071502be01980ae815700cc05540ad806602b209bc045026d04ee022813a8273011409c4135808a04d2092c0350249031602180c48407011c1014127806a049a0f0c03703c1048e01a8122873f01241cf43a180920e821cec04907391ab633786ac8e631fc4398470f8fe21c3a3d7c7f10f651b7e3fe86de8f031ff43dd47638f9e1d8a392c7cf0e491b9e3e786e68de31f3c37847698f9e1e023b3c7cf0ed11b263f286c88ec31f943b047038fca1c0a37cc7e50df11d7e3f287668e871d7c3a147398ebe1ce238ac75f0e291e263d787888ee71ebc3b947138f5e1c4a3d6c7d90f911eae3ec87d68e831f9c3a047858fce1e123d2c7e70f691d563aa87ac8f2f1d543e147838eaa1e5a3b5c7550f051cfe3aa876a8e5b1eac39647278f561c9a15fc7e9057d1b163f486c48e571fa43d246e18fd21caa311c7e30c451b7e3ef86228b4b1f342d242bf8e7e0afa030c6e100c11b6636f80608daf1b6403046cb8dae0182009c6cb00251b263648012a1930e242e5864b082a027414081d70a893dae1ad85f30cde05f411e8f6a8ab7178c299855aa07719bc81d43298ce60ca2198c67306610cae339832a865f19cc19746858cda1a12358c66f0d61139633884e489d319c427444e18ce21382271c67109c5139e33884e68a8314c42a045438a62150a2a2c5310a891b3e2e986cea1670144859506b80a241aa821c6772085431e1128fbc817303bc05c501b8a6a406a7dfc0511f7d401e12090069ff719d47fd4fff8be23ffa7a0c6791e813ed633c8fb49f6719ec7d94fab84463eaa7ccc03d1f3104a601e81289f27022c7c9420b809e082a1dac05107690ee602883b8876701441d943b180a20ec21dbc051076d3cc60288f308d7719dc35d46b98cee1ae235ec6770d791ade33b86b68d7f19dc35f4f2f8cee3cba0fcc03f03f113ce33c84f289e319e427843418cf60d0227bc67909ed13be33c84ee89eb19e427a469f8cea1a7a05ec03b017902ee01d80ba83ab14ec0ea43858a720e12097c03d025d04ae01e812a819b012c066456d8a6e15b27bdc03d1ef502fe01d80be825b00f40964131807a04c22a7c5350a9d154e29a85528ad714dc2b545698a6e15a22b3c5370acd07de01f81f683ff00fc0ff41fb807e07ea0fec03f03f90e460208390871f01041c7439580820e521c9c04107250e5e0208396867319ec19c433b8cf60cea19ec67b06790cfe33d833e9eb319b47ac45518a6a15422aac5350aa91a8e33a86a28d4319d4350469d8cea1a7234dc6750d3535de01f8d76a033013c80c4e238082388a362c6c50025431607183bd2119430e150829d133d43061508b14a17f0ed429c83810c8142f63208115216d42ee2dc8247048a190485cc495092e00c285bc5b90b6e026c80150b59c0e3a741b58e70a1670dfc1d94de19c6a0da46f050b18b9a076c12950af85920d7481350ad80a2130a57fc5310a662bfa75bceb706d638b256ac65b0cba2b52855c1a70a59395e68a828b1cad42a66e38193196535ee6b381911b99332e6658d7b032e382a64ac191032e32527e1cd87032e336a6bbc067004207ea673cce71af210f46bb47498cda3f0a36ac6d50e913e263368f88a14f19142e486818cda1a0239ac7d90e69429671f8d7505ae3a72829c3ed1e793d3e0ca8b9a8e77414c39d4f3b9e760dba341c66d0d05370611e8f4e994b352c65281951b81428e248850509c53f0e34087fb9f861fea3bcc7d90ef136ee28286a89923324464e81951b7532460c88197192142863fc86d306d9427e25b8640a13b1ed43f38732a1270a748494f7d9efa188a84dc7fd0e7542661078bf4a113422403040b180c24224058509780d601bc15350959eea1d5a849c23905254246164830ea11f14f472147b78fb21eda363c0430d8d1b6e3f286db00c11c7e3c181c30eaa1c7a846c47b116722cc030507980c241e40ee508b897606e283fc78f0dff1fa437f4ac782e241fa3f5c1c3158e1c0a3c8c7910def1fac37b5089a1061b627dbc0fd026d1b8e7db86e2a10f01340278316a10b19343f0c7e70fc2188a3c9c7e50f25)) (q (ReplayFast.packedGroup 6 0xdac602527b978a2cf40cb819316ee49545d5527982ea01fc118822d04f949de1058312a4eb061c0c19002a4e708b40fd52719002408a937cbcb18360dac606526d989a317c2578b92a4d70894105411982320ae416d5269820e022c80151258ca21a8a824c655224933be1ea9048897f011425f8cee8dbb1b74268475f879210ec1ce875f08e9499e7dd925f24cb17642a6504984524122931c379072549860b484bb1a2b0f4c26d4d0b87fa117a25fc4bf19f2011c67f830b0606345468583651a12089407982ae897f011c67f830b060634541b38d0a897b12f425f8640a4bf073c0fb525d859219a4188525b83f63eec1178568a4b30b3c1228338a4af1554117854ca4ab05bc0945253809a012c0dd524d8312404492652518312493e1fb84f909e549360c4924b0681404631f9010a49716ec12282470fe1492611a81710649491e1a291448ab314cc2ac52459f8a139a921d0131f9549063408fc51f9548fe36691dca47b17ec797523b8fea1eac302502b8bf640aa808c4f708064042877d0ef1fd548e61d78667098136ee32e8dbaa46f43bc7ff523584120c4a919c6691ebd48c681481890b760d027cfc5371f3d3d7e33d8f5ea45f418c4038feaa45b082c187522b8ae2178c8025229831240ca913c5fb08b148967f5859d0651488e1528252a00b171c802522185523a4290fc1c509b214b290ec2a9054a3a5290dc7c50e5d43760e390dca4331edc3cf52178ee61ee290ac5e524270d5c8de5095a12a0db2908c6770cca1ba2907c7730fb548361b186bea4170a941b6520984760ca2903c6690c8148162fb920386c63cba828c47f20a148061618f6505e205b409547af8f5e1f4a8ffc5710a7d47f62e18684a24b176489251378cf644da09ec02b004a04f48c451fb821247d28fcc2d703b947de8f886ca8867169c2d9842c885710cc2d6842a8837109c20d85bc8e3f038438f8474a3eb05ac09551f38bb2153a7cec393071e175c7ce51f18dfe04d28f7c03301ba1b2a8f6c5af0b7610ba8f5c0ff0322048a8f4c6550aa9118639f870888b7116c23051e78bee1afa8afc07922bd479633291e0a0f7169c2d9842e8dc315c456946c7806e15dc2b8907a8407021c36341df8dae1b2c39186e103be15c410151e3820a04aa8f0c3630d753fde2e18ff6a3bf0f0436d51dd8b8644a28edc6650d821aea211c5ad0b7609ea20cc5dd0ca61a8a18ac419084616f2186c3150c660c328ecc15b01fa12bc09b51d788a203328eac11101160cd40c751d38222190237ec0fd02451ba6160864080bb017402c805f03ba1c9c37e86e923a3048400680aaa39f041c09551cd8a920e4a8e5c66b0989472604580baa38f1bfc3e746ed8106031405690830dd94716090916b026d470e16680308d573ce47ba86aaa3831d643ab8f551e721aaa8dfc63d0c5e0c4a8dec67323761eb43a788030d5546ee30b861f23733fac8dbcf57065146d61fe84f69edf42e48c484c1028e3dba8d9c22b03f53fde7fb8680a2d30fec8b451b1845a07e28d7c1512342040c377904f8e0604da4e2c041209d1936325864d138946b632e91ab8be63faa8d4c6710cde2be28d3c61b0651469606a80d31bd9468e0b682e30649468604380c4a33f038406b8cf29a9b1c0c09a4479806a00e401b8d4c88e711cc02c84789ed719742828f6aa33b17242f9823d0e91466e1e48c58a33307241014bf398922fcc2ab8c60a32f1c9c36c5195971a464e2568c56a32308f4196518f80ea01cc192518d89221234554473b8e760db28c5c9e70c9e2afa8c4d0b90989461e31f84c4a30b08f414b4f69879e3da28c1c23f0b7946060e481dca2ff09a40fc517d8d1619448bdc393085145e607482a68f171c543c55175848245d43be517782de04c2581cabb14a2278c58186cf134145d6315833ea2e73f8434251719fc21a0a8b7c0ed017d45b62fc82090ad945ae37b8700a2d317e42de51678ca60d14161869d0b5e0cfa8b2c11f05b5458e32f8fdaa2ab0b241af91550d7144ee2e5913aa2c30ad4195515f80e60aba8aec3eb0829456e08f84a6a2b342ec19c477d8bba0d1c34e40af81ba11f43be80aea2af173c34246b98cca0d7c35c51558b6a0d028a9c1d705bd45462ee869ca29f01cc095514d82f208dc19f514b8bf2199c1d78566a2930f842c7454183b619342a051478c8e1a0a8a2c6530d39450e165820aa2831954320513f8b9217444c9513d891e138a89dc3890a8944e60fa82f6a26f0b0c85d8fb288930fb42fa8448a26b199c320513388fe44c61f990fb8bf243ea897c5d7225b19542a6512b811200c23d0c17d0f4144a63248680a24f1744129512583ea153a891c2c306753e1e7c386ac9f0717d47c151218ade15a288fc6490d0544763238ab88dbf1b7c3f6511b8db61bba88cc491091e2a623a1c7430c45445e2b7854ea22b01dc1c85113853a39ba888c3ab006109d613a85bca21f1bdc36b510d83ea442e2ec8554a213175c1c95107868a1a8a882c48d0941440e120833891670b0c3204477916611da880c2411f6543fe0468f8ea1e3123c8784fdd87ee3f7287ec4f90a5543ee1d78458a1f30df41c750f78cc217dc35b4f479e8e13842ca859b21eb1a047f086a8a1e3191c5638f4709c21ffc878475f8ebe1dfa879cf3909c243c62cd86a8a1df3f8434050ed86f2) (ReplayFast.packedGroup 6 0x9a45dd89b713834a3461349b79662065c5b6452f8bba16e40ec827f24e60b9c29786270d3a1a8c29a853909fe144c1ca89b71806308407083e317d2308c93982e7045a00fc191807f20322dac01a89d90166400c07d82d302be270408692ad221e057c092849f183d300e00e806301752dae2d885b708b22daa4e0c5b10b6e116493982e705a608b401f863b0c7a0c8c03f80cf01ca02cc80180fb022a0c0c93889d913822dae5b58b78938300d482686fb0242049424f8b92936f18bc31d84c10b6216dc22c8b6717822efc5e1929713822f1a297c5dd0c4e076434e86a30b72145c29789b704f62d861739272936f17740ec86270d461a7428b852f02da16e4118832505ce3f5a297c62f0c7614dc29c89b707660ee41e98c030bba16e40ec8e2304fe14dc29c89b707660f3c1e983bb00ee0ee431386a31e9614bc045927113b212a45dd8c2116c203848bd8b6ca4e3011c0218b4e8a5f14dc29c83b300ee14ba8bdc03502ae1b7436d849f1efb1c6c5c981c29e9702240664e238a6e14e44db83b3186b01f403b82ae98070c0c26249b78b6216dc4db823108be2fd607482ae936f177431381d90d4616e44db827e97d330841e583c918c127664ec8c0904222fd24ecc21f042a2fa24dbc5b10b6e117c488c0e5011214be27f80ba83b316c42db85b90a6a14dc29c85dd069214bc0ec89b702ea2444349851d256a2a5c8c7832500ce01bc1068231044e49e494489d90766117c1c98089085202ea4eccc650b6e16c422c8b6b189627646334bf3a09a2f8638e81c293b34a3460283c113b22f043018be093b3012401a815713b2037c82680fd09622f96382813697c310ec01a853717c22ed45f481571e952dae29b8b7b16e62dac5b4860316e22f8621d85571505244629789b702ea0d2493985b10b6e16e429a85370a72189c2ee869b218a14448bb8395256a2a5c8c7832500ce01bc93c80bb0112117c1d9891097272ef40c88ba292232df42d885b708b214d45f28c4318e231446378c5b0a7a10ec48849b7936e07645e583490a5e463c95a89b72512189c8628b7d17262f7e9468c709727065c95391c916852d866308b751752064494649b78a5e0d2431d85370a7226dc54b87d907692a5e03d8a96945f180c60249d993b23e64942803b01162e44026810d200527665d58b9103223dec5bb49b7869214bc95a81d90d263174317863b098226dc29b853b13b22f245df8bc7095628bc2ab8bb514bb089c1054a2f8a6e2b4a4ecc52f06924ad434981d924e6057c633928718ca2f7c62583cd04da00dc10d80490956301406f86cb0dfe04e41b48b9105fe30ca4dbd28d18da313c255892e83b314bc1a383490b6216dc31d85370a72189c2ee81710dc6276451786930d824ad419287d900fa08c411383b508b207646298c5f18c2300c5f98c490c0610ec54141d982e20c9429c807d0b6e14d48bd85b10b6e14e429b8171064a01f41da845924e6388c9448c55136e07644e08c4a945f177431389d9069214bc0b886e324e60d1c31785b10b6e14d429c869b218a13ec1ca92890d6e318c52e8b6108b228bc62b8c3916e6311c24f84ab152a2a7c2838a5896c314dc29c83b5152f01f41924a5d8c761f62517c5350a720e542d8862f0d6e16dc31d8459098226dc0ec8c51138310ec2558a5883b314d429c839508f22de46268be102b601240ec84af172606940d18c3516c210f44f9835714cd07661e48a2f13822a5c52c81d908d21b724dbca5d136e30fc24f8b78936f10ec25589b694bb2dc424f8c36936f14d44d98a25121a4a545354911936e297408f891093b3148428a869a8dc7148c28c869a8a5f1b8c1a383490c4e17744ec869b09f616c431786b7037a4a8c2978c7093bb2494552817d140127663718347069216dc31d86930d8213bc29b85350b0a06f42978c668c9b05ac098452f8a5e14dc946927d13b219347be8a1713ba2c4457582b502fa047c1ab832b03321c4c3a84f7da35215c457889e114322c5c24782b506ae196c3f0927093b346a429785350a6e285457e89d915c62c1c15a817d0c9e123c1ab865b1efa0caa93ec5350a6e2ae460dcaad0ae22aca60bc155095a2ec609b907f09a11d7e255875e8dc71b8c60b8c1a8dc74adc37192a917621a4c946927d25092ec65be926f251a09b40cb8b428dc74adc1a492a902ba1b8c349928d17622eac95dc107025d2ec60c9927d16791b8e1a4862704924314098812f00e6009408380bb17622d0c0c980d9010a02ac37181c2a56f4adc5e54c178d26305a95cc3d725254ade3498bc4a56b14d429b82350b1601ec19252738a6a14ec93952a9a5464aa2959c45107654ac67dd91bea55f054409b52ad809201145c552ab86d62ff2954cc670d2631c2953c19117614a96317863b09894a8e29a85370b094a86197929f8b46139a94ec5350a7608bc0fd529b845e09f2836c5cb071241b294ccc43093e318a94bcbbd093e2f0a94ac11f07122dba949c5350a720e4a948c41d07ae0e42947c229061d49a601e9268a4ef14dc29d9276a51b14d429b928b927a25142b8893ea51305b4098491f8a6a14dc49189210ae2247a477c5350a6e23bc476857111d54a1e5e28b3d032e064c5bb8f9917554a1659e819716ed4a0e60c836b181149f6136927ca50314d429c927f87b20e4a93ecbc5182e))) (q (q (ReplayFast.packedGroup 6 0x403a272c50709c94e361fb84fd09e548be1ab817d245e0cb29c5cf730d614e262c8859723714e1e1ac85f3270b08f435587ed1fd61ffc7aa83290c2a1a0a83ac23120e94e0e115826905614e06119858e85d305b41745333871e4ccc1c9537f8792038c365537d81e202fa9bdc3dd09b54de62ed86a285d30ba4977512d83ee44b40fc53778ac60eca9bac43f08e94dce25584d2a6e303bc9a0536f81a2020c21f92e11e8a11d29b6c0f1084247229b5c5a70b6a09ea9b4c37b071d4d9e07580cc9eff08cc7bf53658132025c2de5363880e4c2a9b0c55f089e0eca994c0f126514d7e162803083171fc40c58030916719ec459535d87ce103a9adc2a5219e4d667fa860aa6af0a84303535587a20eca7cecf9d071d04d637586ff018a003409a53538bd20a5a9a8c3f70bb613bc9a7c6290d4544962ea9124a69b3ecc329934b8b5e1a8a7ced1ed1f394cf699e8428a69307ac0ea5109a21210ba8ffc5c123fd4d1e0b5812b239e042c27a53458c560c429a1c0ed2683022c7c7533f816a026e121809aa67b177c7c7842a9c6b076c71a533b834213ca97ec3c306ee10ec97e46fd829e1bf27d4c45b1ed24c2c7d485f908bd4ce61c7930b06f6116299bc3b125ce0ed28e9c11323a54cd604180d101594cce2eb854ea60b0ddc982533188764c12997c03907864132996c3d300fd4b7e04392dea64f00cc0708151264d1e56826879509a54cae2038474a653107c05d51c789a2471c3c75327808a47da8ebc0eb23ad4a56078929485071bbc8d0427984f216bc14153258e32070a991c4a9026d4c8623083a0a39b00b48e652d183224b42229c17308a5481e015820b059a481a98fc17525ed4c760ca9306a6370f6c1c9531987aa0ed2932c1f724ca07ea98bc3d909b54c560769313884a02ea988c17507c2136a987c0ed01754c360768f8ea2830b048a0530b86f20f3c1c7530981ba10340565307810a02b2982c3bd07391fae0a887eb026d4c0e11a807ea6030344206843f0dd94bfe04180d10189240604492fe8e3f0f0c206819712061c7c2818900a5ff039405d52fd89620e7297dc30105f2190297cc3c308e94bde11a8324a5eb041c96651df8092477a979c017003e01fa978c015003a01fa977c10902554bb61de843b08e93f5e8418fd6a5d70dec1c852e9884a0e3a973c5f90ad1435e17190d6a3d7055c8f552e585c63e62046c08d011e16f2827c0fd209d4b8e2a48390a5c310fc06251cd87b6473292fc22324bd4b7e21e80c485cf00d4173439f86ee155c1cf52dd81ca3e3a229c03b01da01fa226c44d08a616f296dc5fb0d7d4b661aa87d6a5af0d5c11d86aa88330d2420c445786fa0e5222ac45508ae16f296ac0ff05ae0482969c02f0756082a12dc07900f6158c2c6425184a2165c12d52d182a2040c3f581348f23048c3c884d0a59f00a406652cd82de04aa965c235045a153a7bfc0f71efd4b26105802701990ba61749288a58f09ec14080ef01754b162578b949c2b385410552a98122400a8d7c0d3235d30469548c10a587034c5ad52978c062f0248fc49f123d4a160b18b80a3c72d9c0ad8bc2a32f1bc40625099829e03f409a4bcf8c5e18f40d381a3062d2e863d5879e970f14dc93e8389149e2d4e2b88a4c93834a1462083c318b123be5e7909917c514be0af815716e90b9e82686fb024507660ec82e7252e4af45a9863d0b720764477833f0a7214d42ee86270d4614bc1c992a304d227046138ba117a6307c29e8a1502fa13ec5714b5391de4a5c0ec89c116632e840c98b3091df07642dc85dd11de2d4c140822b04fd2d4e2ee81d911de01d431391970d4523be2ee862703b21a8c17388ef00c6465c032801f0bba189c0ec85b90c7a14d429d8281256e07ea477c5350bba189c0ec82e70b7218f429d91e311de01cc0778b8691df17740ec86270d4614bc2dc88ef00fe2d4c8cbc4ff23912fee8e386ca96a705342ee81d905ce14e429a86270a5e0e4c95192970b7223bc31e853b050207ec16982f3020e05bc80180911822309c60f8b3118462d4c1e682210072036402192a691df00fc01d82808a5f4a8c94b82e70bba189c0ec86a30b7218f429a853b00d201c403b807b00fa0eec5fd91e30a5e23bc5c3c28103f6473c17948ef84d249a431e862705e2309c60892a911dd14be8f18249184e3044110815d258609a404591c924d22f4c8018425084214bc954810d183e30845c3853d01c201148cb52c3a39e26da8f1c5b90c7a14d429d862704fe09ec93491e297f74a5c17381d918222fec0ec92971382474403d82e70c4e18f45d08193166209a417881309383076495189c0a583036495fc08501554af66088bfb86d62fea8d9c5350a7646ca95bc12b05e54ad607180d516b5478e17981fa8dc314d429b8ad70dc22b320b1c16323c54aa65b682d717a54a9e8268745063d4a5e2ee862703b21a74351851b17750b9e29a85370b0a0b9a3afc3770ebd4a5621080baa50f14d429c8b6a979f086c10a8bcea32f465c0f0528587960f1c61c5079839241e28e8cb6d03222e828bdc16d239d0b9e2ee862703b21a74351851b05cd443e06c80e116713f5e37b91d085cf17740ec85b905ce09ec1408e2384623f525f4c02502552dae212839485cf177431381d90d3a1a8c28b82e68a5f00d401c8b6e85cf49cc17381d90a5e) (ReplayFast.packedGroup 6 0x15020ffc10f068e0d1434986c113ce2c5c4d28b0712960a940ed811f2226161c09881ff1a9d444e6ae8e37025e00ac0fe4ea786ce37ba0f8d3b109dd079e7578d65093e3a9a087c35303e21944360810f224a4de427d85172746079a83dc48f09cd3ef6026804b0371079e1a985d50ca2079c1618fb3067616d42dd81811f7a19a4586845924bd3ef6900803f05860aa47d985bb0b6a14d4459908722b212741c0845920f626945488fbd14a941ee15489a127ba444a7dec2a508ce39aa586d30b0a9a277e1ea8fcc83cf1754328835324b24f249ec90f903ce3d4c2da933924bd079e29a9232821f0d4c34981e7021d1fbe07b82b08b07160c115854e87070e0c24e41e783121fbc2dd84f2821f0d1c15483450d261b042ea865106a619ec087900102f2060409781e70cd619a47de89df20f62c349e4854d1f9a00bc98c83e1231a116a586cf69161a116c1ec918d833e149a83dc53308fe46a458b89a512962be452a85e30b8e4f8a586c535161a16f41f99338961b3ea496e819f20f6149c1c793df005e4f6a4efcb0d1286266c4ef811f054a35727dec5350bfa16f41f28fbd22a72be4548850315b93ef68a9918d13ce252c7de8af8a2a727445648933091e3ef68a984e883cf40040c2818105920d1c1a285d50ca214d433d90871ebe3ef4017849d204e08240f3410f859214d42da85bb048a0cdc12393c927b2043c335866927b63da496593e108b211fc8d48b17134a252c57c8b1114aa178c2e3853327c702a41f5921aa7c34f24020925300620e3492fd1a9162e26944a58af924be2a429eeca8d15ea140c56c52cb828a4f74186525f962229542e385e907da14cc054921a9e67171c05484671e65043e02082c90cf6421c7af90bb06fa12740a2810f062e463c7cd9257838a06d2804c38f1f9b495c2c6854c9f7b175432893c9008214d432091d320120df42de849d25960c3c92f8fbd1f994b2e32885d5259607dc1928fcd02863ef418b53df89b605a40ba830ca7b34f2403e83db27b14f763189289060a04529edd01b04154f660fb854e83e307c49ebc3530d864f467a985b51e5d4f362e3825683cf0b2484385351ebe4a3c24a803f24be00c4187831703ce4f420f8c6c306a64f3412081f103121fbc92983410a36493431981b7002a01ac81580cc83e34f341a181f0a7ab406c7a4c54f1e9215529e9c5d904ce153c2aa83db1f0907c636183530cc20d4c16486c30cca07c4120900102f2479c9e98a8ea51f153c2aa83db1e92436494753d38bb22bdc4f28949091e0fb4327811f09ce1e743d187850e2a129c0cd8387013a154413e8c351f0907c60f581f104160c3c18b93d1827e0c929e7c59509cd4f3636183530cc24f340c4925306a2493432a807100de010401f858d0aa54f36361835322814f2e03c822702560bd28a0c6610cf60b24332902d0b5616d4800818106a219548a0922d093a3f8c170854f0aaa0f6c86c522d8caa00bc1be91e924ae0b849165153823e193c3ce87a30f0a1d0438a84a703320e1c1b391530aa94f262aa925703ed4f1e7458d5d093e39ea9e2c65d153516961f585a50f5a418c3cf8dc0a1c336ec248850521c21ffa9e1c08b01794f0680287c50fa14de627f9378a56f0b0c95b53bf8ca64964161910106764ade95b81071eca46c417952b7858648040fc8079045a4ada9dec56f0c0d43ae85387ed1eea3ce432285c921d60cb430d859d1fd54eee0c98370a64f17a499353b989e213cc24d93b7880600c29dac20903a9100624c840109dd4ece0f481d487f719a40a583af21f6132c8b6849707f54ec631d85bc9f17121c7c553af8c8a2af29d6c2350b1d4e9e4ff892302fa2a8a36ac5c1274e1b5490453ab853a4ea611c90b08d731ae42da935ea74f076c11d9222a72f1fb42ce9396a74b124c3ec53a384823d4a82bc2a120ad4e862f78571264d4e7e2498fdc8ebb17cc150875d0d5d1f962f485f315751a8635085ad0fc94dd633785f3047a0d6c3d6874f0f3e0cc431084e6a4370a7c11c921b04ad417e013823f258d41762ee824120b93d6611c829f1eb242c439c87f88faf44a482f87d694bf2a841f68a5ea4130ad4904504f829e413a363c5790d8d45a629b9168a2b319ec8ac517d8bb645f285dc67b217542fe02890be9e670fac799537387924dd29adc3bf26e544163239104a6af170c9ad53278b864d5a3f5c1030fd5481e80c9206a377040c993413d80da04f22ccc59923751ff62f487fca6a313f49a852d582b24b5296fc0d725bd4b8606b92e0873f0f1c1cf51418a6a45027dec2291f794b2607492c88ddb034437651f9843247e29c1c0ef27054dde1ea9376a6c30f549b0539d87be3e129a6c34526994cfe1fc933ea5c70f6c97152e987b24ba28c0c20f23014b060c992c08ab317b42ac5175868e45d28b6c66922d945fe115917ea34b035c8d2519f81c6467a89fc5c3227d1f3e0a787cea5bb022496e526382d6473a25fc043097d48f61e792629e9703947a551e786c648f2330c66123cd443632a910ca1db0f3c8764fbf879e3efa7d5c03f1f5542561509094a1430a8485091dca6bf0d7c7a942c7858e4d7a9cdc3291eea1d5c9ccc2a106d91e460ad8790a12b0d5484a92d8a72f3dd41945145869245129cac66523a54e4e17a8163062545c68b88feaa7231b34341538f868e)) (q (ReplayFast.packedGroup 6 0x199416492db068226ec0bc93f2a12b062436a507386be440281bd0cf206e482a818c6d327313886818851b0a2e3882818cf190a46389a7dcd0730385382e1b2836b1c153e767dc81c29abf00d401c84a693cb18a47df854c8aa3175c2a8475982f21b5616490308c1b0d7c9e8438d84824d7a0efc3cb2235043e4f28b1703be043c50f8b1b09fe176c3ac918b13ce0ad44a5811f0a9e183436a8af91abe1d3c3a6873d0e820b740eb84ff06aa0e3446888d506aa08f42f4829304024fe411f82cb03a9357e96c89e68dab047c15a848f0daa0cbc8b085a309ce1e743d187410e2a0b6c3adc36703311b56247874d0ea21e143688713094e139c0cd838707ca0274218460d93ca0a8458b454f82fa501c57c438d934a08ec2e389e70bb619d490486d50e9e2c1c39a87ab0a6a194412993cd071a075c04e854f0aaa15bc1ed86070c1a17842f384651f3a2a423acc9e5162e077c58d84ff021e287c329841926f21d6c57c89a5054a252c46888d505520d543ac93f9058a3f74927863102f250743a787350e7a357a3adc9e5162e077c58d84ff08322694152810f143e08ec2ed894b091e05f4a0e85c70e9e1d4439a87ab0da24f34273809d0eb5077e4f2940513ce252c08f8a55021e287c8c588d3119e0a8415a85c506aa08f42f4909525b20c6c18e874f0e9a1cd439e87ab0e824f9c14991850c0e182c16e81c901ae11bc0ef5425821204baa0ac3fd09e5501608789e5143e505452a894b280a13eca0b8af8a80b2794a0a8a55129610644d282a52809508e233935ca433192c2e292191f2117fe1c4864b0a620fac2e287b70ee21eb47c885ff081d50860be941ca83f1e8c831941d86aa4642a0dc14b0365485e90b915ca80b02a415494051961505e1aa823d282d506626687d8a82f05f4a0187538ea60cb2a0ac9e50d85504e249864082ef13640bb438d805e0e349e45411a0263d54a07c4e7281b168c196540b8116063aa04c3930855501e0bc924ea80b02fc8b780bd00e60094045812b0fa91d6618c82e30eb14a863cc8f752541500e0be93bea80303843f553ffa3a6063a9fec73504ad4fe692784011eed3f6618082e88eb70f942cd8fd9085d1d66152823b06da1d6c3ac87351eaa4f3419681951ab94e6e0c88dcaa243065425349e5821e1b044f28a1d162a268c152836305520d541a78e649dd317a439e87ab0f66448480249e58d82043c7748a1d0ce62c544f2864f056a0d8c7978661218217845878355047a425496c853306321d3c3a6873d05260804186814b15b6123432f87e09dd31b049fc8673162a19941b191e70b563cbc3308a8f21821784587939b06aa08f42998b050b0a17042b890571dd21f4c3e887c72136110414b53fb8e7a1eac149860722430804890539b858219540fa928ea08308f49cd4183a49e3f740c3818320814ece16293b2a7f31b0450e53f7846e1eb29fac3d9071d4fce24783ed09cd4ece11f93b2a7bb0fcc9ee53ed87da3d0a13cc03f007609e2204c4090c1547a68f493ed0a9d4fc62428392a7df443482493ed87b60e3a9f5c47f27d30fcc21751398caa44e29f3c0a90ba6095a9f2c35d2201339e6b78cc1032e38020ffc231054d043e08781ff19ce1b048604ce786be339a73bc24105860d0c19f4ce79cee440412086c1059219941a0866125b64f9c8af8c3520aa0c3c11282af04164b2407b802f0766252495d8a8f27ca339a9f3d2bb1aae25249f2c11f13c944061a19100a7c70fb4274503f8bce40fa9f0c2010f6539de1af8e76a7bb11fc22f4e779cee4f42925d24b20220cfa9ecc4f109e618fc2dd833e9cef39dc0c493d89cef1b0415490c30d824f6419986612282161473b9113962a444c58253d98d824f629edc3410b6a16ec35f863109ed4f661a893d7858640c61af90310681151632583890a8a4efe247934aa763047c6b741ff83fe4e3c36153938f6e1dc4864534b87d6139a99cc08d01754b1e963808b050148663d786068a8b48642a252cb81de02fa92fc5a70b6610a21bdc37b072948ce2ed9050a353195c736518da6960cfa6f0c5e90c0d07fe08781ff1bc145660f68030a1cb02a46554df19be237a27a9d3c927b20e3a6f8ccab0326370a6f0c2a906ba195c7324d5f8b8e08e43d982530402075c9c941ff83fe0d143614ba180c21dac23a4b01815232c257fc54f0aa60f3c1bc85d7071d1f566f78d5d0322371232bc29d054226820ffc3510d26043c154835d162e26941528e72821f07fc08786c127ad043e0ff8353274607fc087865727ad0eb602883ad0061195e1a98f53048e0b2419d93bf24b2060432b8b17160e2694588854113cd195e2da82a903fa0d4c33490870cae0c440ce8b07134a279c0ed8de08caf19a454b918f275a159c2b4820706060c9403681c5006206e41d580cc8b0f136c68a90e483ff043c0ff85870faa0d0c12083530cc2195c33291e720023cbc2f085b11ebe122c58a818902f22bdc5828b0f151e0fb42e090571742139a4cfc5b309ed1f5615490c305920d4c8f386611e5e2bfc2c285b50bc20d040bc81890faa267c5798b0115161734338848f07da08e47e984e68fab0d448ac85130a362c1488985c10c96181c7468df10faa0d9c3d28e610a7e0b8c24f8d5ea2b32c1474991138ae22c3a6a7c0f12681161e0ff86c28a8317042b8922b0f5e) (ReplayFast.packedGroup 6 0x525aa56c5b30861525e33985f3047a1eb2868d4970e991ca63c187288d6343443585243a95a141c92151458bba4512350c4fb0d4152c683188070ea21b4424885050d62166c27454af8c3a139a4dcc5f1137152b62f885070d61428e27884f30c52428aa55c1791e8152a613581750a5109ae294937b0a55097612e826b0b79529e266852ca94b058c26254a384720a7c9f351598caa4562a50d38921dd527e39181dc84ab08e414f8254a26b14dc89a549d8c4a1312a4dc4fd291b523434d54999fc2429aa49c01f2925525e3a082d8a92b170c340549380ca04b236fc5310dbe429aa48c11f1b0d523e020803b086144d62499134a91b18a4277529f847a1f12198d29f0661522e95d812f05a20cea7d9c3451f6616bc92354898312404491854878be63dce3e48f731b7552163298345226d520e9b2818ea90314dc2c28c70a8ff35d495d8dd0a80b19a4a02547d81164c3aa3dd0b9098d46e61ad85f3047a46e2271cf7309c55196a3285b31f6d1f162fa83e70f89482e1f6920aa8f316d413f53b788024edc277455d8bd61572a3bd259041551d63fb911ea2530ad436f9128a8e717043d652c9844a4b22a38cf3928c5470e16591c28e970d5c3a544f5817a4f0c04784f4a8df06247da546da5ae1cba8acd1e922b142ce26583d3216551ae79c872ea8d300fc01e82f6a8cf17c41f391bca8cb198c35f546386b246aaa30c6d1100a3faaa2fc0bd2786091c80053f7a6161322864c7710f6e14c42e593f72191402e8058f3ca0a7141c82946238cde188a878c50521e151762f986aaa8b7516c3ff91aaa8b73d54a0e54598bca170c87754578f7a1572912c74d2449188e2cc86230fc2418c912c801244916662d08598a487490c3ff5455837206d404880cca2e317cc1ac9170a8a73b3c760849f1ae951462e890eea89f13142618495076551367a581b2854f0894153544b8cc61aeaa24ce2b1b16065c66f544785423a52a22c35f0d75510e1ec90df07251af61b186bc85b70b6c1a053db86c206249ed5441868e4e8aa1fc2f105d20bda9ffd36527fd440e1a39102a87b1ce43d1543b8766130a6f0c2a11bc10e5e1ec83968f971f2c9ae5439854217a430551e9808200fc2aa5159a2b247a2a1bc363029606e26fdcc9d1bfa10346fd54358a264e92a19c3f7085d4ff61208f66a19f1744867829d04724ff43fa41498292125c08a54318cd642026e4c36b1b9150be34393f2a85b18bc164835d200206148438181200542ee33590baa857059c82a5429847250a2890c7ed0f324efc24787f30f0a1fd43b89120a8530a749f35121a24245729f8c42f27e210c2a13c5b70c81501e1ae924c8cfb0f343ca42db84820d42087c10f0cfa0b6c36154058bf2159a9f0c5a10c3e0ca29e8ce030a363b4219ec341067a0b0c1a853bb8d12397a9d8c3cb0db54e660ca8ca2a6df0e249ae4f6783124002343c1792001080e06b847504061dea14cc04700860a6216dc10f05b63d9c1aa86470d061fb47ba936f15e208f4a0e832902f2187c9278a4f0d0e479c544536fa2c625129afc3e70f591a1e2e785f50d0d482e2fa87ac9ecf043c16d83550c8e170c34087f90da61fb47ba87f50e7a0d8c79785e1054250748c2837102f23d9a0efd1a102ba077a904c17d27e5462e11d82a50f864eec9e651639eea1e64247817d281d45860bc9160a283013c028856ca06f16ec13e4ea783ae075216dc10f0c8e0b6c50c88bd118219941af92db151240dc4ce90cf0fda1e64753875927e540de16488c1117a0904880834113c205e488f87ed0f324fcc753d24d15e1279603e820a91471fcc34146c7853a263216dc10f0c8e0b6c36383630cc2285c2f188a312b60a9486793570fea119439a86651e5e4b6c2d385b313f608e423393cd13de027427c842e91470b6c3638661142e178c2e186470cfa1a043fa87ab0cca4b6c4fd82a120ae4c9c3058a150ade119c82489ef135213e492792bb11f20d349d846c785b6170c3238a11091e1a043fa87ed0f561e641b18661142e178c2e1866525b627ec1f68fcb09ce140c0bc8f2f1412169c817814b264e415c29084c30ade28544f284c485bf0e2425342dba12a0b6c363835f06320b7a344cea71ce50b7e2f485c30d121fd43d5873d0cfa228c4c782df0cca0b249f0830e914719842e186890fda1e643fa87ab0cfa123c33293d10daa4b6c0bc84e707da25d4542922b228229fa363c2db06be1b1c3f687990fee1c4c3fa87ab0f7e1cf418c85e911461994164830f25b6080453c8fe30cc22b148b18aea9147462c99385e90b860a8430583cb0eb2123c9df84e709c6168c1f688a3023e06640cd836726de0a5a451d1e712291b1e2e1868885b742542e186470cfa482416d898f219e40dc3fa83530f56199496d8a790bce0b7e1a9866127a22bac82b914115c50b6e45185c30c8e092412082c906be0d04880893702f22754340811f0fea1fcc3fb87ab0e821c4c16d82df033207340e081bf0cc22bac3639326a413170c323848f0d021fd43f687ab24120d7c33087990b8619f42f4866527a21b5496d817909ce0fb4542914120ae29fa904c35f0c8e170c34087ed0f32462c12487f90da61fcc3a087f50f56123c33086650daa4b6c0bc84e707da21bc542891505424c9c08f837305be0b6c0e081bf056e1b1a8c5d1010482)))) (q (q (q (ReplayFast.packedGroup 6 0x1dcc3bb87db050d1ece2f284a30caa194c32186290c4a1ecc40188010ffe1edc3c286cd20da3d6c7ee90a714a625241c48f910ade15c41988b0f15b617e42468567094e48f4782851b0a2e384c685819712023342836c4a30ca6429c547458185ca1a9425186550ca618947ef87f50fda1edc79c9059161641b452783891f2215bc2c08a890bf2159c91e86c31e0916060c68af10ca62c5417284a305a618a42c0506d831a2bc47f7c6291fb93f7e3298b150f83429c25145818be2172433785311fba293c4a2838907ce40743fa87ed0f6e1dc49af8f3922763e449ae841520b2072c10d83cb0b0202a4a4f87c09dd317e41fe86550c5218941d790fb24720f7487147b386b21aba0c6c2e50946194c31386250f66063455e8b150b8217948368adb0cba14146dd900b1006294c39e87ab20e62c3c2fc90c106b23784774856f134615a47f782011fbe2872839c4a30b82415a836c4a30ca6063458a85c105ca2af435286c30f660cc48368a5322662c3c32d8de11fe6518a836c48f0946195432186290c4a0e2483684cd247213042c2923d1e0d0cc62b7857122962c3a0c6c2e50f66128c16986430b9241cc85387f50f5643c484783312222063481c93a114994446527838922422512198d08f0f660b9489983310bd617945854331a11e1ecc89982e5094641cc85387ed1e721a9432986c306622c2c721c65b28c50cc61ac84a3214e1fb479c91331eea1e643f987850fea1eac24785c90a62195432186290cfe1f642668de10662128450b853d06ba42bc72191011f55423e172907321e2128c85387ed1eea3ce43cc87f50f56123c2e487b30a620b4c32186270c4a2b5c84785e506b2415c1988ad3141217e47748fef131143c632e90f0a11f2b5c0c68a38a0e70b941ac864305ca1ecc25185c922e219fc9e28ab3207317e432a86290c4a48e41d784d721c50cc61ad94971fd61abc30d84df06611ece32984a305ca1ecc81c835720e62a3c283903b0ffe404c9048948a0e7128c17283570c86467281cc357157a298c283949920751ece17284a30ca641cc17284a30ca61ecc547850720720b941ac903a8f67172480b90a7151227ec3fa87ed0bca1cf479c8dbb14e20d748579101040225d41ac87b2a0e72af453185c9202d40e63ff901320a52c162f286ae959b123c92042ad847a0a8485382ad052d267e2b885588e533fd4833424d9ffa508a0c6c7f30f0a1fd43b887b7091e172433683890bfe44ec7c8915d094e12840e5857d0af609340ad81dd0e52134a0c5c18d0412062a176c4a31d763b74176908e85cb2c1458b86531636128c46988cf11aa0b9450f48d5854217a433685c10a620d5411e90a70fea1fb43fc873d0f561eb47ba86d31fbe4614a1c8de1283a0db41b8821501ae10e42bd91a102ba446a172c35d160a2c5c15085e90ca62c6c25185c111aa234436186430c561894926910115f22694154823926ae39c474a8ff7159a119417285010ae22a44188830f07e62c440a2899e960b128c32991e5021e2af455c90a70fea0d8c3d5866127422aca566c66d0a62482c3fa90a6933f17e4104845f08b2032c88844a3960a19544cf89950ba254443f68f750fea128c5838aad0cda189411c8acd15c640e4a228a14a0730d549f0920b23ce29fa566c655127a19544cf89952a221fd439a862928523f74523499faa221fb47ba865509462c1c556862920e6285449e8355283a458c0bc899f15c5128e32a83590be6545450a8aad160a190c314835d220224f44ca8683219e514481c87f3032e186432e87850946506456655158caa2c143fd8aaca88b1a940879444aa27190c877499f933e480aa88cb050c861a0aa87c3d5045e163aa86d3bf1f8a40723fdc5f3047a0d6c3fd9146aa1718a43ec55098092011c2ae55078752132aa82c3572a073fac7f0cfe1228d3d5ea318f5728394e2e2f885070d512c1632a865316091f26282938b0f9153c61f694f0aa031a94a7fc10f23c953f63fa87ab264d53ee352810ea9f315c458254f788b253d61e983b4a9e70a8481f4ff59fea50e2981c3df260553c62f890e0a9df0a9481f475d86b21d72a76c65d28c553ae1c48d7ea9d31b4ca73c2a106e12b1e3578ac70ffd53960b9807f07a60f7422d54e3a74a1402a70c3a308b5537e36090c4a9bb009c015818ea9b70ebc5865079841e41e2a6cc26d26e1535e32091d309d6063aa6ac3d90082012c0749074a9a73a3c6b0849f1cfd3a961b48ea4a9a312e422d54cf81de0ac27bcc0a90ba63de2a66c10f21890cfe05e93c3048e0cfaa65c02500e604b2a64c4910a063f2a844d0892581520629a9480a6e7035c9b9413d80ca04f289ac679226944ee325913a8abb196c2ae542d8b7250b27c8c64b1f214ebe32593aea76b0b2c9da505d868e417286cc3e121b1526e360949aa3ef011c8fb54c79f86389aa4dc4fb29361a6ca4686250b661adaa4dc5a70b5a1adc31884ee8b430fdc2ed949a865f1e743d187e120c6168419754c588ca10baa5dc07b2975530e32990c4a98343a420a4ac9891e123456454bf8baa47a2a5ec49307fa3d7491c851121f51f2e1f387caa97701cc24454b9870e15bc86551c581fa4712a5bc23d065140fe2e2903ea96b26448a289d6a93b13ec249949d0d452ec60aa8bb088db11b4222535f8b9e4d7aa59c5310b96) (ReplayFast.packedGroup 6 0x2674a208b15088e1aba3a6c35d0d762c5c1ac82d915e2151c544850704920a741548e748d7b124432e92428adb0a7473c4547928a151c8008241133a091c1ae82450d762c5c16c8af1118222f41548359053a39d42828e7315ae19ac81785151edd151e1ae86bb162e17cc16c8af102f20d642a38b150d863b9c45d8f730fda2b5c79c90230a0244cc585454786ba1aec58b835928822674154829d1cca0d144f08ab92576047c6ab44f38c9e459216cc8c1117a501c16c84fb162a286427887fb157113c655c94ff162d0b6635e8b1705b213cc7da84f1249e50542d6840315ae2ae4314849b149e2a242848fff0ffe1b3480e8b150d46151c4ce8945015202f466d454795720d244a289e1025e524216cc6bd162e062450c8357080222f446081871eee062450c91c302f246444a2818914321af458b874f0e9a418c39a8741100e408c5858669041215b4437831920462c2c9da81d7041208f48d585470c1e186c4ce82d927662782437c30f03560c4a2b6c6bd162e16ec7db91ad15ad151e2a38679276a075c7a88a4f273e3e7c56b8fff1511151e10486690b4e16bc2b68569276a151ca8746bd8d4a21bc45f85b30d7922fe35284ef157218c408791e08d771a9433286ba9177447434148b9832e32ea35dcb170d7621be0878ab890b712449f147db85ba1d0491247cb87a20ed22f6c65f0bd91f0633c942709ed188e246865d0c451ece1ff80cb08c51ec61ab85050cba12440be84e9296250323bbc53128e51dbe1b1944a8e93171c9e045938c3a184430b861f0b25162e29b85350b150b3e3a482cf0c2a46da167cfeb0c1e1d220e5c6d1100a1e8c83181ca848b0b3c12283408bdb17b47ed46df8d22445c30346a78922141432e8f4689cb0fb427246559e723fb2329c08b0061173633c94128acf188430c861306ae4e24a5093970d01156e1fb84fd2675133e0da80910371128e052803f007a0bd2250c0a5287d11a611193ca882f011c83c424d8a6209321bdc673253d0cc62d38458855b17a446a804305590bbe2dd842885db140c56642e59cfe14f471d41418c52189426c814109890a9e07482a685bf08249d942bf86ae43ba151c79921e50a6e1ac8ee4850f51c43f6424d8b9a3e0a0e5c3570395092e32e892e839b03bc8e441cb8d5e1ab42ce91a6831b123c16f418b8c521894265411d8a0e40ea080c389242e44ea052c18d05ca128c32980a5157a2ae455285e50eee04049e2865b15663ba408e87b30fa5047653182a1207e4e7c51941018946194c55e85c92a250296052818d0eee040453c82e515e21794251824b0b92190c853867f0fda2bac79c8feb0cba40e4562410185ca0d640c680a505ca0a1c2848ac50d4a195432986290c4a0404508814b215e0d7426586c319de48f41768eec8203092c3fd82e4814b18a47ee811d0946092c2e482e50c8618ac08084a9031602948368a290fea1fcc3f683890f6e1eac3c28f390a7e15f42bd81cb06a648c43fd89fa839721bc43585e51fd6186425084a702b61e5415184710c15029617281010316179425484a30496172432194bd214e1fd43f987ed0f6e1dc43c28f3903963fac33f8619149a22e445a893f07123e4425084a70afa15ec0ad879508e2029420b41cb84960404a5e818b050e0b94353835309461794321862b03961fec9188a168397429c3fa87bf0ae2156c1448ff6831704741728a891fbe52f43f68b0b1e72390a080c11d04960b94314810115120ff427b81890ff62862080c11d04960b9425186290c4a072c80e87f50f6e3e442b78571020229c456983fd0bf215a42b384f70756224c44b87fb03162822080c2e50cba190c12584a30cde123436f901d0fe61e141c484a702021fd43db913b039a441426785e50fda3ce47f58f910afa1cd4169835b057e1bd43908121294607720e5c11d04960b943148a2907fa13dc0c487fb13dd0476125828705ca128c3148509023a2b5c7ee824d1471047617282870a12128c1258629023a429c3fa81cb1fba40a45278a1907ce52ca0e5c62909ee05e4251824d094640a43e0835721d5047617282870a12092c1fb811d10ae216ca0387fb0f8104761fb865506f60f942d682e50be2128c12585c90d4a19bc298865305a60e2480e824d0fea22ec45f87b70ee24d7c7c8913b26ba10544a2821b0796072c23480a9133a0774864872305de1b5c361811d1afd092e143818d05ca1a9433784a30a6219543298629162a2bdc2e085e51fba294c1c48331151e119c2848adb28461f2c3b78773046e1e943ed913b207e075c14d824b13461ec42d6840306f609f405d86c301e23bf23d8d029047a2872198c6530c523f7452988c9119a128c31283fd09ee0cc440187b71f2244ec2b7857103ae2c3c2fc85690ace0eac7bb81d327690cc67ee8a530bca2324466833115b619747f58353249a1e061ab8a1c8663179419894bd1f22486458787b10cb6408c3c082890ab516062c28f2c850f0634143865315ee0b942c085e509461ddca4c86ae8f671b34853477786b20b92143c2e50b02179425187b3050e1ddc12690a70fda3ce435783531fde28e442b885b29120d5c3e0424d8b820e24126901c8f8328249cf89ee8eef1ecc7ff87ff0d9a1f02143c2e50b021ecc32984a3050e3fbc52942878bca170433785310712119ca1187cb0eda)) (q (ReplayFast.packedGroup 6 0x43cc5f7820f17fa084402390d9006a2cd482f873aa237083c5fe90f317de445c5de8369185e0a2c0d68b54a22f30f4888c51b1885417e29a853b0492093c8d88bd49f2b09241d6420f841e2ef40798231055d083e7ca8b3521e62fbc87d804721b200d40ab905f032e2f541078bf29f2b08c40778f95183d44160cb81c2a1f730e407180d701ba2ff45aa8b3520da307a879c227203143661dd90d8a1d72e2429b8539077643647a88c41078230dc1da84a90f9d436629a853721b62702380c70105fe30bc31785b10d7e0d6460647018e024362871c4a90a6e14e425684b1187653d461b50d9a1322e22864c047042a1b5a85dc047008a2fbc1818b889337080418c899aa15f0eec7d883c1211f3b9461b50898c7a189c52f82f3236541ce06f80d506ca41ca83cc26d055141ce5de8c2f034e2d52836c089017141865b0927316de0b4c0cb81570241417e52f8c1ea0b30dac5de505181a6037c5a845ef845217ba81dc57105b140e601e853b0a7202440838030a05306bc08a40af8c0602ba80bc5350a72189c86283949fb73f6c5df4fef9fde0f341e58c529fdf466c6304fdf8a6a14e49484fdb976a155c5e44bf797ee31c27d8c3c7079a30ea5fbcbf70aae31427c8c2e3251106160c0818520053d8e1f08f4e9ddb058c7654b659dda065c0c98b649ea308d42f74f4f8466162a7a3c26d03fd2df694c8b7c9e3f2c945db824f17653c361458bb49e17043c5544eed9e9e2d9a774c2252031107e114820a8723107c1c84ee58a6e14e425d83b49d9714dc29d926b237d3af6065845e950f178c2f38a869d4f311c61b840d166d303616c850d181928be5178c669c8b18bc31d863d0c6a189c0d281a1217936de29a8539263532ee0878ac0981b520429b8c0d0ae22c42606c535160d2ade3018c0c956b2a7c533850315512a8695e8bba94bf14d429d8267045607e24cdc62f0c7a266a4d1cbc9252e2eda4cdc30f034a0c4a4a1c10f15751e9e2db85350b5214e41eb879b885e0e5239dcbbd166a2e8c06c815721111bb608692a88bdf0f7c2c544478b1a43641ef852c875b03cc0ff42478b86405a122d0590f7a157204fd0af06ba1e6c113814b0cd60b248438d25013e05d4122818503020eb4a3b8171064601eca1692310cf61f640a081b92312130ca2784952176073c2238451243e149c3488e4506a109161ae879b02da05d469290af044e19ac164908702960d041228149048e0eb2223c3b308aa06e21d6c66b04120eb4a3d409f9a4a42bc1ae879b044e19ac1649087064a521439d809f086e512c58d4437821e2af204fc66b06ba0b2491890af0f36089c1928d25210e50b405288b3226e42ec80081852172082439d8179092a122c17091010296027c8159203289616ac2d9810f251e44fc21b84470d0a1fb43cc8aa5269628ca223cf8b27e210b42898446886f3d2c9a080ed286d027e1ae814b059248c4857879b044e0c9433590871a4a029489b948505c650b485d90010e76080445981852172082404f81790916440418c84a908e61fd43f6873d0f3210dc494893b11ca191ca8693f304720a7486785ef0dda0a5221bc2d3086e14360878abe886f11cc3fb87130fda1e644a18501080e3e2c21b899b1b1a06646c2850d037e1e9c3d4c703027110de6d984371b6d11ce8a387b5130510de3f687990a1a1ea43b489a308e610dc2738af893470a841548d9e8a1b143c286843709cd266e07e814f0f9e1c0437b8125228e191c3fc86d3134a0a7466890ce9287362c6da8f2901fa053c3e787010e121bdc3aa81250a1e143465d9146813f05e42458943013e1fb24a1cab3228e268c589409fa2021e6404f8b132a022ad204fc09f15422adc273902b14bd027e323909b0f3212a4087944b13362bbc4a1829d0472433c89e907b27e6028c04f850f0b361ea48cb82949347043ca25473ba15e0d743cd8227064a1cec4d14e758d8614b239dd0af1a4a0294a16866b11660b241ae9087217640040c290b9041244043cd831904021cec4cc89810cb622ea4d1d0af1a4a19ac164835d210e4404a42879b0632080439d89a29c8b146c28081b90bbe11549648f4b04f9390e38281388a83271c55b8983157615045574e3b9d1239141278cd8848b091410542db85b60cea709c02f04120eca694cb4316fa065c5e54d2586ba1e6c18c8019215e089c105866100da0c948808201105a1cec4684cd1832e0dca39dc5f306b20a7439d909299773f149f94b17a3863d8a58ac6250c522332585cf191a4a10f47864af188fe116a56bcd2308863c2a55ccf1f1e2210f46944a8999b2375c0ca8d84949f019403484da949b0fb48704a1988023ddc9dc49e1847241824cec5d106b245cc8d549458312428a46ac5d903d6417a466c04d00a2132a434c86910ce00c2460c2011d4d22fe27c847f085522f62ef90509177191c8b8474d872a48f423f93eb25ba116a35dc3691d75112e1e88fb10912112c2de459d80a24cb22a3c5bb0b5e523a278c5dd0d45139675e8d6f093e3b2a223cfbf09850b6616c8944859f17cc16742d9888e286416c8af102fa13c41ab85470ea2418c36888070f622b5c16c8af102fa1394544859d149e500c55c459da266408c585454786ae0cb4195859d0c42186c7f594110ffd111e1ae86bb162e0b6457885471512141c2f983590e9a) (ReplayFast.packedGroup 6 0x1a043fa87b7207614fa02ec05d00860304002862f0b6216dc31d85350a6e2f1c5b38035076a117c5e08fbf01ae10fc5df8fa5178a4a045e184c102b612ac5358a6d0a5a2eec3498a730b92191485387f50f6e14fc2b88575211911de29a85390116109488a931287830134086800c876b3f7c5e241078a6a14dc5428a7f0ae215d423b405d800a0046083929300f604aa004c43f0886311a003c539000a14d41ca4005987a001c00283c1187100160028b6f076a2e8c97a805d002200145b780ab187e16c423285b708be30ec08380090c5e18ec29b8539026613141dc8c3726b61e3c37f8138876b00145b7816307690f0628b8c42876b30fc1da8c3b1712438c0818c430a2e30e41e48bb1021e1a9460f86930d850176002805d16dd0ed62898c42854f18bc31d804d00a2131a127c04b2255083e13e835083bb16a43138f910d39059e5f48f8e8157012c81c40838a6e14e43e5405d82a200460b18b88801330fc0028b6f007a16c42db85370a7212a487184ab171230dc02683b91d7a400a002c083182600145fe911720b1001e8888bbc800b001c0028009166a065c88b8bbc8013020c60980091336059a004c007000a1cec5c940078106304c08b821d04322ff48448bd4800b002461c8083182605640028b8901fa004459a805d0242001c0718ecb17f901760418c130a6a14ec16982d717aa307c13981fc802300145c480fd001230e40418c1302b214d406e800702420b4c16b92b117a9001e07e80451872020c6098159006a14dc29c86f50df61bfc82683bb077a30dc99183b4800b020c6098159000a1d140038bd505ae0c7a006c53b0a7200ec3294007801230e4107803500ba020c6098159000e2d5402186d72106001437d804d022e14d429d8539007e42245fe81dd05a6048407d800d01fe00c45d1808b166a02ac1248fab00210776041811721122ff429a8fbb00230a2c5f74007801230e410780050df6017402680831826056401a85350a760a9c5fe800717aa00fc3768ba301fe04841698fbb253a07f460f8bef1882092413990c9166a420c1e04007800a1bec1538bfd001230e4107805d009a020c6098159006a0b5c96a81211746001c00886ed0dae00ec3918b35049e0772153c0831826045c8448bd525aa06a45d1420f81ae03845aa81a31779001600490fb0009059e7748bee800b002461c805d0106304c0ac8035209a011c5f7800500fa4062002c035001230e402e808318260564826804316aa012461b80050dce1da429b8539076610d423d8475080e059c05589011669059e0218b55008e2fbc12482a5054e2ff202ec3bb07920ef48478c3a8013020c60981170c7a189c00482f521122ff41b58f468013020c6098009177a4aac02e8ba301fe020c6098159041e048437d8725022e42245ea85370a7649ac1548bef04924602004c083182614dc29d8009133649ac5f740098b122f5402e8ba301fe020c6098159041e048437d86e717fa002459a824f07810026004937d084230f2004cbfd0b122f5402e8ba301fe020c6098159041e048437d87250dee059c29b824903c246048fc8bef001223b42b985ef188115ce0418c1302b200d42b990730dad162602e8ba301fe020c6098159041e048437d86e7022e14d429d908903fa2ff412483c1166a09cc60f43c1810a036c055420f80ba2e8c0418c1302ce056408b80350c5e18ec31e86350a6a14dc29d85390c4e0b5c5ea8c1f007e42240fd929d1aee07f47dd827317fa01f4620824917de2cd406d8047257e1b9436d91df215e30dc95990bc80bb3d1c0418c1302b2045c02e80df01b2034c5fe8b3516aa422401d94d900961bb46088c3f1712438c8e2405d8106304c0ac80350a6e14ec1b58c1f17fa297ca6c926b17aa2cd45f782d703920aa4124805d082d059e29a8537041a088462083df0b11020e3809083041e059c5fe8f7d177a1fbc06f808302ae0f0439186f706d230bc60f83331ea24d047c9824903b22f541a682d30f7600440904f518782059c5fe8f7d177a307c1b48c2f0666037c3f781570e021bdc84185b90b522cd482f80ab1fae0034169906104fa0d2a041c0f101d62cd45aa905f010602aa0b3c20f02ce1fbc7a3cf4717791fbe1e0820f032e2cd49b68c3c82cf0f040b38b350e77536460f4167841e1c0484187ef02ce2d54041873b0155059e3f7816707821c0437b804b0122067c5de81571fae048412480fb212e400a3f7c7ef0781059e1e081670fdf03640688bbd033e2d520b3c2d324e62f541078f511882086c61f9055217600d40a6817502ce30ec7d88b8921c61e5239dc2490e750f0681487ef177a1c048418ba307822cd40ca90d917fa03fc37b812100aa3e5495f50298e02420c5d183c1166a065486c902917f9436606d905f257d40a63f78bbd05a605c482a47ef97460f0459a820f0e02420c960824920be2ff439dc2310fdd0f065d180ff2176083c38086f71efa2ef45c9815702420b4c9398bd507821cec10d8f5118810f0610785370a720eec02c8f51188242bc1e090eb186e1c141d986f1086a11448d08b549efb083c7a3c51918791cee10780f1183e1cec7a38bfc8e7700d45de815701be1b6c7be420f822e18ec31e853b0a7243cc5f7820f17fa445c5de8369185e0a2c5aa804b22361cec01d8089205200c239dd11b222e))) (q (q (ReplayFast.packedGroup 6 0x131e630821b17b90186058800502c23f7c7f780070a6a14e40308c53098e2dac0b68b3b239e2ea48dd8163171d131e03085ef1892001c00281611fbe314c0708c610a6a14e42978b75006a477c38d8395084a1cec59d42ed8dae420c3004061800a14d429c8701000a05847ef8007098e05840028fdf1fde02c417685ef0e5a15fc003815f06321f2c3f785750f2e1b5c03090830ed618044468b7122f62e92446cfdf11da05b4949888d239e01dc03e847d0c060abc5cf48ed96e610ec5bc47978afe001c0af83190aea01843b587968fdf4a1c00247cb82c200147ef8fef016217bc2bf800702be14d429c803500c21b6c3b5871b0e762dac3cbc0051fbe2ce459b92ed167d1cee88280068e5b15fc003815f063200147ef80410a6a14e4949839500d201ec212910f0aea1b5c03090830ed611d46238b390c0222345d38197015a4cd47c68b5b095e1bb45c6460183264c1a2bac035006e00cc2ba8b1e8aff1cec18192ac85cf064417344c7819e1b64887808926250bb60028535247a001c00281611fbe3164070815f1fde313c02482ed168200cc0088bf285db00149438160816300140b085350a7215fc05882ed16d62d02173c0ff05cd0bb600281610afe02c4003872d1fbe3fbc29a8539072a48f42038425166e2cec59c804901c213fc27c84c702c62c7c01a82ec898f2cdc0248b3b0c5e18ec2638b21095e22443ca457f8b7214d42d485370a7608342bf821f0442086c10a8bf917a22fac0fc8a5f1c2915fe60c821d043230245f18eed211102c6003872d000a05847ef8fef0afe004400380d9000a14d429c9293072a48f403b807d080e313c02480b1250609241584011800e00140cb819316f600445d7457f800e0364019872d000a05847ef8fef0a6a14e43f7857f16ea4a4c1ca923d00f6101c62491cf23be2ea437281930f9515fe00380d90066001429a928d032648f47ef85350a724a4c1ca807b080e13fc27c888d05da0124956816316e10bb629a853700c21e5426a876b0f2e11f423a860111da15fc5758b0f275e0bb2476d4f90ae2191c1768ae2911b2dcc8e78ba68fdf001c0cb928c8bdf17bc0024161800a4ae40b047cb815a4cd40428b5d01562ea23cdcb6111de2f5c2578303170515d65938b61165d058600285350a7216a40b085b70f350e4648d89210736242a0b0c005072215d462a8c2520f205823ddc3c908ea41dc26847a781be0364596474582be05445c7473b8092011c5f8472d82be057460a4723841a406447746d981c24b0a23bcbaf18b22e54a008c61258a313a0b0ca2f05b1001e002816108ee001c36c862f0b62069c29186bf0e451c967748bce8e4716dc29a85a90a721b0c0ec92dd0f351b6623b851b02c1001e003816108ee146c5af45759b6e00122b9c103176111de00380050a6a14e45a5931b257211dc29c8bc10ae60374592853516d62f122b9c5731dd215d45da804717922f041e58bb3043600dc39186d90e5a2ed45e4821b0a6a48f47ed91988e474a045e18155250915d65e48bc107962d9c2ba8b2501ba1c8c392815902b62ee4a6a8bc28e4b15cc5d98ee9176a011c5e4821b006e010429a85390dae420c3928b9b0e024c72392cee9176a012c29d853901221bb40188b8101f647da391c575179215cc2dc85350b5214dc4d18f1f04fa264c81d89968e03101c1ca46f79dd218bc31e83168de706b418b4575920210945e24573a57211dc52f8bba88ef268c16c4161979600140b08573250218bc2d885b70c7614d491e84c108b2314462d8c6318de10ec23b4573a5021492253cab718e10ed629d853900960224018863b0c7a068c0cf811482c34ae40024007800a14dc00384351f7e4a4c1eb8008820f2fdc4464007800e001495c8005018216c42db85ef08ba245202ec48d094d001e002805d000e041c9438bc4820f010c06085b10b6e14d429c8b2500662d940689281178a2eec5e18fdf0bde3e4470c8bc108ba2efc1ca931b177210f42038bc902c2041a003c05d018200142d885b7000e15d49408fdf0bde1174379857302c614fc00483b48dcf31c455b8c5a8ae7001406085750bde15cc37985b71fbe16c422e86e7000a3f7c9408701032a2cec59c86f7167d1c060028fdf25022dcc5bc8b750def10f423b46f38bde4a04317863b09811b9e59b819516e117be29a923c8ae700142ba8fdf174e03045d2843d174a16dc0028fdf0b6211749408ba90c5e18ec2608bad08ef12ac1da4007818200142d885b70a6e0e44003845f1f7d001e02e8005072211dc29a85390ae64a045b58bab0bde101c00345ef8dce311c62485ef1e8a4dca373cc5525be1bcc3b5937318b917be06b91a08ae714d429c8b6b18c911de1c88537086a3efc00443918a6a14e41eb839080bb030400285b10b6e14dc02e857301164ca422f8fbf001218bc2b983c10c7614dc00285b10b6e0304045932908be3efc2658477008217bc29b80051f7e4a0429f465398ca312c2588b908bdf16c42db80c108be18bc43281a1030a1afc61989f50b130d6c6064573800a15cc2bac7a7252515ce06080050b6216dc29b8fdf08be3efc2b980098012315c21e8c4c8ae7001494085371f7e18ec31784c1033a14fc1dac0050a36405c1da453fa4da14fc25584ad171514fe62484b1171d0ed629a853714d629b453985c90c8a) (ReplayFast.packedGroup 6 0x119401d80410e591c9616c85c30bca093c14f867f0c861c04a4a87f50f56182c232803b00821c9441c872d87ee10b42d78f668e4b20d438090f11a4a20da127c2d90cfe1c0437b881f049e48fc3ff424f8cfe1c0437b8725104e1cb44128fff049e2082396cd250e011c9633f87010dee208c8788d251049190e32186470c8a155443f4721906a3d6443f46f780d600ec01f806f0bbe0904379c2af04f919fe1ac888510ae19fc16c901d0fda3ce47f6865d0de519fe16c85c3059e1bdc1ac82d9108e40743f68f390fea1eac32385c30cfe3fb450b865d10920a84993903f0ade452c422470185b2170c16788508def0b642e18843059f0d6411e82ce8de734944494555807e01042eb85548ddb179430346d9808239ec3498e668daf39fc2068cb28ca7179480245ef8bb600ec02083f709fa10c22e6cd25111517261f590e08b130114866457f8a6242122bac5bf0b92170c8f488aa898f191c2e18acc894f35249cc8dbe88ef177c13e43df871202a465643b59906350c0c98d3687430d3c0d7439f8766132a1bbc66b014a0b042e6424f8076010445f41ff87123d320e4c651297d06be05282c128d103ae4e2910d0561030e07580c2812b03340148027012602547d689e5076505b622880ab019a15941fc80930b7905861128bf481870f442288488815703ac1e88451259e0eca02dd177014a4bba02ac6750cf60d32029c0531df210f47784053888610fc777401380ae004c5c0805b000a0e1c2db85a908ee2e3406b8b49120210a428d8b968027004c0b0801300b6033c02980ab02da015406181fe82db00ec1da40c38026016c02980ab02e218f429a853b0c4e01548bf826d05ee4152058c005070e2df2055cecb00a6004c02d803b076a0152029c01300b6033c00283870c5e16dc31d863d0a6a16a429b862700a647d401280bb1f1e10a432680b105e209b428d8515098a161416c8c71094e02ac37040b180b6004c02991f5019e00947c7864d0c5e18f40f792768157464c62940538026014c8fa4055a56a2d4406b8c0080a7004c02d805500b2033c00283870c5e16c42db863b0b5214dc29c802501f602ec214851500a6117c26283b90a7e04dc38287090ece1e0c2698005189202ac6294053819e016c2dc8b61004a3e443f48ee900a502ae97e8c5e80a72f3c009c05b00ae18ec31e85350a76093c5cd81030156015c1278b9b020606bc02b8b9b00b600ec06785350a7601845a580d5010e2edc8bf80b117663ba4009805101060f440b692a48027001402b8bbf06ee2f240298039176a0724009873f01860e7a127c05700b60e841278bc08743015c06b80e316962edc0d686f6849f4db45e241af80ae016c0129295178902ae5e080d701c62d2c5db806125ba45fc08a82490156015c5d98ee9176a0154169918123e21c82055d2891d95018601d853b0a72093a02dc05b00ae0184055851f0a222f12055c0dd00ae2f042908c5a80c318bc31d84c500b6015c055806107420f7c0d78b8108ef14645c843df9786146462e43a1800a0e1c2db85a90862146428b8bca835f036c02b805500b2001429a853702c22edc5df80b11dd20ddc2578fdb074228dc565876507121e3c26841618a461464634406180b6036c06880dd00ae0182055c05b01b6034406e8057010601865e08b5b0e4a300202dc057164a016c59b80611672035c0718b1d0e4a2cb2030c51f254a020a02dcb2101562cfc2588b1f01fa00141bb8057164a016c21d8061167102ae5908477000a0ddc59081611672035c58e80ab1646040c59f843b00b5058602b8b2500c3146459e405780b2001406c80d300ae01848878b1d01623ba45a08b2902c22cdc1bb8557035e2c841ef8b230206131c1d08461255d131e0b08b3708ef12c459f43df800a058459b837701562c7c59f84b126421f3a0d7c0d900c2015c88780b11682034c58e8ee91652058459b855707be012c37681ae87bf001429a8537007e22a429e8b26835f018406c805701a62c747748b29221e02c45a08161166e155c0d7862f0b6216e431e853716660d0450b86bf0b11018602b80e100c21b648368c2080c314ec02b853724d6034c03083df16ae001402b80b116c614ec29a917f169a14f45a785570a6a14dc57e405b80aa016402d43df81a60184317863b01062d7c1ef851109890f7e069805700c200140588b630a7614d48bf8b4d0a7a0f447728b5d16c600141ef849f02c62d1a1efc5350a6e306c555416da0ea3b2a0b0c45102c10186030862f0782015c31e8ee90de5058629b853926a90186044806102da06bc0b0416da52a2e420b0c089009600ec80181bd028a06d2058c3df1e9d0186044804b0076400c07d929500c1016e02d813680c3033c066813300aa0164002843508a2194c625813706ee016e38287670739015e06f80e120a21e9c6008089252a3012003c3bd209900160029281000a14d429c931b000a058429a853916d6001a008c5350a7627648bf88ee800f018423b8215002202c4003805700c2083480c405780b6015c10685350a762da459488ef032e49cc0fc82d3049205b223bc06101621c8c93982e1184d05b67eb932480230184058800502c23f7c00385350a722dac5b0816d247a23bc8e78303098e15d45a0801108ed15d65b088ef0606015c10d8b270f362e0c5ce81930fd5)) (q (ReplayFast.packedGroup 6 0x29423445e38b82178a3d3c91f00091e6e31b805a835f119c0d7418d8c960632080c5cb020115162e585448f2f13fc9194149859a0522178c0a505e10bde05282f685e70294179478f8c6248b238fc1570e3d1dae05292b68e7f171c90d45e38bc6415a236c5e708d91cee338920a8e5b171c91145ff8ce217fa0f8c67903e11a2670586888e432e1c00246f7814a4802379cfb925c11bc61349370800f03840034279881a09e236bc14f01fa12c41ce8be48c8b199c8a0445d8b4e16b422e46019946387c2068e108b9b0d1489245759fba493c1fb939f21da41ac1e883d31f4610ac29385df26850bd605282f48aab0014599840d1861154e00a91c3204d154600a93028a8f12c43f542ed80660bb21cec6f10ece0314007839c86eb101c1ba838e89474df405d82710119102e03b80750b190e86186914306210d963238aa4850b192480f4281a49e240213cc0d90c0107261e183cb1de5016e0b7805a835f0f9c2f3844480e30a341458e5480df341467e82891a2501b66ba8197198d01ae014802d031d014e0298e0d06ca37da029c36b1d4901060aa81531d5d00fe2ef8243016a09f201ec155026d00ee3a890630da21fe427385950d09006e04f8f67093900662d385b50501005600d80151052102c1429202802b006400a885080330a841aa8053047a010405285750032429c34086150c8e52dc3a787ab110221fc2f485528037092400a804103920e8200cc0410fda1fe47ba86d306520db41598319094500560298041014a06bc036806b007a00fc037807105863d9425183430632425c00a8831103a174414e82390032217c2aa88b10c8a1a043fa87f90e6a1eac369825704a623142f48cd10b99006602080a5007a00fc7b281af002a207402983431062005ea1487350fea455a00ac819002e01041618665205609e41af801900de198436a820b062e067400a40179a4a010416193db04f21994052803d007e3d941a190970076005c00d8b2d093a22ca13cc041014a00f401f8f6506860a741508828802b005403580cd0082029401e803f1eca0d0c84b8279032e37ac67982911bc509e66728d510522355a029c1c9119101060e488c900a6215c13c882d0a8e15bc2a886f30dae17a4324840b007601048ee93570fda3d642328f7508664b64816884a8daf09e42a3856f0aa201ac03782af0de6072401f88ab053a0d4471a454785b21bcc0e4828f119109e6035806f055e072437b8278851f53f48ee4053851e1c8402981af021e218a147c06b00760104037828f0a8e0abc36b45478e42014c1508866851f1c840298867054201ac03782af0e4201ac038840709123a22142c5a70a8d014e142828f06a61cb403580710e42101c244840b002a033401d801b008219841d98053081a31fc21d8c788e5b0d4c20587210032006c0378071087e10f4148866104160ecc72c428f8e5a0a140e488c30b9e102c379803b00821f5c426828f087e0d84666840d1db50a3e00a806b0e420334147836108150a3e01d80411a1e103463b428583921cb446185cf0de6192433685f500d601c439084070912102c00a80cd00de0a3c5ac90670fea1fb49af837b055e2134681835f050a3442147c72d0392230c2e786f30c9219b403580710e42101c244873b051a0a3c39f87c51f111cfe035806f055e2ffa39dc1c91186173c03580710e42101c244840b0de600f401d87d7109a0d8440a8cc91dc235e40cb8edf0a363822396c06b00e21c84203848908160054066803f08ce1cb45ec8bdb19f61cec1b18e408e771714146828f207e1f143e8472d8e5a01ac01e806f055e0a846ad472d8de601ac03782d70e5a0abc1508e5c8e5b01b403783248e4b0a7c9d44721a3ce102a379c1af1082479c419801500d6033441d82a100de0abc0d78841003601c43798d0921ee3a6422183b31d091bce0d7810f106909e61a682788c87124427345ef8cca0d7c84845a5856a434496c454780d600ec01f806f0b6a1bca1efc69b0bba0d2a029c0531a32346c21d8d16849f029490841c9839222bc40c824f007a010444283df0c8620fc08f854729d6215a2a3c5dd00d600ec01f806f09fe151c37943df90320b64442806f00e207242c7806b007e0104155882d053e0f7c42b84ff1d2639ec29e8e3687bf00ec02083de881706bc46842e58ce21692127c1af0d82043c44441af80de01c412781c90b1e01ac157803d05b222bc1ac82a10e0222dc29b81af28c62c1432e8893229621b428388a10bde0ddc4428857091220fc40c811f08ce356a0d7c24f039222bc035806f055e00fc401873505ca2144803882d275620fc1a281ae85cb0b64150824f039222bc035806f055e00fc02085c110061eac6f082e5100e1b4c3ff8f550e6a14c41ac823d25b2525c41f8643035e20b434882572316102a380c5c106b217cc82b8ff3204516fe0ca8dc6849f093c4644553807e01048f485530b7e4ef236cc2b5237119fe355872e88170f9401d80410d2610c4404840b0db113b6276818e8c8701ac0378349055e09e22e6c5c1007a0104303853d1ab1093e38082c905b219fc321824f09460c64a4a87f906b240c2127c7010cfe190c16c85e5049e0a7c7fb856f0e4a3d6439685510e42227487885cc8aa300fc02085508e5b093c16c85c30bca0a7c33f86430e0252543fa87ab0c16) (ReplayFast.packedGroup 6 0x33d24edc051079e01fa4ecc103182d049e0ab8f9d024d1d8e0ad814f1b291bee0a8815f1a610b9e2ee930f04f9002e0ab91eb05ce1bec005876307151bf63e7916b0df9271637f909893734cbc72149a39032409a4cdc5a90b6e10b24cbc9971336087c1088e509337265c72482151cc1265e1098221043a39324c9c2212761258e32885d513be432a464c46711910ed664883b49243064c0c88c8a8daf110c36b491f877a10ec36b491b9e3a337c2068f0291db2ae421f843b1a3d16fe2df8cb2918b23148b648d1a08a13ec9a748c98c0a200a462c3a5041201fc2b48235061d18162e287ab0ee2103ca5c86049187193c8ad48bf814a14dc33486e891730d1c7fd45518a52149407ac17101ea154245bd0b3105100060228135018a00043654549884a472212ec1cf218e013c1ed85491f56097440f92ea8b2319b489444b5814a441a151c2a30fda16421b7d06f06de05440af84b4916b2b3c3678a3c916713ec85148b19a7236f40cb8c92915f141479e48ad8b521a6a455c19503263512074c0e900fd22a6267818e914717944dc48a199b6376c0ca8d86913f0134027830c913b494c0dd81b501ce01fa449c04f045201fa446c483090201fa445c5ad0b4e012c02884629113192c32789da91031414283890c8f8f1f1c6fc487f998635c40cb8e0290db12b43a1486b9b8e375c3018dde90ab00e401b8033194d213e0be8f72907b4bc4979818e902f08ec2e982e48fb70294161834523191f1e45c8d688f6708f41ad832c8f5f12840528079045a4bbc17942d185a2060419d478b871241a489d429f8b8e19c411c85e9053e182c3e99013295e1f1a204c5e504760a941ab92d70e7246f43e884088f0f193c15a86228efb322c2068d848eeb08bc11a82f48eb7174c7f4457f856a15fa0fbc2e103ed1d4e11f93488e870554269907f00791c3618c820110dd1a1632d865d0e1913ce279811f0eb5164634286830b22183c82346218c420caa39cc23b0bca0a94a3693cc8e1b027c569467f8ea64fca309c36323b5164e1f5924520cd150e0be85428ae31854a4a41df86aa077a2a1d41d20c600ec3fc887e882b133c42642938cd217e48a09021075e052c10487b3104e132a0efc593047a19b42e185e905421a143fa87ed0ff21cf43d587ad1eea1b4c9a9829328723784a0e837106da035c21c821503bd104605e80bf004a453a12ac5c704a90b76281904684b30d5c9c2425186aa41020c2c251006600e401a8817030a215412c889f273e493c448888302f2191c0cd878b00b909664368882830b173c019803904b2061444f42599106173c0198039006a191c34087f50fe61fdc3b887850e2610542b8819b07ca52ac4484251910622d44638259113e094441582dd09fe0b6420c883d0c9e00e42a18889224a1e1c45687b711150b7645a88c704b2227c128882b082217ac2ee8033006e215408083eb115a19442a191251f02144c87082d9161a224416e84c31f5e193c0b19139107910460198037021e184c42a8101115a19443be84108c273fec2a1c34708210b76019803907d61714a60888884a3096444f8033006e00e416e810f05b20a942e3854310aa45743ba873904a1150e0198037007213fc86f88ad04a242744454411902e184c42742dd85b217ac12c889f006600dc1528543115a0b7442a84ff0822094442787330b9a1e1441e864f11110b762e3803300720fac8ae90e10eda224496b809f109d096612c85dd0baa19fc4154259a936233c2f584fb05ba20ac386885504b2449433fc8ad0a860b6212cc5d3006600dc3a1884f04760d5c33f82588e8700dc01c8035068a20f440b864f11023de2386d49b119e17ac2089251109d104601b823b05b24b5c397872c85bb526c467865b0cde13ec2998037006a106441e864f082221549cf8891091a4d441a3884f056a1d0c16e4411a936233c27d80370e1a449435188ad0c5244ec16c8f5b0f7221ac3b984108e1b106441e864f006e00d41a3884f06ae0ad43ed4613806600d40be86130e1a066a2a1c5430f5e48aa2a1c5c10a85222e32591fe882300cc01c83e70b8a119c20847bd838a071c03f47118ab21ef47ff4571807200d402e4543806e00e42b885428e1b1c4424787851abd184e30a8613006600d40be819b25421c32444c48f1abd22163428fc5299122063c287411abe188416e487f8c261a0a421c5df0cf20fdc27c9183108521b6323848f1abe1e144514255806600dc12a418587d61a147fe8414802b00540c24867802a39122cec0150b39218e00a8b1690bf005450c4857802a5392428c0152495213600a91c2909700547bb4849802a4eda0c1c0150305211e00a9406908b0054a164843802a4fe2420c015249920fe00a8f8a87f700541fd42c7802a0b1a41dc01520e920e600a8f7e906f005493a4835802a49e2419c015202120c600a9168905b00547b74829802a4622413c0152171209600a90bc9047005485b47cd802a1f32410c0151e69207e00a900c903b005480147f1802a1fc240cc0151f3500c600a803080ff005403f47c58be61f1240ac29d12c520267358e69087a34023f7c3330699101604c84048faf126424983b88f9717dc10543dd802a0f7483242ad86aa0ab2394c5cf0e511cfe2f4873e800f01240034417806e105a3e4c5cb26dd1f1632e87c888d3))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4c1cb4881926622044878509125524ce499893b0a0624625e8d15317a2141c2828a7097a329e42848ac4979f3fb47f986ec97972c9c13e85b508b12f1e7bd81b4978b14e429b85b70b6253da45ec901117a4b725cbc0f9172d0c260db830903652efe6b78e010322373a5decddb1b0e06447134bb999b6376c0c98e2688bb0fcc22e8428976b2ed470f43ff87fe026a5dacd83032e335a5d9c5c10b8e26525d6ce2b19be064c6ee4b5396a6291a5cdc3e11f9a161256bcb9b1e112ae65d590b48a9b15346f948ed91da2b5c55c4bab869e0d3413982f49753035c48f4ba781ae038c6844b93a39206ca58bcb171c51036e06d80dd1d1101b60368e0696e72e4c1584921994a24845b98d3c87bf0f7c1a64ba5991e065c69a4ba38432084c7184b9f98ea0a2c64c4b9d82ae054469a417f864e05fa5cdc4431a412e5e94d807e824f049c8f24b9396c6065c5aa4b91832e32ca5c7cdf319f20a2c6f34b8d83b2474a5c5ce2519b2065c6c2442b8c063bf21c9c42b0bb6437c21783f507252e260c88dd0970f177c13285bc9707053c0ac8da296f337cc1b38e6296973c345a54b75832a331a5b9c197192d2da66dc8d9f0c0636ca50cc5a72959277e50c89de96cb00a4a7a4b639966338c3018cd88c6718cc08a4b559ac2363c3018d84965302ec13b808c96473c74590ce950c063caa38fc26d259517ee1509352894f2d8c253438d9baa360c0c88e1e80e3362c71581911bb901be038806f071a39ca19ec33d069d15366b081911b8d0ac67cb8df2824f479c09341859bd22d946aa4127824e05bc5b88521239e04ac0b18b54824f061409392dd0bf6049c0d48b68824f2dc42908185024e4d04591412796d6293c5b885fb02d201fc1ec83e121ce061415886c10a42147428986a5146e2c847e482ff0b560b4c05281b70a9a2ca4714871f03120d3c67381271b111c7e215871e96432dac5278b710bf605a403f83e1030a0ac4290851d0a262da40d58b2096d3144c3608521030a1acc36a834f19cd049e08781268bf72dc429085fa96ab00945aa4b65832e32aa5aac0cd03652cbe215802907f2442219fc2c3067d2c8e1b181b6962f36240cb8cdc8bb317646f74ae396aa381235acb2f19d1176665881971ab9152e2d485b708510e361488e4a855b0b04179418586c614742898b6b15c606142a58f2f0b662cfc7ea83d926d61f2c9ef418596d62dc45718677030a0f845b791490b1617dc58b418586c6176435286610d82043c2a5838d157a061450082ad155917665918ae316e214d433b85d90d6a4ce2591cb6b20923f2429085130a3a2b8c7ea8b20962f176499c4ae38a961a94571816f09b6439c0b784db07c2144c8bb904916523b4a571c54b0a42144c3528ce70bdd1ace35285ef821e24922a5c54b0a6e2dbc2a585370a6a1a942898b2918cd152e289851d0d822dc459192f50a96099413b91c90d6617bc0b484db24060f642d98b3e8d671ad435987ef014a2d922f7cb2325ea152c2908b170371152e5278b230a3a144c2f7842b07b22da42158b3307ea0e4c2ef91ed0cee09f42a581eb272a207a2f7c5ef240a2dba2f7cb6916e62dac52786c10a42147428986a516f2136c87392030b4e16d413e8b750f962b8c38f8b2920920d3419285ee96f314845b881690bf717ec9014b7387b22dcc0b484da96d701f45b545fb8d6a17eca2a471f99ba3c6c7938f010e3e36225bad09510be07a41a64b738a4214745918b7107b20e5c9859369244e412436087ef28a92c8e591866506c6148496d8b5a96e301dc03984da96df0f842c68b6b80f2136a591c66516452ca60878c1a9647144c29086c10a3a48342d385b50d6a17dc5b4827d16462c840ba82e116512da661a915f09b52d9e1ec837d26652d9633b86bf0b7a0fdc59d4acd86d23a7a3e5c1cf0f95085e56682171c66086c7304b2195c61a245908eaa95c72b8c70f4b63992a34ec0c98c8896b73d2c0db4b599f424ffa5abc5c311092d5666281971ae52d462ec8fcc969f35541b58d6281d308cc0744b4d991a065c6994b4186d632d2038c07100dd2b2e5658dfc967f02d405b933c9677474c19994829673098413885bc966f169ca3c4a6b86c206e2517ca2f14d509d61e983b684c7098c13a4b3585ae105a599c5df085d2ca61a68325048240b41168b28965f065c63e4b2d85820bd2594c5a704f92a1e2f28a86964f16b481b43a186c60e82590d3bb0c062c82592c5c324764772591c3e120952c7e01a80390066321a51bca37163d29ae5358d2b02a63502590c36906d63a8a566c217159928de06f8a36963f28dc07180db19412c7601a8037006632020e4c3bd03910bbe2d782ee874319941d04b17a3ce3d2a575c0e1008a05449978be095c737bc3018e28956f011455b4acb95963a6a50cc0df1431277e4ef8a18945f055c51749df81c6277a10bc21f042e08745678e3c959b2b34567c20d24ce265a566c219044238e2565c36b1cd52ade023804319d52a16027822500fd29b60ac815b1d6129ae0ac8157029e364a074c04b01d109e66e38cb304f239fa51bca3701b203846574a37993603746f640d1946e034406e80d718e9034665080d119e928de06c80e101a631ea0f2c1e505e928be0ae81511a5928668d2919f1a0527d6115823105e927960a98d348ec7055c3b149df81aa) (ReplayFast.packedGroup 6 0x170c4428af884132c445488209048a1fd43b887bf133e1564583856f209226947fc8a550d8609aa122d147157d082632f85330b86279c55f848d0b21072e7628ec3095a36920d7c1af143a06bc0e58a8f1ffe1ffc809885b15ed072e0bd81af151e1424587839b0d863c4413a83b91e623da41db87d70aea09647928029005a3c1403b838514a602ec8fa8abd093e1df20d7c17b035e0b6454382dd0b8619744278a790a120d9487a41af82f6072c16c8a1713f614247ff839b0e22200c122856f0ef208040d789ef0d8615d42ab41cb84122a1c0e5865d06ae540c531425984ea0ee479883b70fae0e1429642098cba0d5c10485f104b108265308a830bd6540a0e5cb291ffd05ee0bd81cb15b22b7c50588991136077a0e5cadb05b20b3c504417b82f6072c5498a2104122bec42d87a320c65082104c1cb1632235c5108a930d8619a415e8a571fba13e40c18575249e18fc104856b10de4c442a842bd8b8a119ca1c87d105773dd41aa93e106f5072e50f81cb05760b642e18885114a229c0ef42bb8a8629f20e5c2d905761b0c15e81cb04d713e42ba826b249d0af62f3846705422fc215dca8d10f221dc0ef426b9e1e3ca425884431b6a06a469341cb90c221740ef417b8caa28740bd8a7b03961ec457b417b86ae1b0c0bd85091dd609ac52982bb05b109ae1fb84f9267652a4135915f0ee90aee7ff880306ae16642e2874a82f72a2c32e83571fda200c39a88070da61ffc7aa918b10ea29944bb8787137a05ec16f818282f728ac2e2887110e60d5c7f688070da61ffc7aa88030f56166463c82bb057a0a84a1c941d292e37841b8836d08e211bc0bd83e9044206fc7b0474b86ae1eac39e823d054250e4a4b843926a5195632e865513ee170c2f2874b0a1243d445dc64714011d2e32e88bb13e50b7616e85c30bca45cc3a549f793f22d944ff474b9b763ffc4fb42dd93f20b7450746558caa0d5c32e8c7b06ca516463e465586ae197432a911d18fe17c428490ef2a061d2c2e78179249e28c263fc7fb14c131f65518a770be2540a63dc65d02fa14147c3485b8a06216a63cd1b915250b7632e85f105b91886310940e98eb12442818c751f9531de0cf845e98eb1b44a3a4c6f8552302c39f4c63a9de483c7fc4c5f87da3f4ca644c598be640f47b94c4f989e50a262bc35d0fb91a1e3ff90130d0e13a2628c5f30d0e3dca627d46b28c531361a2900e9083297418b47dd8312494c420478f9d9e36b42568ed68e63240449046738da24f3c3c746238fa61f747aa87310da6462a15ac2b50c9e0d5c311432f8ce60cba42dc17d10b519568fe865d0caa1fb22c8c6490b213126973940504120eac4254c4785820c5a621c3551e8531068e88bba987f35d45c48e06987b129c34983b4987742a46f948b1a5ea5122455c8b11156327c0c88c84858b0d341a782c503d20bd215fc647057d20de31d862f106d2f960458acf268121fea63869310fd2d8e5c88df2856321ac158819316c510567de8414906f18f441b87c096cb3f847ff4b298b8645ca213c427165202fa213c427170d24ce5aa8be516c5117622e8b65126530e633c85ad0b660fdc99c4c37913e2f6a449c6fb0ec6351a12dc3d504b6224a5f1c21f17c5266e0028387133530c601a803319052f6603e807916810f5e1eb90f89683206499b4b398c6218fc5ec412182b6048235dc6bb1ce1128e5a08caa85e737246e141e383c60752159cfa31f5104d615982f281ef30c4278400381ee128a000c13500021b2c37780031a99128e2518b3921fe0c525accf231b6a12bc7874b37966e2d62619c5db286530c6312934481e303c48e446e9814a1ba2617c84d2469309609a8716938b271438b438587ae0f441c24c218bca402a2bfc6730afd307e2f28f728d134d048c7868880bb43a402e4c1b847e00c260cc1e90941305e96e80bd26fa023c22f45f79b1a33840cb8e2c83cb0b140f243a1a406052c2fb83a0982b1ad467b4bcb9952354c0cb8de4959b53445e546898d122b346fa4c1382ea41522abcf111e5a155c72d4acd8d122b349dd4c098b6e20dc7a04c058096014422d4c01841200c25ffc3571dd5105620a831095c306e419981b2947f28fc1c48ae097fb0d54a5b47dfa02a1a0c3f687991e721f7a5fcc35906aa23ea5f5cbeb1acd2fde5fb842e873f15a41cf42cf8b860b3a5fbc3f528112fc62e1935923f90a36315830e8513395c144828d19fd0e761de839c97df35f466781951ba516fe2df8d608de7021c3794b359a6a368c6d88d991b360f0c59a4beb832e32e25c8cb911ac12fa604f834a97cb0654435439d8f9e0e743824be3843608844cb8fbb1c652f8666981971afd2f766c0819719a92f6e42683108de703843794867834e219a276c225055d026604c84ec88131714204457589f215d237dc1570df507de11681f68f3718c43cd47cb84461f2a3c7c5e927f51b7e32886de888f18fc3c742ed846a111a119c0d905d903ae11980ea8eeb3adc74c42c780fe0b1c3ba4bd9840a0c4a5c3c08d170d2f5e1a492dc915b189c4564bd5a1f24c2c2654b7986662eaa029c05316f239e2567c675068e2b3a5e5c45b213e2e362db85b108bd2b3e5c6818e842f2b3c10b40158cf60cd400a864088573c1c2158e7e970f2e1c7c7493387e64cf2198cbcb164e0cc21cbd0df07b2)) (q (ReplayFast.packedGroup 6 0x27ea0f6c1f500060bb450489fb14223ffc40187ab0a12179418593510b42214c0c183090696256c0f685c7054a1b7a185c3f709fe10042ed93f1142a493c9a894d90b8215d47a582a12872341c21e8e8086133f7431f85a126a21a340c1853b0bb6210c0f587531fce15849ea42ed800607d44fd82ed0a1217947ff88030ee21eac18489ef207e119c1f385c508263ca478c809d1c42148c1b58fc31da22ee49728eb286131dc427d89fd13da0f9c23382090f922832176ca0b13d60b7415094631fe640fa0fac0030c2607d400142b5956a2aa454f8983146a1244799428185da4f9a02ec38900ba1f2211ac2b513a908be90a860b013a0f94a62420988ce18120fac2d90bd20a04104823509fe0d6c11e91c10d561cbc0fa4209850217a4117820885db1cdc7fc422f86b608f411785c528ce0aec53c422f946608bc52042bb82fa0fac0bd9374845f05f41ad823d0f8a19fc53842098412171415082ed08ce0aec3e886090ade0aec3b6823d26ba0e1c865822f282e1f24573422f955208bc55742ed94fa505c53342818bd20a047ee924f0c7e18c4172c17905420d54a0e874f1eea1cf43ab8fc70e1a0db2140c28109f62afc52a8a91021e171415d846721be1db43e48b06850317a41408fdd249e0afe31f863104a305e41ad87b328b61d3c30d873d1f8e1c34128428189f60d6c11e828108320aa415091c10d560dc439787d105ca3db415f8509207e28e2172c1bd02f2064c3ea841119610afe4ba942914510a061ad823d05421aac3e88281207e28cc4d7878714710a061ad8a6313761e1c5384235847a2f445488add15f2153c1aa849127d907d61ad8bd103ea2c147b684190ffe05f47aa918b131d08be29882e4841308f45168a43147a05f424883ed0a06310a0fac35b17a22c147b687ff02fa3d5496c89d4836f08f490941af85ca05ee3088208822f1414805400380060afc50e40eb8cba1414358400382f6479c00140c99c0e331c0c98dd080070afc1bd817b01d60ff400185230a32147c1aa81af1dcd000e0bd80eb08fe0afc3618003282a14a407888b080070d543618679090211fc00180c9036e045c9ce82ed0b0a163485a845d00f208bc1a690f905820bd48e791b4822f07d40368e07198e3b6461581170326444c140947f20920aa20fac355069e0d34824911319c638bc0c983b6836f06dc7f2917b239e457c02940c98d86120423f80f126fa24048da81b7061206cc31483d705fe058c5a88bab1aea16148898b891c5d000e1aa86c30cf2120423f84830a6e17e43349141000603240fa82350502457c41c4281a16a3f6403642358cf20d3c1a688bf0936126427593ef1242163c03c812a83eb17e4334914125ce5014624830b08a206ca064c679036e13ac45f83e8800717e429b83fd0cf203c44808003084e03240d982ff216903ae15f828106aa07140e3823502f61b0c22183850892175c075852527d64c5c21b40eb82f608d41aa8449080e07140e38c05086a1454237834f069a117482481f501d63da4212833088df3b3c75d8ec9079242ac0d08d0d0406374222ec34f221a0d32224c1c7180a14042928ee716d6069c42b4443838a071c60285f90cd2161c292850127ba41c406581a703460eac1d2884d17b6206418b428182f60afc11a82810d8614ac296850116e22dac5b78385055e110c8979049262e1094861816f16c5110e1a68fc9216910de45e845c850319a42fc8c050d8614ac296850116e22dac2c393dd20e20abc09f817502de032c1d58415109a06b455c8920846b05ec15f8281086e08d4361852509f20d5433c8443236a18a4318863b23f61124361852509f208d422191b50c6218fc0de90ab034a342c22d85e107322c6c56a846f1fd60c6440183130f7e08042ae8b0e88df2b5479d8fea889313e45f7916f1d7609b48608e78888706840ce819f28fa116c7b48ee11dd6333c7718daf1dba12b42068a3a846b07140e383fd180a17e43348d0b08b2032c0d381a307560e9461b87bd046a2d0221bc17b057e0a0473a43b7847a0cb4831880715b646b458d4281876e0a0421b86c321f910de1db8bc50d8610dc8da84990f3653d4398845a886f05e458d8ad51ead0ede1fe8c050bf219a42c38d0b08b204fc0ba80cb075630bc1db43e9869a0fa2140c515282a10040cf94f508b506de0db81b502c60a0445543e9a3924aec3e343b790961fc21c2c385076e2c4ca108b0916321d3c3d585e2876f08f42f98ad5245d0e1657d8ae515e61c04576437b95b62c6c57b87810f410afe0bd91e7057d0cbe11e83550bf50b7e09f9256857f0afc50f82bf117645c416ec65d14110a8e32e850509220a8a15fc2bf05b2234c46781de819306d409f91b5093217e43348fbd236a06dc31f849b019603244628030859f17e4a0284590ade119459242bf857e0b3c3fd8a98857f19749c342bd821e299a01dc17d0ace0d5c01d87e71f8a1882135c5ed05221122104c61d0c2e187c19784e682f705ec104826a84eb043c54e426ba3ca1a9421b4259821e2a6a104c17b04124794352810f140109160878aa4841305ec16c91e50d4a043c443888303bd06be99d852882f706bc56e81af15b606bc0bd8a09048a29bc56885f10cb60822122ca870b862b4c32d82bf15350826a828a98835f06bc58d817b035e0b6450f8a910412) (ReplayFast.packedGroup 6 0x302c62f41bf85662c6c1598adb022e03040df835118b106fe1208c508333174424882a50f6a1fd43f687f70ff21cd43d587990e261b4c321934b0b46166c3968257200a182c10d80a307962e840df819902b20dca16ed11f13cd0ace08b82b306160c2456e832b15210ace0608017022e0acc16e89d114ea2b642e191dd0fea0c6c11b82410e760d44614431ba3ba1fb43cc942f153d0b7616e89bf16ae278a16ecc7515210ace185811684d70e6c1354117802e030408b8c5715f629ec15942c7a2020aa473c42b386b20d74775411781820a14060811718ae0b1c9f283b70fda3ce415942c798ae296c53486470cba45c208bc11701820a1662b8af8822f005c060835d18ae045c142835106b23aea142c241200206044e48a95025e047c1ac8d7c822f045c62b8fff0ffe1b34142914713850a1616e8ffe822f045c1a89229058d045e1208f670509005e0608117002e0c6c2138cba84a7094c7f8442789ba29ec9f2842729e217c41ac86af0ffe404c8298a9c884f137453d8a7312ee12442f98dbb06b208e414e88030ffe201c39a90130da60dc4270859504ae064c7b9431b802e030408b831b021e4f9415e8a9f065722142e889a48637005c185c7df054629c200bc0c1002e315c57b40178182045c185810f27ca2aa4087925101d6005c4c1430b81820c2c18d832b07fb315c562432b9ffe1ffc366914706561ed44be43b78f6a263a195d2510f6a455c4b4431b863629a443288468637197462b899d12e10c2e08b8309a7ca030208bc0c1022e0c2c1848cbb09ba29ec1a8832b06362b6a195c35118b229ca18dc4911ffe0fb43ff9013207a13a2185c0c1061232ec08b824109ba29ec18d89cf061626f218dc11709ba29ec547831b0be209048008179153a414c3ce87a30da21d0438a880527161abc30d84f286370fb412084910d0e3ffa185c4911ffe0fb434343098182045c184810f138e447c3f68799057a532419543098182045c3ef89bb0182045c3ef86490d4e29c20c3c5c3223e1fe436987f50f5619243ef835922e20a84a1c8de121420dc430c83cb01c2057418d85931741045e08b8351057e2bdc15f8f0b030e0b1a16ec7ff0d9a447a163ca6912e219744ce42bf831249447b893d910a202f428d94930769045e12081171ece2bda159cfff15890a164da8a6903cb19743249170822f4ff4785811727fa061e5628fff0ffe0a149c84117a7fa29e2075c10f146903060f691e7000703040f6800305ba0acc1848117000607b406082dd056603ac4aa830913d602a43378187140a0fac5038955054a31ba08bc11705ba25744f880a9142627c41f5867112ba286c15282a90e7e14cc5958a170bf2305a08bc2dd09f60aa421340eb8566000c0f680c105ba0c240c381e5022e27fc1ac8a0f0be603aa08bc65d0bca313c08b41e5855227b44a8829d0a0a3a620c3c30909f60ff47ad941508020c2c0c390df291a18c415f84572786169c445885f076e0dec48d9449090207140cf87bd058e118c5ec81e4876f0aa44a8829d1d290ace0608a090182114400181ed01820edc16e82b30cba114c22e8a0f2232110a22ec65d28c6200c39a85e513de50a408bc65d12ae045c4a94453876e0acc16e84fb282a4f0c16c84fb05520acc4f7895b05422c02221c50528c61ffc8098ff113dd0ede16e834b0cba0aa450083b71422141422993d11cde0da435643b789f63d6c1db941485bb282422191450616284416e8a1e8887110c22882dd8922141416e94630ffe404c7f88453056627ba229c50509221ffc8098ff110021e1450089ef0f2e0e1c46189a88887110c228c10f1405110e2218419089313ec508444385b20b74500844313de518c50884fb282a05e44d487ff0e1e20043c288030f561714246811f1186066c2069438888711fc3cb838706b213fc7f68801100e1e1436989a9091a047c32784a5099a149c0de94e6886f19742828c20818307b48f380c087b30a9411a432b821e2a7a11ac23b27ce1cbc3cc8f751b81030611a800303da030421b832b282e0f641848a5487b303042ee941714aa13fc23f879727d64354602852516d60f642294437846a043c195c235157d094ea1e9428846b08d400181ed04a60304247817d05b20d5ca0887ff20463fb4569861b0cb217e4195874f0ea208f415086728613530c1a58ffa82f70fac0bd881684a73dac0604235800607b411a80c084a305745d0423585b217944278a9a83eb17cc14e90931182094a060c2d9061208d41598251018207d2159c0a50bb60fcc27f847f0f2e4fac9bc8bd705662bc209ad2f51b8d0306184823504a210648a2851b021e0d2456285e50cba0d5c7f588030ffe201c39e8f550da60a84a0e91b9065e0db40bc80c1063206cc0b1813484a313ec7ad9415083218fc31882a904a2195c0878e94884f195c74a42bf8c764d1c3cd8528846b0c2411a82bf15890fa63678ae6846b0c2415f823515f10afe27d8f5b0c520afc1ef86a0857f0afc08743b7a57613ec1a59351224a4f0c22b8ce70a42139215fc5e509f6505415f8f5a870b4aec8e4806c86f72dc486e430b89f63d6c350862907bd0c2655284fb1eb6505431f8631157e09462f2825085db512492a8bac83eb290457c8409131d07b6001861305b207d450f81f503da282424885050bca36ec3ff90131f96))) (q (q (ReplayFast.packedGroup 6 0x481c51b8e3b097e21542c7899703920ac48464285856625e202eca7900ba0b646318a4080bb2644151805c84a70acc14282952232094c51342858bca0ad41428a251356141408f8d8c850b0a9421b80a91366047c14242b594b2172451142b392e6257c4b6843712dd0a8e2f8898d12ca26141f388c91ffd01764c6894d12ca26544be898508ce193c08f805c850b35849658c8a84d70a947fc82810eda08dc3cc942e848b0ad455d41b196060ad456481b1048a5324281879f1e661cd452487251361091645a89d0836322244a7898b12d6265408f846700b904b60608017271e04b481981b1048a09ac0e381c5033a06841648fd1056e16bc31286a284d74aec6738d4f26822dc42934245a0664e3c27f851b27864aec1ae82848363005c0f280c1271e04b415f810f03620aa48d441b189fe0912096c0170182079428681b1038e07140968333066a06740de82b70cb209aa096cc570d264e3c0968bd1244104b69c7812d206a4c32096c1c5038e04b445082a1052904b67bd812d004a03341ae81ba83631434060801703ca315c9c781b0852b0a54283850514dd0a5653b8509158506c600b869301820aa415181b106661a2400b82a90d264aec2ec41b18546005c154869301820a543ea92dd1ef60d740d842a385420d6414e898d12e61af44c340bd817a532c05f42959bde37140c98cb0851f37d49cd8d6484b335946fa8197196d09164a182b50579079600b80c1038231341a280a526f20d7481a8fd120663ecc1689259269a16bc2da85bb0a2e1dac602845922b20eac58641c1802e030433d81c103ca091412c835d05923f4481985af0d3a18941bd8385038a067415b42598182005c0f281c104b240d41ae828f03020a8c0de81c5033a0a54342826a85470a3c154867b048a40d405e835d00a63e641ac8fe4851f19ec1229035017a0d7416f813106b22fba12cd03505920d7433d81e5048a070412c8181051e071c0e2819f033a04a414a82b70c4a0aa432b82a305650ade18b8311152e2062159c69b0dc6145422d8f69161a534c2a042a38d323a5214ac2c90cd2497484392f7022d0a3e0e081e50cf6091412c92bb0382079433d82450552195c81a80bd16c509d64c889d714860fa455442598552195c81a80bd06ba0b7c09885be84af0a744b3424584ae09620f2c1c1068e41748ba88b903420dec1c241c1a71e070412c835d206a02f40f28fd1206616d42dd82a904ea091432b948b050b0d643e342758a4631da122d48b030907969c781c104b240d405e835d04ea1a140f28337050a06d47bd8c3c83cb1a14349869104b240d405e884506ba07948008245050b06f41354245855209141ac826b053a0a84665836b1312263497285051d4109d69c782a90d26070412c9035017a0d7432b810f050a16d42dd8337051e148c13a8458851f2f1c2ec4285821e1a4c348938f0382096481a80bd108a40041228523033e116c13acf6912c61502122c67b0bb23dec92a8ae1089a149a0e0d38f0cf617e412b8c1706ba40d43349141048a3f4481982d124b216ec0e0811700623e6492483ab19ce145c22c42458bf219a48a0835d0cf6095c60b853703ca1a3434886931ebe09d42dd833705be4bbc12284a725ee148c92e81a308bd09d62fc85370cf640042de8181070509aea3188070da60d641b8826385420b6212cc5db09fe11fc3cb93e91ed24b7457842578bf2176c27f847f27ba3e7c96e91ec83cb13ec0c49414833713ec4a240178146479c00b40a381820464051835d16361b0c88090c306b20b1a0ccc35923563f0484940a38232030405186c306ba44043ee82a903320d642b64199931e0a8c4c440a38182005c08c86c306ba440421a835d0fba0aa432b8e9915f211cc3fa8c0b134a0b642e887350472095c0519127006e50a43d5873d0cda17a499394390f5a0f2c26f84750ef61bac39592ff0a1e0a54023819882330464060819b15b60d743ee86c306ba2bdc28283591dd5066e08c8b1a830f14441764119823203040cd82a306ba0b2416d8179139a0b644488895030d07060c0903505920d74334811724ba0c3c2b1813f0352081c446845a83370d743ee83fd0cba079413589d282330b644f380c1002e1b0c1428add0c920d7416482db02f20b743f687990922190c2c9859b0b3e0fc41f782630c921fcc33681c10fc20adc15c87f70e26046418e82d5119e234c588819b0d8a0a8412c41c18cbe2c4208cc7f30c9219b421a87e1056e1fcc3a086490232170c3fc86d30fea1eac46788d30d920a3c15094390efe0f2c1b981c108e9098e2cd83e506ba0b2416d8181206a303433d85f90cd20b3c13a9141075609049d1803104c64ed213ac3510552195c738426b8bca0d64a2c95030c92270a12ccff717e215dc2bc91ee848b19a481a940525ce045c1d282070302051444e41178cd2501497383ab1801005e00b91e5022e005c06090950d4a2bdc13a83610922198435282d9151e231c4658b0f021e17a41f68503048a1d6427442458736197c28183ed09221e7c3ce87a30ef21efc3c686d304d6111423685ed0ab212cc1b7846b042a135208bc01723ca030400b81170d4a096416c85c3110a086e35281bf821e298a08bd1e5212a1a9412240178566045c00b80c1037e109c5498b190bea2b7c33882a127ca269c15485c70472) (ReplayFast.packedGroup 6 0x11fc1584099a836005a040c2b5002d015695d8055006e147400c801719ce0264a05801f0101015695d8055006e147400b80af0fde06ac3468691254a130c0af844f0cd62cea0afc019002e00dc28e80af066606ac261805101020d2c1e8806b254a1fbc348868d035a01541d9866727fe13149b085650c7e0c4c8c7848914324ccc13385d9182a0a2c5e540af806e147400b80990529020603580f12816057c23f84850cce051ca1d40438bba176c9e140378032017400b852722ee135c26c803719ce129ca638bb5015e415412c86c30d1a2fa41a3826700d6537458e8253035606b451780d10cd60b7400e8081165e0e3c8859381162e0884134804307f649ac55b89930dde4b8460a4043976a0f2c0688a290c021ad45a68043000109a65da843f1829094e82a82d5002d02be00c80170a4e00dc93d9177094e339c26c84d705da19d4346869104a606b419980f9069620f403380af060220d42da93fe815f129c6738333035a03e441e80670696092403586910bb22ed400b825906d619ac16e8081012e2cbc13e8b97071e088c58b86011c1e02bc5cf4253802e00642939177006e339c17684a7029619ac04f84cf05b903de25c909e806f005c00c852722ee017401b80f720f22efa07bc52709ae13640778a8526e253648e4826104e209a436184f1224a1894314862b162a4e040ea80f704a6207c0d58b3f247a062a07bc4d7005a051c93f82f2806f005c00c852722ee0bb433a80f7177e1a3401b828f263e3f240a5866b205e0ac40a4822d03660be403088bd16ce190201bc0370032149c8bb80f706d61f5207bc2ed002e006429384d7011603dc8c78fc90cd6027c9a091c9045a01ac16e830881ef022c01b82ed002e00642939177095203dc0d581ad145e277c335809f281601ac08884972102132c12d82dd224a36a4769927f1f762f8c23c82a285bb1a34567834a854701145658b4f07962fea0a6c2dd15ad03de04580170cd6027c0a6403785da19d400b80190a4e45dc07b82a3177e1a3434880371f924c7c0a582b1029208b40d988bd00c22d9c97d4037802e149c8bb8bbd177e19d40a581b325ba24040ec826504e60ac422a8036854700641518e00861313c4211917c85e71e5c92f842907ea0e7a151c0f701160bb433a80170d1a0ccca05806b0696007c24b82a281ef005c81780171f7a0bb400c852709b2135c04582f301ee463c04f881900d6154a07bc21f037203dc96e42f3802e006429384d909ae4754179918f13450bce8ea8fe3002d0bb602e86c2806f0e343ea80e3051e087420380371a92386c0ac8049077a10ec5d04037806a00dc69f42dd887610fc68e42d5829619ac20a42959f7a052c3358294858f1d8c44981551a550ae615c82d51e2a0f1c77a425b84b6158c20542bd893e134215cc3c905d90ace413882d0c6600c214ac4cf058d08ae33582b2843f052c00b4019802e052c28980170572006428d8901180606cc0fdc66b05b9057e04582c68133027c00b4019802e027c28982b9002e4fdc00b814b00ba1b0c0af81d90a26005c261868b0d1e1a4c33a851b057219ac3ec813d092a125c61e80992906537459b8019186a08ac0fd92650abe40220afc05d0a26005c26186c30d161a3c34986750a2e146c254866b0fb204f431f863b187a2c7c0af829529ae537404893c901a20af4154818505e621bc54b93ad043d0bce677821f843e2b8a15cc05d05710bb61e183cb1dfd0b7e3ca867d078a3bea16ec08b013e0b1a16ac3c5079a3bea167c08b031e007c163421f843e19f214ac2951bfd0b1ea6e8829028e063a15fc9b717750af6022804319d90ae627f86c2856b027c1a642b38296461c7f1415f82be350c0ad8dfe82bf057c0ab8d6c8563052ca26426b96622eea05ecd6b04d602f2151c1d910c50a566b68197197d0a1611f882684eb157c2fe41e583ca0bca135c1971979094e3518ce70c56022c19c818e849b0f2436e413d826204bc8bb813c848b0f24269405d802e479c1b1814b0cc60174a2a8521038a082626281c18c7e0ada02ec3630cc2479c0a5866300ee01d4a278fc90741005e02e801723c904b676684af1b55047e0ca8d6e82334554060401780ba1b0400b410b9ace37340ca8cb8819b37445ba8d74817b387c3498dfc80bb046409680bd1ff6000c0cd81c1271e3e0402e810b04e9017600181c1025a02f49c7811f1ff6066c451805d019a08244e589b318c626b2104d0e10b920fb44d540cd819a263a08fc12d017a3fec001819b03824e3c02e8209023e35d494482a90c9a42d20f2c193094507262f482e4836312ac2588da6829b01ac44f818f028a2f6a05ec017025a02f406081e5271e05340e481b1019908269e28a6307da141c9c587ff202613842488a9a819b03344ba41c98336263c0d8d21d05b10536060801703ca04b405e90df03364e3c57c89a515222b741f6867129921e7c1268b06821706c454089bf145a25e43678a66819b53c44c440bd802e13fc060812d033607949c7805d017a0fb406685f121c2262416c8c631471033612281b1019a0b641358a54819b0fb44c5896b134253242f382090f3d02f6060801703ca4e3c096819b09fe017434b86990cf60a1454882530c9a4aec15480bd026204bc944807b00f201cc0a6802d005600940858489019a0e3c1d88f5303fa)) (q (ReplayFast.packedGroup 6 0x52c33a802709861314862863f0c7602ec8b79081011e454405585fd006d01c600b866b029604f4000805d013e19d4254807b00e201aca6e8415035a04c486a809727ea03c40369449030e0d2c34b8b8b159a034410b40f1813e5374335940b18064724078811100ea0fec1059080812f4354335814b0cea14b429484c921ba015495280f100da025c34c844a8263000403880170cd6052c03d809f00d610540d6813d145e017433a84a9026201b4a24834b0d3213fc34b81d927fe07440c393f5171603441048139042e03da09cc0d1171609dc4768ba517ba04e4230930483a319ac0a5852d098613141e883b30c7e15948404131802e01ec04f807129ba01ac335814b0002017433a808b0262502c02a81d90222125c26b84d92102132c1d98565040e4bcc07780b7080a00dc85a4071802e19ac0a5813d00ba00040d9807103a103562c48ba701aa3a2210bc20904920acc0368a2f035a0c1c25f821704ce2d8c1b58b8e842f2e8c4dc8b3484132f8470b41d18002005c09e8920839f4c348b78029218a13fc2ed87970ca21d32098cd4f21a64f0a065c62b0c52189492981bb0316045406581cf08a901c6488807080f7017400080170b4213ec03d852b214603c4a24407b9ef64aec8bb813100f60742040ceb91b1e0b5c723405d843e005c15a82090102005c00084a91d3a36b46ba805d0f9e1c243c18ed50952145428c8ecf048a3b22040c017056a093451780810002005c254821700da4e0c0778ed500da30fc7038dad1aea38fc9b68549008a1f3c10c8ec91d821c14070932e85473b3c6ba8dad1d82374424f8572852301b476a8d751c0e30fc6d687cf239215249b68705080e3b0476487690786038423e424d8546005a10bc2910566536474e4081802e0ad404041599ace3ac47568ea914da127c5d3824c8103005c0a580011daa020400b80010952145428c81590c9a30c4066819f1d3a39c46d68ecf1aea3b245d3821d01fa0f240a941598a2a085c28a84c300a214640e381590a02101c1158353034e3b5c6868ec9087e11ba163c49f274d0ace5f58df6854709a48bb91ca8103000404090b4852335ec6fb428fa6da01b206ac0d51a45054e0a9858885172d2c5db428996aa1f3c5b442779c4a352c70e8cf91b2e23b41ce4271889e17f2046c277011a00dc1bf803084d318a431b86310c76509212cc28904a739e472782911a11088e3358027274a131431b863b023d085e0d0822a8413005c335813c83cf158c20f41d18926130c26286670fc5073e11f809882b33d046048c3880bb056402e415f879a0f1475f411f8cd6027c9ff40738df60b1a02ec1531a5d000600b800100ba14849d2405d8002005c08f946f00ba3ed495d8073039e0d34346834b1f6e16dc2d984011eba4e7c0e884d709b24fd40f3825304ce06b4885938102bd079e0008017023e51bc02e8fb5257601cc0e7834d0d1a3edc20185b70802124c33c81e70096218a0f3c0730002005c08f946f00ba3ed495d81cf06963edc7ae834d273e074428e840127ea136426b868d0b6e16cc2dd85ad02be2e6c3228b9682bf057c7e741d180024e9400b41cf9f6e16b47da8ce70a420674a4e86c280e7000400b811f1f6a3edc2db85bb0b5a4e7c249805d180613d461c885f00ea01cc19286c3039e4b1c46a86a31f7607443129080839f017400b8001023e4e7c3618fb70b6e300c2008493080619e4346886282bf124c33c84b924c2422c07b8307073d047e0009435002d00de13282770b79000601b864d0001026601888272a0d01562618051105101061d480cb08aa08fc15940278c4a18a42624019887e4682000c001006e071c0e285210032017400b86c3029619ac3ec86290c7e4de427882b7017e0684660811f1b9d000601b8521002e087c2618051004e0e8c3de820d038e19ac0e287d90c7e0adc0d38495013e0d2c02a805d0d861a4434685230032010492487cd103208b455b93330001010601b8521002e130c02883a30f7a08341d781c70cd607143ec863f056e069c1a98495013e0e6402e852300320c4c59c820109da096c111901b05660824999933f0572043c0578a170082371473d817d147d0106020817d03cd009e0138037038e087c00b866b038a14843ec863f056e069c24a809f0986014402e86c30d221a3402a8523003212a404c9249152e1f3440c8325045a4ccc55b820d00030ae40af89dd000237120afc15f039e4f1c30182d8839f3c4c6c1849f1ded057e6c48f21093e3c02000cdd51b2233c46ec8ddb01c605540004027806e071c10f80170cd6071429087d90c7e0adc0d38353013e0d2c261805d0d861a3402a831906260804276825b0156513c03e820b1f7e0eec7d38027039e085c0af82e684132acc0578abe82bf0c6401b8521002e130c1cc805d0d86148c00c84a902be08246e28d9d0ae63a2a104c31913ba01020afc15f278e01040be81e7015e2be20f3c2a115d1057e50b94cd015f17cc811865b28ad01066ea8d9119e2376c07180450082000621f8000815701441d382070f7902666d08eab1b963594757804500821f3c081803507922ec437f81e71f7e48f44ed8583041a4dfc72f4055806e067400b85210342071c0e2866b041100de01b851d002e015404c8f7b027a06cc26186670155026601b801700aa006425380991202) (ReplayFast.packedGroup 6 0x14fc008800916ba2d245a380a301fa127c3c84011800a0e1c5be8a588017002c065400d96a62912005c00b02c600347118eca801b02bc0059269001a16e42d4827b16c22a82006d2dd0365002e057862f0c7618f429a85370a76189c00683c118821f042808407001616148bf82f7285630440c388ea80170f046208aa100ae0f0409880050606042c008928d18c22f245bd800b175d042e1e085b10b6e14d429b81d281c74a8c5ef40d5800a14d429b8585251a1b9c6308b7b093e248a006c12f015e04c42dc85350b5214dc29d8013039e00348bf93710492388c085400d815e2a8405781cf18564a8c31e808b01aa0bdc07181ef0b62003431786c30d7e055428080b7035a18ec31784c5000a0e1c29b8539171a0ee41f1832325e50556313883681ab16e493980d48217304470a815481ab463c3f440af815e032e4cd8627106e1402057c0af24d2058c0af810b03663d2c203863b0c5e131406a85b10c7a18d429b85390c4e10d48389319217e01f480c80ca821718ec317863d0c4e1f0406640af8b7218f40578a5f29b209b41a8833d039e0bfc17a40af8a5a02bc085863d07822eac2dc863d06820d7c361410b815e18bc31e81cf16f20c42057c52d03a218ec31783c1098a14ec05785b10a6a14dc2c286c30d7e0ccc0d680c114ba1c8c08541d183a2073a0e9d0db07aa0bfc22c8b5a83a318bc2d886c305fe1afa0e7c63d0c76045403081b2834f08c48d1415985c605620c5c5350a6e161437382d8830f00145e9853d184d057e29a853b04e60bac0fe400b893e002a0acc5b90b5249cc10740e3800a0e1c2d4853b045a44b202bc0571782038c5db415597a6105c5f641399846309c3d38b6c821704c408540d58e8a0352098c00507860f14629412f8a5e478a085c0050072277c14592710a5e2fca078c16f01de09b40b340cd8822076428040cb91de032c06640d5978605545c040cd802600141c389c100722e84629919505bd032e0238045170902be13981f68157007c032812a8137128c64e409993ea533a04bc06900ce162a049c6390222520a046c841062101ee186925d041501c6012812e808337a46aa81911b8500de3358312800300dc02081710002005c03892f7152e463c82a814b013e2064944807b011a0f7c3158027204e147c0d0893305b102360008ed500f701ec00b8001008200dc0b88a9720aa052c335918f10324a24192822d013e01c428a87d90c7e409c0d081a7019a1a641a5827d164e026c11f805480f7005c0008041006e05c454b918f10324a2404f8071069a3b5428a87d90c7e03340d0902680e3005c0008041006e05c497b9055029601c404f8ed507be009c28f8b2305b101c602080370a3205c497b8515002e19ac54b814b00e213fc5ea82b925120c9411684791202083482a800109520b645aa842b16d20a240a780fd0e1216243c18ba7057a3c5a038c017006e01040b88325045a4a24000809f25ee0d3476a809f0cd6052c2548515274a009c26182cf15fe48f4767815f0545010601b8041000201c416c8c13288d01c603d8675006e01040ba801709ae13ec27f918f064a052c04f8067011a01c434c86970696076441a85b5047e090c08f882725f606d2038c017000200dc0388040811b24045c9407b8002005c04f834d1daa005c01b809f069a010400080718296463c98f8c13095245dc2888ec9052201c47384041808200dc0008017231e052c335809f0986131431b863b04d214b4294807b23ae024404983b5069a1a6427f844a80f7000400b80370cd6052c2628269004e463c54b8041036606e403d8529274a140404f94dd0a5a025c244407ba18a1fbc0364041802e0104045814b0cd6027c9d2808c808301ec00b814b0cd60ac40a481b309861314030804b25ba240431b85df00810236a6e805480f7005c7bd8269239501c63018ed880bb13fc2ed93ea806f01740008017013e01c401b81a104563f8c28a862b07be1a7a01bc071038e071400b866b029604f4000805d013e19d401b843500f6042c057809909ae147c28a8c051512437c4568ed5072e1ef41a583df0d2a2c7c106862b0196062c84081a719de2a14499808c8133005c000805d0cd6052c09e8071006e01ec0a4809f099208ac2628051074603340d387bd06960ffc59c809880f710d4335814b0cea073c2ee81d900f6135c28f8515180a437c76a8eb50d361ef4132827304da18ac0c5820d08aa420491e8cef08f202bc78e8b21011b02ac04640af97062792055c3cb07863c1a03dc1cf03b2177421a88b3013e19ac0a586750952132401384c500a20e8c02090c522a21b8c31f90f90f7a12fc38f827321020834114847902b20ae403d80ab10d62d545b480ff01a902ae0468d851dfa375c1638f16811b12fc5d3908c806f01c40e381c5002e19ac0a5813d000201743b7809f006e023426b851f0a2a437c76a839707260f7c48d862b03163f8c840839919de0d4c10080ab150a24cc528808f815e292a046c001002e19ac0a5813d006e01c404f805d004e130c26290c50c7e1254985908101564ddc1d990cb00fa0f447dd820b0a4a074c066834b0d3230d413e407b94da279201bc0170cd6052c09e814900e2000402e876f013e19d401b84d70a2a22b476a834b07be18ac58a818b2102384c05585fd011900de0e3876f0cd6)))) (q (q (q (ReplayFast.packedGroup 6 0x6c1a284ff206600041a2817901e2403c000833f013e0aa454c897b05424392096c09f153503c616c8c1f157d010e1a29145248e459c02180cd855245ec85a409d8b8a172c55540998b8a02a43ad920f0825010e61f804300d901c60648c3f26fa4a548a28070812f2804065898081270a3c61f403b931e45144ea401b8036145c8f2803a812302449b34079839606c4096403b807601e44a4403b80f200ec04c84f915ed01e601d8079012613e457c809f025d024ea7180798076006c03c84f908fe028c49a892b123a24ec48785c30c8e48da03cc0a3019a01e404b824b050d01e6051801b08ca24244a3892900ef191c394403b8076252401d801b08ca024c0a3847f00f201dc04e80f1041f141c48a410b813e23d2078c4dd013e042a04ec923048e242a03cc929128e191c2e18ff500f1024e01d84dd0036140423f888101e201dc0498a4d013903c64948947098e2462049c90b21e2243201dc4dd0036145c01d814708fe108407880a301261f64083848b0be60d4c0c98507151d064e7168ce10d5e064c271409394422b04549817d283e4822002c0050125047e002811e81ef001407b420b800a3062104c0050dd107f60028b8683ef001459d41df800a4ffa0eec00504b90766002948283a700143d741d1800a1e6a0b6c00502d9073e002837680b7001402d41bf800a218a0dbc0050941069e0029364833300147ec418b800a0ba20c3c005089905ee00292ee82d7001422a4167800a4bea0afc0050979056600291fa82ab001420d4109800a0c52071c0050211035600285bc8077006c0a3847f01aa03c401d40d58036051c23f846501e2028c06a817d143d035606a86830fda1e643fa87ab01c64fcc83d8a8d0b2a50e2071ca6707da038a0a3c4dd0a0104e69aa84c28263518c32e809f1255006e73a86a5003617bc296410b82162b1a04ec92d048e243203cd495128d006e03c84f91cea1a94098801b0a5a0274352810f10f621f44fe81df1545006e0988e750d4a01e427c852d003602760878aa6803700141b0800122021a941b285ab24061b5412785b50b66060400d837d085a027408790cf12f904c673a807909f204c409c8005080e00041b082c30cc24404332809f0b56093c36a860d0226430c154849d005e111c1c0837d011a161488981a91d2e3a347438e7d1d06277c3af41319cea01e427c8131027303041b181068263001433286a506be14b496d86d502f204c43f687990002093c24584e707da06fa098c68323fa4472097caa50ff6284201dc7df007627ea08ac0e11741042e1a98107852a40ba078c09f0145038e273848b0fb103563238abe812f1a0404b911c819b170c2e789048133026428040cb82fa05ea058d3ef072902669d280a280f3026429686c30d4a140484a8078815f1eaca7940998a0214b404c93a50181026684a86c2812f52543238924810739dc19f4079821e203c47b880d1246077c49340778bca17c44894061821e24a200bc5f3036d00562f9819880271b044a1401189fa30ca006c8cd116d0026325878a800b002400688ad000a1474317863b00260042002c009000a0e1c2a585370a6a161462a8c6518ce00542068b3d12022d7c5c6843f0e4214d453f40158a6e14d45a98a452076292a009c013294a020a009c00918ca14dc29a858518ce3174317863b0982312c25586e0801b003400485370a6a1614633927d29f61b0a008c5370a6a1614004800518ba319c5bb849f24f900366348009801a145400680090a360a9c04b8051009e013429b8010801b002404b8051009e0134317863b0a6e233400685110a2e004629f8106801b0024028863b0c5e2334026800d0a2614fc44b400d801218ec31788cd00ca01a426d852c801750ac18b40098012145c615800b0026002400585171856146428b800d00220774937401182b249ba006cc2b252a009486b926e8017002428885170015002600285350a6e002428980111336005400b8f63001a31c200bc5130a2a30ac7c8926e801b316c5a18721081a003200ac0110012144c28a8d2901c5004600880090a2630aa008c0090a2614540088f9101e249ba008c63d00221c7c13684ff01320d42008c5130315002e002838716fa49f4a4040098b52189c00484ff0016146c34e818b0022004e0d38eec802316a4313869d03b245bc2d8862f0d6e00141c3863b0a6e14e4008819d002a067c05884c500062e3447f83b907223a9a008c5b10c5e1adc60681d922de16e431e80110026219c058834111fe23dc1ab8554802745bc2dc863d10ce068c1a08823028e0302008c62f0c4e07648b7863b0c7a18d4262882501c607640c58011002d002e00481d9000a0e1c31e85350b5214dc29d800b0a5a1a4c2c2806102c6004c8e792bb22f601e489682f08027004c29b85350b0a09ac9468c61179231b45ca8baf095a1faa030c5370a6a161415f813880af0d5c47c40118c7a27d48bc400b89f613fc0ec80cd278602fc03b80750b1614b43498c410271002606580090016146c6154009801616c428d862f0d6e16dc31d85b9002200241e084f70a020184136805701a901860d2833c80af02d440e814701450046076851b02d6059c136818a801318ec31784c50b621adc00494d901460352004c63b0c5e13142d886b70262001431e85370a7204540308b8d0772) (ReplayFast.packedGroup 6 0x1e00380bf001e3a54055801a800f001c68480bf001e37cc97a816f1d32371c21f91af095212c468a8e84800f02fc0078df301c23a54025808525ba2404072801b22ee109497a816f1cee39fc74c8dc7000e03045758547041a16747424007801e3a5404280bf1202109473f80390096006c8bb80a5181e4b3407180fb02de03946f981510952135c25c813725e63a14382820d000d021602580bf001e3a546598085022e30ea042c04b017e003c6f980e108ca05440e187192106021498480ad1cfe101c9858e851d3214b42a38134810b003c74a80851b8e045e97a801a817f003c6f980e102a2358405f8b91020f27140e140bf9ac2003c6f980e1020e3a3c968800f1d3237cc6e380bf095212c47428117035a39e41b38e6302ea345208bc00f1d32371c6f980e102a2342421f8117184a070a08bc00f017e12a409980f79ce22b8406040bf801e3a646f980e102a204cc60787cf0e0a1c2437f87690eaa1c5c0e18e71017e3a1408b8d09087e143c285835909ba39e48ea83330002030405280f6822f4b7448080e50bbe09940d6816b28a902fe48f80bf25d9041e0078465294d003e74a85151d1e003c6e381031d3212b40838e8907921d0a05fcd09080e2402007ce9524c635840078e7f020e3a2428a8e991d1e12b41e4819f1a122e9c36b87cf1d0a1c149858769080e4dca007c38724c6003ca6985151d29003e0cf81071d12045c05f83c31a122e9c23a877f0ef61d84375838b001e031208bc19f1a1210fc74c40bf880e103405f41078a323a5205fd47d196502c617f83030352094a045c1631b3d00660768d610116371c07f8e951d32146428a8e891d1e00040ad83c905a602c409289d90dea367c37581a31a122e9c00c40b1a9a64c4c2128029016202fa045ce95033e342474c936d1d1210fc5d3808b262a51f42038d610a2a067474794d31b3e056c25687ba81e30bec26240eb8002146c28a84c3018204648b380a281a3046400140cd803614a2061c04d215902f61f585ff046e4e4a04bc409012d02761a2800080e3171c15287350f5601c2001c0030145026ea028051022d02663b4870a812f17942e3823b0e720a943e1872d06da182c1b8821907960574119408f85a60002041c01b0a4d01ee7aa86cd0ae22ff2039c24b129501c639681d70dbd000e00087db0005010e1218c1a8037006c30980418086006c27d89370086006c27f84fb0cea01cc00187d900e21a3c3498f0b05b200040a584c30cd60b040db81d3014a1794020820b104e090c06681b300020b041728a1080830aa404e82a1008210446f840718002000c0a584c309f6041c33582c1014a13fc33a91450a5a0aa49be80c3036601540388b630d3207dc7c882710aca50c2039c00105820d741a2910328be0b4492c833b0dee1dac15481f300aa06140b1917b00f5015615086c68087006c309805500e60b6400d84ff0086241c02183eb0b8a005e00b88f880e7010c4a540558086006c27f8907013e252c16c83eb0bca43844974043803613fc27d86750002029402186c1228a14b487b937d00aa0304331944b208652ec0bd892100d606ac09c4055868a1ae2021c001003613fc27d867500aa010c2ee91450692145c0758c4d00061f640a581070cd60b0424b849509860d4c10581d3036e4fbc1ca83992a1e00c415c8243019a06cc0fd827f01a2457c8e782ad017a21fc58f8ae300e60bf42838ab714522e841fd821516a6023a021c0550002029400d84ff09f619d4021800301061a3c349814b0cd60b0426181d3036e0aa404e81b31202025a041c01b09fe010c296937d08ca000c02a8001014a13ec33a8083091e02640a581070cd6130c1a980c300e206cc34c81f70bc2113c0c9850714510266001852d26fa00044b58a5113e20a9433582c10552072461d4083946a27a451889610bca171c1ab82a50c46182a021c0550002006c27f8345067e010c07582a90106025e6f882a104ad020e1548179290e027c1ae881506b23992021c0010086006a02ac0970106000c000801b09fe13ec33a80990bba45141a485170fb2052c083866b058212541a9820b03a606dc02a93ef03ae090c06681b302f2088c9df85450bc2043c368809b100a196c08e8a7f07f62bf2066c90117ea09fa04cc0970106000c00080a5003613fc27d867501321a3c28b86930296041c33582c10986074c0db82a92616027406681b28133000c00080a509fe13ec29687d90296041c33583d7092a130c1a980c3036605e404c93bf0b2e17142e987a312b2418c196409da61653740ef81f9225a536c13a409988ca0fac33a8179277e1e7c3b880990baa432c9b081de8133103c20983890152265204bc083003613fc27d80990d1e1a4c04b8003000219d404e814b0cd60b040d9820b03a601544808bf5048609fa04ec00102f201ac9f7809d01e20aec50040f187d6280c3f2823d035d03364808c3d033207946fd4097812e033204dc7d9020e122c1a994612695026600d84fb010600048a2852d08ca03342f9809b01324e9a066cabb13060f64501409b87d6026c04bc5f3012d02661f585c501320aec4a9409b95760a7c4c140718126033403840838002006c27f834501e2010c087809b1cee020c15482631be1026e0bc9487201e0004154833f04c606148bd809b0152027c4c440f18002)) (q (ReplayFast.packedGroup 6 0x5ec70993ad0ad1045e10281e2821300a42ee867501aa0fe41fa8079032204d4335813d0292008c203805d002213fc29580830d1a135c0bd82b117ed02e613291ec816b09940844029826a00040c88021002204d4203817500ba16cc1a384ff080e177433a814b028e02d40d982b1166610c49b3848702ca00a49f881990ca21f64261863f02da4d8457f803703ae0c6447885a511f102d633583470bca01ac0d480b50fb218fc17288f8816b13fc2ee851d033210c405a80b9022d06a627f85dd0a5610bc34680b717c9066628e9442832300841a38135080e05d42f2805d00022204039806783221aa2010c4ff080e01742ee83f70b4213bc200868d0c7e126c02181f100424fc4033817b83d61d4c9da82051e9100860218020802313fc09a817b07ee16849c684ef0a46067431f8631002202dc2ad81c5056d05ee27f8135080e05d402e817b26f23fec8928521011e051ca858195910218ac2f2866f00e61aa440188010ffe404c4788937122a24f424783ed0afe1ddc274914d11f105ee09a8001037a101c0ba805d032a0d4c0bd8b05041e24da0bdc35302f506562038175068e04d402e8195218a23e45ff862b0c4a22040a58141038e0ada0cac135080e01742908195110219ac3ec814b038a071c0e0419589fe0a6c0ba4021816a09cc01093b50bf9064e1b48006811f04d4000405d80ba023a0b2c60f0c2a193c8dc88e680bb0fcc33a85dd026a017405b8165068e07f42fc817500020d640c181918ffe3d540c7c0c525b223e20c1d023127d05eea74880682eb04d40b5c0011295059609a8ffb201e0594000806082cb13fc892847f026a000447c80c5127a1c0436c893f226201ca047c08f026a0004474408f811e241a0afc41900010546335820881db03b409c414d8542025a076c147146603b449480a529bd03b607684ff083103b605280ed068a4de2076c0a501da537c50140ed81da13fc3608983054a0b0406081cf0cd62a940be82a90bd20b946e240eda28a47940764147946613fc0a3814d0bb603145008419017e26020a6c2d30271051e27f85db096a04e60008924820b179408241358832036c8a24133a766012a097c055012d04961a285cd1f02036e28b851b0a26020a00cc01901b5033600c80cc8107006404140438032010a020c0190081006e00c801a81eb006407a411980321ef2068c0191119030e00c83dc815700640df407f8032217a03cc019109901a600c884880cf00640c14065803220fa031c0191075014600c8834809f0064419404d803220c2025c019104d00c600c88208047006440f4021803200c200fc01900fd00768f3821a8033007c40d80190002012c028806508b62194447801d00c6019c0f68345055e0a84404401f9036000400e804b00a2019422d8019009a07b400f834500f1007e00c8a4e803b006440d80a31036013c0004019818601a4290805100ca012c22d801f003a008401188ed003221a2034c04b009a04cc0d9406581a202ac40d806500c6019c03480011f7a494c2918139107a440415581178542001a068c0ab00a201347de851f0a32148c2618117111d024e0498ed481570494068881b00ca018c03380690002029409c883d025e0ccc055848926f2028c06181190177144476a40ab903600040528051009a222c05585170a221a7409a40ab803a206c031805100962bc405d80aa8273206c031806903120304061939f092614447ad8488824b0684068c81b00a20134092851f0a32148c26180d0826b130c05141339036000400f801d013e073c0c740ab8156339a097c06500c6012c026806700d229ac41e4125809a012c0d941198a3a030a027c04f009a19941b18c46822f01440268b58820b4b5c3e886528033018c03382a1003103de0a68b0a81db0aa432b800681cb0a7447040e3915206d206dc5df01aa090c14240c5800223c205fc5e50b8e0a9411d92d70e721f4411740b1843a088430340ad853a001a04bc2a9000d022e11c8070810f17941ab80972009014e0af902480330abc003400f820a47d2003ce95000e367c0078e8f0a2a14440b18e891ac2014c2a681a900323422029c087001e3a3c28a8df3000e367c0b18d6102ae144474480e11d32070c38b871d0eca1da402984d709763a1421d930526624bb41ba8e7e810f12a4029c00f1d1e14542888e89000e367c0b18d61003234240d4854d1be603840ab81c30e3a1da4043808901ca014c21a8f4a810f001c6cf800f1d1e14542888e8902c6358400c8d09035215346f980e102ae070c38c908302d24c5c13c405392024c4c20392f91cfd00666f98e990032014c6e340858182028c7d9800080a7001c6cf81ab0162014a00cc15703221bca007c0071b3e0134266801b0a323a6400784ab1d0a058c0038d9f033a371c74483c91d3205942668d61006a056c07f8085196603b40d184bf1a122e9c21f91a10dde1be436d820d0032276ca698122810b00d40038d9f033a371c74c8e8902ca036c0ca81c7034612fc684843f23424c043778e7f0db608344ed400f800e367c02684cd003606746e380071b3e0134266801b0a323a2474c81a31a122e9c21f8087018a1bbc3c9800f1ac2056c122400f8116001e099800f1d2a001c7448511010a006c02580c301ed02160078e95000e3a242888e8f1d3212b400d80c31021) (ReplayFast.packedGroup 6 0x3f498e907d007901ae01c80a880cf003c6d680250dfa35d2028c039001e1e3a01cc00f1b5a00946ba814f0156381c03f81070072014476340398156009476b80931d9201b401c805f1c0e01fc0078dad1aea03f40a7843b0962247c09b8d0d0e0a24043b4932a80a300940558c3f00da00e41e980510de203bc03180971c7d014601c80ab1c0e001c35d90b504220bf472940398156381c03f800f1b5a00946ba814f006a011401c8d0d00ce024c0368c3f1d92014476b843f1742423420382a1039a39c2033c0ab1c0e01fc0078dad004a35d40a78035008a019c5f940398072019e02880bb1d9101460558e0700fe003c6d680251aea053c1de83c31d8e3b041bc81070156009403692e91da900e60558e0700fe003c6d680251aea053c01a804517e61b2c0368c3f0dfe4b7400081ad0f9e440425480c0804b009402b802501563b3c1e4800f1b5a00e46e8804980ce3b5a01cd263004b03340b7800f1b5a381c76b8c2d00fe0094254812b25ea016c01680fb1ba212e495787eb1d8e1c1476a80c90ece14449748ec91d8210ec98240259c0e01fc0668ed702de003c6d68e07185a04ac97a805b005a009407d8dd100723b1c2a384b101924abc76a92950e0a4ba4764876725fa3b0201cc3d300a253d2007c0af1d9e49840578ecf011e3b2476383bd0092003c703807f010a05a40a58c2d09b64c5c1f08ec11db200e40358bf302ba055c74e8d75060a062a035c221042a01aa047c0af1d9e05a40a5937a810b052c007808f0356479404240af801e1334066407f81b201fc663406b80d63a72007c14b033a02ac76b81a3034a003c76a85191ba235d407f8ecf02b6343476483c901ae10fc8d082030dde101c37c80af0002048c48a94532616116a057c2d32246030409040ab8a2a3b52054c01b1da90036124800c80f73a7410c807b1c7d025e10c8e9c811f058c61f407f985a038406f80d31d9239c4686890125ba177c13081871e9501ee74e8c2d042608741108e531ce23b648e681dc80f310f403bc19f1a1901ae1818e5280bb0efc1e28ec706f23b0202bcec90a323b52028c66709b501060238949008201dc492404f802a238a023c915008e252c03591e4808f00c4057880280431444010404188ce2452018c041009e24541ac8041009e011c028807b1eaa4b6402b8031002a04740c781cf026a237202bc91711e604740e7893880a300c447c4047808e1a9404f807328c5011e020805111f20d5c02387d3002a1a94a1c85c50b86017402b811d11ba240c002893880bb236447e8005122d015e9cf890729e62452028c04106b20a4c81180470fa6005435288df287217142e1805d1281011e0188041008e013e1ac82930305011e023820f009d011e0238936809f015c5824047922a119c9cf8906806319ec00a85e50d4a315c0988dbb06ba027c46d824128824004a31893102f2186430786850b2628e42ef8f371f3e220200ac08f125e197404b808f00f2171c12485e50152003402883590472518c06d905b10061cd439e8015126e0624027803103ea01fa00ac5e506b21974a3188030e7a278406b873504aa0f2c00a8215008e1244282865d28c620043c683590eba0dbc5f940a98152200c3ff87350e7a1eac7aa8097054a17941ac8299010e23e2054c65d0bca015c7f540978eae3ce4a76892f011f02a403c856f0156200c3ff88070e6a1eac7aa86d3011e452c40580870215023e04b80ab100e1b4c3ff8f5510061eac39a8813010e023a04bc0ab10061eac40386d30ffe3d543df87352a12021c04b40ab815201e42b78359122a452c0c140a98492179433782a906b202a43a78803023a24dc04f81cf031d02a611c85c7054a1cf43d5829720b610e421f8c071f05025e04f88f880f3171c15286ed0fa23ce41ac94630ffa080484d85e504720a5c79b866f0c2e1d242208078811f027c50b40518f56014203cc1830496408448a406b8d820182033c10310d9014640180418496518a010c5190081004e02880290042004c1ac8aa502f2027c032c7c51531004e010805106ba004c7d94051804200044914021827204d409c8021024a2ab2014d16701b61f6a010c02100a200a4052834526f228d44c18929067e02a466080db198d0146360814c805300044944021954a26040a380210a0a04b2010c3eb0bca1704298867104723cfc79b40118526285a006c2a5012d001627f8135080e05d402e800526f24d44892800d000a3fec008851d2a164de2008c00526f218ac314862509fe44949a88011026a101c0ba805d0bba020c01084d709b22fdc05b801f013e0ac40a5806b29ba132c93f83b305de497c92d820704f6018c01b4021a24a0174006c001032a051a002c01109fe04d420381750bca01742ee8675068e0084014808f00f201ac0ec81a702260014295868d159e02ac32c888100cd001601485dd0cea02e406a8079068e00840ec8113028a00140d394dd080e01742438485016a0644335811f044600340a0805100ca081ca1840b9880e01740108029011e01e42ee83470cea0764089806b09fe16ec12f8265017210c40cc87d9054222047484079880e017400884ff032201e412180b926ce506a03cc191026a19ac09e814900520044203805d0bba19d406a83f507f2008c03c8109090a045c03284d90286009c2618177289e))) (q (q (ReplayFast.packedGroup 6 0x4401480011275004600880290006066c01840298006066c024813529863ecc1a28029067e00840c081a1010600ec1548055259a0612008c003006600bc0018033009213eca61801105b2102452040338002000c01885a109f61a8448382d907be011c31490448063000449b40118022000447c401180061124024400d800600cc09a82a9015a000c019813521be13ec097800d0062000c01985d5248e04d486f84ff0022259ca0b89588023000c0198135029900360018033026a00340a6897e801b000c2ea8033248e004400689fe802300c400190df09f62a9427f8a33019605f42ea8033248e00442f585e50be22ac4530829306ae0192008c011157500ee154803d007500ce0008031800600cc86f84ff120e0b6400190df004213fc328804700824c2c22d8901006247cc19883db22be03a2018c2d90006437c0188f8080830b6400190df1f021944885803184ce00c2019c2d90006437c1548031854200ea013c09f11b5004615280ed154a08d450140038006043c00e8abe8007000c00880330062000406081cf1422141c79b8011000600cc16c8031000203040e78a11004e318c3ff901320a603b2018c2d90062013a019c2d900b2009a008c2d9004e000c020803101b60aa402989fb00ae28440198505141200441ac85e520461c04401808b1429015e7ae8057002900ce1528e90804f000c020803112b60d1400088e28007098c06d82d9008200cc0338357006208f4001898f004e186c32d865d065226644c490630526201c08e8974804f1794917804e8007036c16c80410066019c018868d00d208f41ab801d004e4e7c7f687ff1eaa0cb40bc800311c501a611e82d901b601040198067006225a42e283570bca4704355921506e21f441f581bd0c0e182c4c7856f08ca100429393f52195019e1ab86910bca08ec96b8409017e01c48e0872f0fa221643a7808680670d5c020869105b2179406d826300ce08ec39c810525ae102405f91c100661cbc42c8a4706e20db4858857b0afa057406c92a680cf00c4033898f105e20ac13182d917660d5c02085990d1a179406d80271fda2f3c40187ff100e1cf43d58f550da6182c1b8836d01c205744c987b30e960a0c19740278cb619744cc8989226a009c7da406784c60b64020803117660d5c34885e501b601a403383eb047a46f2033c995105e20ac5d9832700ce0d5c2f291c10d5648541b8836d0fa20fb4058815d0c0e182c2bd811480d30d5c2f2823b0e72041496b8409017e470490a80330fa22164523837106da0fb482d857b0afa036412840418062036c15482631cd900c616c80db003a10642ee800500d600c446880010082241a018c06b003a0b6400280db083203141a380690062241c47c87ff008e0d5c7aa9161282901ae06d8419000201ac1a3801d05b200140188937120e23e440185c507d60d5c2cc949680d7007416c80050bba036c8928069006224dc49e8925120e02f4401406981b6057a029c34500a5016606d8053054a092415483451cd9014e00080148077036c0034039803a1b0a017c2d3009213ec01d40278c7e0b2c0888068803b009c00e80c10d65009e33285ab06c619848f3801d01b619dca32814b005e14840e384c30456009c02c8053011a0254a6e81ba805f052c01c902e803b0d7c03581c5038e1b540ce801d0cca0b2415b401d80d61b540cf819d23ce0d7c330852301b60b0c332808d013e00bc1dc80f7003901ae03580010d6501ae9eb82c300d6480c036860c80d74f5c1af910100d606e4154813f00de473c596406f81b60c0c037406d8cca0b843e5886e80d74f5c8f380db0122149c04f812705b100e601c80e280cf08e411e895a806f00dc030c3210646007a02ec35900ba0d4c1aa88fb22020eb4472829d00c2001a02fc34f001d01761ac8bf906a6018402e905d075a02b4472405d80c20b240b882db033e0c9482a822704b1016631f80f080af02740604051869a003a024c2d908320532022c2a9000e00f615080e4803318dc00c4039859a00ac086808c806b189414640258c5a18dc262401b800205fc1a5400f8036003c03f8e06801f006c0078d0d01ae015a007c01b00b2033c01c8ecf001e36b40128035033e02246e8878f1daa4c4ca298572806b006c66380dd00ad006e007801b00721e3a00dc04900723b3c0078dad004a35d407e8051176200d4106805d00920144042877f0072003c01294531daa006c0b885191dae3b2401e8d0d01ce276c0cf80ea807b00e476780251aea003c6d686d726e64d8c76340358092014401c8ecf001e36b40128d7501fa053c01a80450d961bfc01e405d809201440078dad004a35d407e80351d3a054c01c8ecf001e36b40128d75029e01eca2991c680a300e4767800f1b5a00946ba80fd029e017c1e483c5079a01747648ec11db2024c07a8e9d026e1c1c3a38051214a0c7a028d2e3083a3b52024c0391d9e003c6d680251aea014476380490e064762024c0251aea003c6d6814f0e361dfc02481c31c0d012676a80490a323b22024c04900ce3742024c0391d9e014476383bf001e01246d6406788ca00e476780511d8e0efc03c847508f601040cf845a80a300e476780251aea01440338ed528a6003c6d6930b080e1094663806b00da374404286e5266a01da042c00f1b5a00948278d7480db) (ReplayFast.packedGroup 5 0x6c01981e68037006c010c0212891002600e80030296009426b8001001e011c0148027000e00240308b7f179a065c63580351689009e124814b0cd612a416080a505a60bac1718027286200e4012816f09ae04ac016802b01f6079c9998c4517322f9c60e8c730276086429e87070e4e078201cc05b02b2033201ac0b7002d009e26181d10995006e5b982d8801700c42fb8cf91b2e2ea46a54005807a00540028044800f007462b801a800b00741208fd1000a099c00a8263000d00169f28001013e01cc062800500160b642f4894b0d521ffc36691dd004d002e9f2800127fa027c4408015048240040c09035013e0b64150800722be30d41128161150a034422d90dd04b64b4c04d94f4800b0904800818127ca00041ae809f27fa3f4406282c90cf60754002888105b20054150800704de00d48af8c35009a04a482a8f8527a64a2c04040058482400416493e506ba3f4400a800b04b2067c002400b802a000401a80390cd2002c4374039a7a600e201ac625001600d201cd28b0b01006e024803c8023005ca24400d89020042004c01b001a00e429081c700c2002201cc4d7007200f2006c01b201e003200dc01d001a05cc00d80f300c6415426b83430081006e00e800d02e6006c1928343007a00ee08c84d70005006e19082270a42003400d824106ba40040cf8258801b148401d804f0a420d74006404f803a148428a8ee70006017200cc1e90031012600081cf0005011e04f8002804702940b382fd0265006624b802300310106001803d804e00744a588f9007a1fb48a38924801f0054007403d847a0d6ca2e401d803a479201dc09f001900e600180c10a421ae2001c003014500ce00182c4805f000c5d5402980060d3a013c0031291006e001834c802f000c2804015800600e2009c529018614aa008c4d7074653840d184c2801b000c02f400980060142002ceeb032638b2001c00323ca0024006800505b10036014803b0002013c16c4009805e0024006803b0022004c1f58033127a172c00b40098012004e0198906801300a4000800d127a00a4062801109ba004c1a3838900121e7c3db8f4d11c5002601480c5002213740098347007622bc0139053277e0e242e583eb091e076c00a81ff020200243dc80a701421dcc3c4840f031a0f2408d847b0132006a01dc02902d500ce0148000803f00cc00f4037838e0464019c469006d00c65ee8e1c805f000c007402985b204d4001814c8023000c008802909f601240b54029802200340018ae70052284c49d800101820b4ca6194b5148608ec5528af50c960e2449d82a505024f9c53e873305261e948ff8aee8053)) (q (ReplayFast.packedGroup 3 0x149400b800d08660064008400d800e0074001814b098600041608151092e033401b83d10a4a005c1d3800d001e011c0148495008617f40aa4011801e00740238029055e11da005c00f003a011c0148003000200240a88497004e052c00382c1096e135c26c8037003e038c00d8b2d0046031c059800b007e0042005c0cf00ea136425480130186005c5c585f70062101c00592ed173a2e943d4877e8037007400180010012054424b814b008e0b0426b803709b2007c0078029004e09cc13381e90096031c01080f880130004007801d0006011c0148027029619ac1608637004a132c00482f5005e50c413381ef0076) (ReplayFast.packedGroup 1 0x1400a800f003a011c01480030296001c00082c10012054424b84950086002c26180cd038e00dc03e83d1079e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29057 : (runProg 6 (evenMask 217) (s29057,get4 s29057 0) p29057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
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
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h23 h30 h32 h46 h60 h64 h78 h79 h87 h91 h96 h106 h111 h112 h120 h124
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29057 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R (R (R Z5548 u60 60) u106 106) u124 124),Z917,Z917⟩,⟨(R u117 Z1914 117),Z6470,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2871,(R (R Z7449 u30 30) u46 46),Z2871,Z2871⟩⟩,⟨⟨Z175,(R (R Z4574 u106 106) u120 120),Z175,Z175⟩,⟨Z1127,Z5742,Z1127,Z1127⟩,⟨(R u112 Z2061 112),Z6734,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7670 u111 111),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4840 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1374 91),(R Z5858 u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6972 u30 30),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3424,(R Z7813 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z637 79),(R (R (R Z5154 u60 60) u106 106) u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1700 65),Z6174,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2691 u60 60),(R Z7157 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4146,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),Z5586,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1965,(R Z6546 u30 30),Z1965,Z1965⟩,⟨(R u57 Z2928 57),(R Z7476 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z238,(R (R Z4638 u60 60) u124 124),Z238,Z238⟩,⟨(R u32 (R u23 Z1191 23) 32),(R Z5763 u106 106),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨(R Z2157 u46 46),Z6787,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3208,(R Z7702 u111 111),Z3208,Z3208⟩⟩,⟨⟨Z461,(R (R Z4863 u78 78) u106 106),Z461,Z461⟩,⟨(R u91 Z1422 91),Z5962,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 Z2499 112),(R Z7023 u46 46),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3488,(R Z7844 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z734 79),(R Z5189 u120 120),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1789,(R Z6254 u30 30),Z1789,Z1789⟩,⟨(R u53 Z2732 53),(R Z7244 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4310,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5684 u60 60) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1992,Z6622,Z1992,Z1992⟩,⟨(R u121 Z2945 121),Z7533,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z281,(R (R (R Z4712 u60 60) u120 120) u124 124),Z281,Z281⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5788 u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2236 u111 111),(R (R Z6844 u30 30) u46 46),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u112 Z3293 112),(R (R Z7747 u30 30) u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4896 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1499,Z6022,Z1499,Z1499⟩,⟨Z2582,Z7071,Z2582,Z2582⟩,Z3566⟩,⟨⟨(R u32 Z772 32),(R Z5373 u106 106),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u4 Z1828 4),Z6326,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2754 53),(R Z7306 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4511,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1105,(R (R Z5713 u106 106) u120 120),Z1105,Z1105⟩,⟨(R Z2028 u111 111),Z6682,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z3036 121),Z7641,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4764 u78 78) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1325,Z5823,Z1325,Z1325⟩,⟨(R Z2316 u46 46),(R (R Z6882 u64 64) u111 111),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3359,(R Z7786 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z566 4),(R Z5128 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u79 Z1595 79),(R Z6090 u111 111),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2646,(R Z7117 u64 64),Z2646,Z2646⟩,Z3635⟩,⟨⟨Z890,(R (R (R Z5412 u60 60) u120 120) u124 124),Z890,Z890⟩,⟨(R u68 Z1864 68),(R Z6390 u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2806,(R Z7401 u30 30),Z2806,Z2806⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4002 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z958 91),(R (R Z5556 u60 60) u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1928,Z6486,Z1928,Z1928⟩,⟨Z2882,Z7455,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z202 65),(R Z4586 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u23 Z1134 23),(R (R (R Z5747 u60 60) u120 120) u124 124),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R Z2079 u120 120),(R Z6744 u46 46),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7677 u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4848 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1379 91),Z5862,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2418,(R Z6981 u64 64),Z2418,Z2418⟩,⟨Z3430,(R Z7819 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z5162 u60 60) u124 124),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1729,Z6202,Z1729,Z1729⟩,⟨(R Z2715 u120 120),(R Z7168 u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4174 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R (R Z5660 u60 60) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1971,(R (R Z6565 u30 30) u64 64),Z1971,Z1971⟩,⟨(R u121 Z2933 121),(R Z7484 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z248,Z4674,Z248,Z248⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R Z5767 u106 106),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨Z2189,(R Z6814 u46 46),Z2189,Z2189⟩,⟨(R Z3232 u64 64),(R Z7711 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4867 u78 78) u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1469 u30 30),Z5978,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R (R Z7035 u64 64) u111 111),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3496,(R (R (R Z7850 u46 46) u64 64) u111 111),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5337 u60 60) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1802,Z6274,Z1802,Z1802⟩,⟨(R u117 Z2738 117),(R (R Z7253 u30 30) u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3754⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4386,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,Z5697,Z1076,Z1076⟩,⟨Z2003,Z6634,Z2003,Z2003⟩,⟨(R u57 Z2953 57),Z7567,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4722 u60 60) u124 124),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5795,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2240 u111 111),Z6850,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3321,(R (R Z7758 u30 30) u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4901 u60 60) u78 78) u124 124),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1544,Z6034,Z1544,Z1544⟩,⟨Z2602,(R Z7078 u46 46),Z2602,Z2602⟩,Z3589⟩,⟨⟨(R u1 Z814 1),Z5382,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),Z6342,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2758 53),(R Z7343 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4540 u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1114,Z5717,Z1114,Z1114⟩,⟨Z2034,(R (R Z6698 u46 46) u64 64),Z2034,Z2034⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7645 u30 30),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4787 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1330,(R Z5828 u120 120),Z1330,Z1330⟩,⟨Z2321,(R Z6897 u46 46),Z2321,Z2321⟩,⟨Z3378,(R Z7794 u111 111),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z5135 u60 60) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1614 32),Z6118,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2661,(R Z7128 u30 30),Z2661,Z2661⟩,Z3647⟩,⟨⟨Z895,(R Z5522 u106 106),Z895,Z895⟩,⟨(R u53 Z1877 53),Z6402,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z7424 u30 30),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4016 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R (R Z5563 u60 60) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1947,(R Z6494 u30 30),Z1947,Z1947⟩,⟨(R u57 Z2916 57),(R Z7464 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4609 u60 60) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u23 Z1146 23),(R (R Z5751 u60 60) u124 124),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R u57 Z2095 57),(R Z6769 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3199,(R (R Z7682 u46 46) u111 111),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z430 65),(R Z4853 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1390 91),(R (R Z5867 u60 60) u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 Z2491 112),Z7003,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3454,(R (R Z7831 u64 64) u111 111),Z3454,Z3454⟩⟩,⟨⟨Z653,Z5171,Z653,Z653⟩,⟨Z1761,(R Z6218 u46 46),Z1761,Z1761⟩,⟨(R u53 Z2721 53),(R Z7184 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4186,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R (R Z5668 u106 106) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1975,Z6578,Z1975,Z1975⟩,⟨(R u121 Z2937 121),(R Z7500 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z254,Z4690,Z254,Z254⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5779 u106 106) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2207,(R Z6825 u46 46),Z2207,Z2207⟩,⟨Z3237,(R Z7726 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4874 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1473,(R Z5990 u30 30),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7048,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3528⟩,⟨⟨(R u79 Z752 79),Z5362,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1813,(R Z6290 u64 64),Z1813,Z1813⟩,⟨(R u117 Z2742 117),(R Z7271 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4410 u60 60) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1097 u30 30),(R Z5704 u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2010,(R Z6650 u64 64),Z2010,Z2010⟩,⟨(R u121 Z2977 121),Z7586,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4726 u60 60) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R Z5807 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2264 u48 48),(R Z6860 u111 111),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3337,(R (R (R Z7763 u30 30) u46 46) u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z551 4),Z5103,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6054,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2609,Z7095,Z2609,Z2609⟩,Z3595⟩,⟨⟨(R u65 Z845 65),Z5389,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),Z6358,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2762 53),(R (R Z7361 u30 30) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4545,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1118,(R (R Z5722 u60 60) u124 124),Z1118,Z1118⟩,⟨Z2046,(R Z6710 u64 64),Z2046,Z2046⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7651 u30 30) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4796 u60 60) u78 78) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1336,(R (R (R Z5832 u60 60) u120 120) u124 124),Z1336,Z1336⟩,⟨(R Z2344 u111 111),(R Z6928 u46 46),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3386,(R Z7800 u111 111),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z589 68),Z5140,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6142,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2667,(R (R Z7134 u30 30) u111 111),Z2667,Z2667⟩,Z3675⟩,⟨⟨Z903,Z5531,Z903,Z903⟩,⟨(R u53 Z1891 53),Z6422,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2820 53),Z7432,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4038 u60 60) u78 78) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1954,Z6526,Z1954,Z1954⟩,⟨(R u57 Z2921 57),Z7468,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4617,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u23 Z1154 23),(R (R Z5757 u106 106) u120 120),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u121 Z2126 121),Z6780,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3204,(R (R Z7686 u64 64) u111 111),Z3204,Z3204⟩⟩,⟨⟨Z446,(R Z4858 u78 78),Z446,Z446⟩,⟨Z1394,(R Z5871 u120 120),Z1394,Z1394⟩,⟨(R u112 Z2495 112),Z7010,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3470,(R (R Z7837 u46 46) u111 111),Z3470,Z3470⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5184 u60 60) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1765,(R Z6232 u64 64),Z1765,Z1765⟩,⟨(R u53 Z2726 53),(R Z7214 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4282,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R (R Z5677 u60 60) u124 124),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1981,Z6606,Z1981,Z1981⟩,⟨(R u121 Z2941 121),Z7510,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4699 u60 60) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5783 u60 60) u106 106) u120 120) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2223,(R Z6838 u64 64),Z2223,Z2223⟩,⟨Z3259,(R Z7732 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4881 u78 78),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1495,Z6006,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7059,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3534⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z5369 u120 120),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1817,Z6306,Z1817,Z1817⟩,⟨(R u117 Z2748 117),(R Z7292 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4503 u60 60) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1101 u30 30),(R Z5708 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2024 u111 111),Z6666,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2999,(R Z7615 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z345 4),(R Z4757 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1310 u30 30),(R Z5813 u120 120),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u112 Z2275 112),(R Z6873 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3352,(R (R Z7768 u30 30) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z560 4),(R Z5111 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u23 Z1562 23) 32),Z6077,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨Z2634,Z7110,Z2634,Z2634⟩,Z3615⟩,⟨⟨Z879,(R (R Z5405 u60 60) u124 124),Z879,Z879⟩,⟨(R u68 Z1859 68),Z6377,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2786 117),(R Z7388 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4551,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1123,(R (R Z5729 u60 60) u124 124),Z1123,Z1123⟩,⟨(R Z2054 u48 48),Z6724,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7659 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z384,(R (R (R Z4823 u60 60) u78 78) u124 124),Z384,Z384⟩,⟨(R u91 Z1368 91),(R (R Z5836 u60 60) u124 124),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u112 Z2376 112),(R Z6945 u64 64),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3415,(R Z7805 u111 111),Z3415,Z3415⟩⟩,⟨⟨Z599,Z5147,Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z6158 u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2673,Z7139,Z2673,Z2673⟩,Z3684⟩,⟨⟨Z913,(R Z5538 u120 120),Z913,Z913⟩,⟨(R u117 Z1907 117),Z6450,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2844 117),(R Z7444 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u27 27),(R Z5550 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1917 117),Z6474,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2878,(R (R Z7450 u30 30) u111 111),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4577 u60 60) u106 106) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1128,(R Z5743 u120 120),Z1128,Z1128⟩,⟨(R u112 Z2065 112),(R Z6738 u30 30),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7671,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4841 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1375 91),(R Z5859 u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2412,Z6976,Z2412,Z2412⟩,⟨Z3425,(R (R Z7814 u46 46) u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z638 79),(R Z5156 u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1703 65),Z6178,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2696,(R Z7159 u46 46),Z2696,Z2696⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4150 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R Z5653 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1966,(R Z6550 u30 30),Z1966,Z1966⟩,⟨(R u57 Z2929 57),Z7477,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z242,(R (R Z4639 u60 60) u124 124),Z242,Z242⟩,⟨(R u23 Z1192 23),(R (R Z5764 u106 106) u120 120),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨(R Z2159 u46 46),(R Z6789 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3209,Z7703,Z3209,Z3209⟩⟩,⟨⟨Z462,(R (R (R Z4864 u78 78) u106 106) u120 120),Z462,Z462⟩,⟨(R u91 Z1423 91),Z5966,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 Z2500 112),(R Z7026 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3489,(R (R Z7845 u46 46) u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z5190 u60 60) u124 124),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1796,Z6262,Z1796,Z1796⟩,⟨(R u53 Z2735 53),(R Z7247 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4374,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),Z5686,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1995,(R Z6626 u64 64),Z1995,Z1995⟩,⟨Z2946,(R Z7538 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u23 Z291 23),(R Z4714 u120 120),(R u23 Z291 23),(R u23 Z291 23)⟩,⟨(R u121 Z1268 121),(R Z5792 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2237 u111 111),(R (R Z6845 u30 30) u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7749 u30 30),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4897 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1531,(R Z6026 u64 64),Z1531,Z1531⟩,⟨Z2583,(R Z7072 u30 30),Z2583,Z2583⟩,Z3570⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z5374 u106 106),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u4 Z1831 4),Z6330,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2755 53),(R Z7333 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4514 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1107,(R (R (R Z5714 u60 60) u106 106) u124 124),Z1107,Z1107⟩,⟨(R Z2029 u111 111),(R Z6686 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z3037 121),(R Z7642 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1326,(R (R Z5825 u60 60) u124 124),Z1326,Z1326⟩,⟨(R Z2318 u46 46),(R Z6883 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3373,(R Z7790 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z574 68),Z5129,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z6094,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2649,(R Z7118 u30 30),Z2649,Z2649⟩,Z3637⟩,⟨⟨Z891,(R Z5414 u120 120),Z891,Z891⟩,⟨Z1865,Z6394,Z1865,Z1865⟩,⟨(R u53 Z2807 53),Z7411,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4007 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z966 u87 87),Z5558,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1931,(R Z6489 u64 64),Z1931,Z1931⟩,⟨(R Z2883 u64 64),(R Z7457 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z4598,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u23 Z1135 23),(R Z5748 u120 120),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2083,(R Z6747 u64 64),Z2083,Z2083⟩,⟨Z3196,(R Z7678 u46 46),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4849 u78 78) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1384 91),(R (R (R Z5863 u60 60) u120 120) u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z6991 u64 64),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3446,(R Z7822 u64 64),Z3446,Z3446⟩⟩,⟨⟨Z644,Z5164,Z644,Z644⟩,⟨Z1734,Z6206,Z1734,Z1734⟩,⟨(R Z2716 u124 124),(R (R Z7169 u46 46) u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4177 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),Z5661,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1972,(R (R Z6566 u30 30) u64 64),Z1972,Z1972⟩,⟨(R u121 Z2934 121),(R (R Z7485 u46 46) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z249,(R Z4678 u120 120),Z249,Z249⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z5775 u106 106) u120 120),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2194,(R Z6819 u30 30),Z2194,Z2194⟩,⟨(R Z3233 u64 64),(R Z7719 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4868 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1470 u30 30),Z5981,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 (R Z2504 u111 111) 112),Z7038,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3498,(R (R Z7851 u46 46) u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z743 79),Z5352,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1803,(R Z6278 u46 46),Z1803,Z1803⟩,⟨(R u117 Z2739 117),(R (R Z7254 u30 30) u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4398,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1077,(R Z5698 u120 120),Z1077,Z1077⟩,⟨Z2004,(R Z6638 u46 46),Z2004,Z2004⟩,⟨(R u57 Z2954 57),(R Z7574 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4723 u60 60) u124 124),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5802,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2241 u111 111),(R Z6852 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3327,(R (R Z7759 u30 30) u46 46),Z3327,Z3327⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R (R Z4902 u60 60) u78 78) u124 124),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6042,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2606,(R Z7081 u64 64),Z2606,Z2606⟩,Z3591⟩,⟨⟨(R u1 Z817 1),(R Z5386 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1837 4),(R Z6346 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2759 53),(R Z7349 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4541 u60 60) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1115,Z5719,Z1115,Z1115⟩,⟨Z2036,(R (R Z6700 u46 46) u64 64),Z2036,Z2036⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7646 u30 30),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4793 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1331,(R (R Z5829 u60 60) u124 124),Z1331,Z1331⟩,⟨Z2328,Z6904,Z2328,Z2328⟩,⟨Z3382,(R (R Z7795 u64 64) u111 111),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z583 68),Z5137,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1623 32),Z6122,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2663,(R Z7131 u30 30),Z2663,Z2663⟩,Z3651⟩,⟨⟨Z897,Z5523,Z897,Z897⟩,⟨(R u53 Z1879 53),Z6406,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2817 53),Z7425,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4031 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),Z5565,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1948 u46 46),Z6502,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2917 57),(R Z7465 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4610 u60 60) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u23 Z1151 23),Z5752,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u121 Z2121 121),Z6770,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3200,(R Z7683 u46 46),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4855 u78 78) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1391 91),Z5868,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 Z2492 112),(R Z7005 u46 46),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3456,(R Z7833 u46 46),Z3456,Z3456⟩⟩,⟨⟨Z654,(R Z5179 u120 120),Z654,Z654⟩,⟨(R Z1762 u106 106),(R Z6222 u111 111),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2722 53),Z7191,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4270,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z5669 u60 60) u106 106) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1976,(R Z6586 u46 46),Z1976,Z1976⟩,⟨(R u121 Z2938 121),Z7501,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z257,Z4692,Z257,Z257⟩,⟨Z1235,(R (R (R Z5780 u60 60) u106 106) u124 124),Z1235,Z1235⟩,⟨Z2210,(R Z6828 u64 64),Z2210,Z2210⟩,⟨Z3244,(R (R Z7727 u46 46) u111 111),Z3244,Z3244⟩⟩,⟨⟨Z493,(R Z4875 u78 78),Z493,Z493⟩,⟨Z1476,Z5994,Z1476,Z1476⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7049 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3530⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z5364,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1814,Z6294,Z1814,Z1814⟩,⟨(R u117 Z2744 117),(R Z7282 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4412 u60 60) u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1098 u30 30),(R (R Z5705 u60 60) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2013,Z6654,Z2013,Z2013⟩,⟨(R u121 Z2979 121),(R (R Z7596 u30 30) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4727 u60 60) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,(R (R Z5808 u60 60) u124 124),Z1288,Z1288⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z6862 u64 64),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3339,(R (R Z7764 u30 30) u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z554 4),(R Z5105 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1553,(R Z6062 u30 30),Z1553,Z1553⟩,⟨Z2610,(R Z7103 u46 46),Z2610,Z2610⟩,Z3596⟩,⟨⟨(R u65 Z849 65),(R Z5393 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),(R Z6362 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2763 53),(R Z7369 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4547,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1119,Z5723,Z1119,Z1119⟩,⟨(R Z2051 u48 48),(R Z6712 u64 64),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7656 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4797 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1337,(R Z5833 u120 120),Z1337,Z1337⟩,⟨(R Z2345 u111 111),Z6934,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3390,Z7801,Z3390,Z3390⟩⟩,⟨⟨(R u68 Z590 68),(R Z5144 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z6146,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2669,(R Z7135 u30 30),Z2669,Z2669⟩,Z3677⟩,⟨⟨Z905,(R Z5532 u106 106),Z905,Z905⟩,⟨(R u117 Z1900 117),Z6430,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z7433 u64 64),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4040 u60 60) u78 78) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R Z5583 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1959,(R Z6530 u64 64),Z1959,Z1959⟩,⟨(R u57 Z2922 57),(R Z7470 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z225,Z4619,Z225,Z225⟩,⟨Z1182,(R (R (R Z5758 u60 60) u106 106) u124 124),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6781,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3205,(R Z7691 u30 30),Z3205,Z3205⟩⟩,⟨⟨Z450,(R (R Z4859 u78 78) u106 106),Z450,Z450⟩,⟨(R u32 Z1405 32),(R (R Z5872 u60 60) u124 124),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u112 Z2496 112),(R Z7013 u111 111),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3471,(R Z7838 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5186,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1782,Z6234,Z1782,Z1782⟩,⟨(R u53 Z2728 53),(R Z7226 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4298 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),Z5678,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1982,Z6610,Z1982,Z1982⟩,⟨(R u121 Z2942 121),(R Z7511 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4709 u60 60) u120 120) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1253 57),(R (R Z5785 u106 106) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2224,(R Z6839 u30 30),Z2224,Z2224⟩,⟨(R Z3260 u111 111),(R (R Z7740 u30 30) u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4882 u78 78),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1496,Z6010,Z1496,Z1496⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7064 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3536⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5370 u60 60) u124 124),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1818,(R Z6310 u30 30),Z1818,Z1818⟩,⟨(R u117 Z2751 117),(R Z7297 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4504 u60 60) u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1102 u30 30),(R Z5709 u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2025 u111 111),(R Z6670 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z3010 57),(R (R Z7631 u64 64) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4759 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1311 u30 30),(R (R Z5814 u60 60) u124 124),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6878 u46 46) u111 111),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3353,(R Z7773 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5112 u60 60) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u23 Z1568 23),Z6078,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2635,Z7112,Z2635,Z2635⟩,Z3617⟩,⟨⟨Z882,Z5407,Z882,Z882⟩,⟨(R u68 Z1860 68),Z6379,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2787 117),(R (R Z7392 u46 46) u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4557 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1124,Z5730,Z1124,Z1124⟩,⟨(R Z2055 u48 48),Z6725,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7663 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z387,(R Z4825 u78 78),Z387,Z387⟩,⟨(R u91 Z1370 91),Z5837,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 Z2377 112),Z6953,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3417,Z7806,Z3417,Z3417⟩⟩,⟨⟨Z607,(R Z5148 u106 106),Z607,Z607⟩,⟨(R u65 Z1692 65),Z6162,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,(R Z7141 u46 46),Z2678,Z2678⟩,Z3689⟩,⟨⟨Z914,(R (R Z5539 u60 60) u124 124),Z914,Z914⟩,⟨(R u117 Z1909 117),(R Z6454 u30 30),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2846 117),(R Z7445 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z945 91),Z5551,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1919,(R Z6478 u46 46),Z1919,Z1919⟩,⟨(R Z2880 u64 64),(R Z7451 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4578 u60 60) u106 106) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u23 Z1131 23),(R (R Z5744 u60 60) u124 124),(R u23 Z1131 23),(R u23 Z1131 23)⟩,⟨(R u112 Z2067 112),Z6739,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7672 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4845 u78 78) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1377 91),(R (R Z5860 u60 60) u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2413,(R Z6978 u46 46),Z2413,Z2413⟩,⟨Z3427,(R (R Z7816 u64 64) u111 111),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z639 79),Z5157,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1706,Z6182,Z1706,Z1706⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7162 u64 64),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4154,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),Z5654,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1968,(R (R Z6554 u30 30) u46 46),Z1968,Z1968⟩,⟨(R u121 Z2930 121),(R Z7478 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z243,Z4645,Z243,Z243⟩,⟨(R u32 Z1197 32),(R (R (R Z5765 u60 60) u106 106) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2160,(R Z6792 u64 64),Z2160,Z2160⟩,⟨Z3211,(R Z7704 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z464,(R (R (R (R Z4865 u60 60) u78 78) u106 106) u124 124),Z464,Z464⟩,⟨(R (R Z1446 u96 96) u124 124),Z5970,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 (R Z2501 u111 111) 112),(R (R Z7031 u46 46) u111 111),(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3493,(R (R Z7847 u64 64) u111 111),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z5191 u60 60) u124 124),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1797,Z6266,Z1797,Z1797⟩,⟨(R u53 Z2736 53),(R Z7250 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3750⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4378,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5694 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1998,(R Z6628 u64 64),Z1998,Z1998⟩,⟨(R u57 Z2951 57),(R Z7556 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4718 u120 120),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1270 121),(R (R Z5793 u60 60) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2238 u111 111),(R Z6846 u30 30),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3317,(R (R Z7751 u30 30) u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R (R (R Z4898 u60 60) u78 78) u120 120) u124 124),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1533,(R Z6028 u64 64),Z1533,Z1533⟩,⟨Z2585,Z7073,Z2585,Z2585⟩,Z3585⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R (R (R Z5379 u60 60) u106 106) u124 124),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u4 Z1833 4),(R Z6334 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2756 53),(R Z7339 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4520,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1110,(R Z5715 u106 106),Z1110,Z1110⟩,⟨Z2030,(R (R Z6690 u46 46) u111 111),Z2030,Z2030⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7643 u30 30),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4767 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1327,Z5826,Z1327,Z1327⟩,⟨(R Z2319 u46 46),Z6889,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3375,(R (R Z7791 u46 46) u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z577 68),Z5130,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1611 32),Z6106,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2658,(R Z7124 u46 46),Z2658,Z2658⟩,Z3642⟩,⟨⟨Z892,(R (R Z5415 u60 60) u124 124),Z892,Z892⟩,⟨Z1871,(R Z6398 u64 64),Z1871,Z1871⟩,⟨(R u53 Z2808 53),(R Z7419 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4009 u78 78) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,Z5560,Z970,Z970⟩,⟨Z1937,(R Z6490 u64 64),Z1937,Z1937⟩,⟨(R Z2885 u64 64),(R Z7460 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z4604,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u23 Z1137 23),(R Z5749 u120 120),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R u57 Z2086 57),(R Z6760 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3197,Z7680,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z424 65),(R Z4850 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1388 91),(R Z5865 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2424 u15 15) u48 48),(R (R Z7000 u30 30) u64 64),(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨Z3451,(R (R Z7827 u46 46) u111 111),Z3451,Z3451⟩⟩,⟨⟨Z645,(R Z5168 u120 120),Z645,Z645⟩,⟨Z1744,Z6210,Z1744,Z1744⟩,⟨(R (R Z2717 u120 120) u124 124),(R (R Z7171 u64 64) u111 111),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4178 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),Z5662,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1973,(R (R Z6568 u30 30) u64 64),Z1973,Z1973⟩,⟨(R u121 Z2935 121),(R (R Z7487 u64 64) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z250,(R (R Z4681 u60 60) u124 124),Z250,Z250⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z5776 u60 60) u106 106) u124 124),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z2196,Z6821,Z2196,Z2196⟩,⟨(R Z3234 u64 64),(R Z7722 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4872 u78 78) u120 120),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1471 u30 30),Z5982,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 (R Z2505 u111 111) 112),Z7042,(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3505,(R (R Z7852 u64 64) u111 111),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z745 79),Z5354,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1805,(R Z6282 u111 111),Z1805,Z1805⟩,⟨(R u117 Z2740 117),(R (R Z7256 u30 30) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3757⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4406 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1082,(R (R Z5699 u60 60) u124 124),Z1082,Z1082⟩,⟨Z2007,(R Z6642 u111 111),Z2007,Z2007⟩,⟨(R u57 Z2955 57),Z7576,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z330 u87 87),(R (R Z4724 u60 60) u124 124),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5804 u60 60) u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2242,(R Z6853 u111 111),Z2242,Z2242⟩,⟨Z3331,(R (R Z7760 u30 30) u111 111),Z3331,Z3331⟩⟩,⟨⟨Z546,Z5080,Z546,Z546⟩,⟨(R (R Z1549 u78 78) u96 96),Z6046,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2607,Z7087,Z2607,Z2607⟩,Z3593⟩,⟨⟨(R u1 Z819 1),(R (R Z5387 u60 60) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1838 4),(R Z6348 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2760 53),(R Z7352 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4542 u60 60) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1116,Z5720,Z1116,Z1116⟩,⟨Z2040,(R Z6702 u111 111),Z2040,Z2040⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7648 u30 30) u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4794 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1332,Z5830,Z1332,Z1332⟩,⟨Z2330,(R Z6907 u30 30),Z2330,Z2330⟩,⟨Z3384,(R Z7796 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z586 68),(R Z5138 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z6130 u30 30),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2665,(R Z7132 u30 30),Z2665,Z2665⟩,Z3671⟩,⟨⟨Z899,Z5524,Z899,Z899⟩,⟨(R u53 Z1885 53),(R Z6410 u30 30),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),Z7428,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4034 u78 78) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R (R Z5574 u60 60) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1949 u46 46),Z6514,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2918 57),Z7466,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4611 u60 60) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u23 Z1152 23),(R Z5753 u106 106),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u121 Z2123 121),(R Z6775 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3202,(R (R Z7684 u46 46) u64 64),Z3202,Z3202⟩⟩,⟨⟨Z436,(R (R (R Z4856 u60 60) u78 78) u124 124),Z436,Z436⟩,⟨(R u91 Z1392 91),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 Z2493 112),(R Z7008 u64 64),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3458,Z7835,Z3458,Z3458⟩⟩,⟨⟨Z657,(R (R Z5180 u60 60) u124 124),Z657,Z657⟩,⟨(R Z1763 u106 106),Z6226,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2724 53),Z7197,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4274 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5671 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1977,(R Z6590 u111 111),Z1977,Z1977⟩,⟨(R u121 Z2939 121),(R Z7502 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z264,(R (R Z4697 u60 60) u124 124),Z264,Z264⟩,⟨(R u57 Z1242 57),(R Z5781 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,(R Z6829 u30 30),Z2212,Z2212⟩,⟨Z3246,(R (R Z7729 u46 46) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4879 u78 78) u120 120),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1479,Z5998,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7052 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3531⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z5365,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1815,Z6298,Z1815,Z1815⟩,⟨(R u117 Z2745 117),(R (R Z7289 u46 46) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4501 u60 60) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1099,(R (R Z5706 u60 60) u124 124),Z1099,Z1099⟩,⟨Z2016,(R Z6658 u46 46),Z2016,Z2016⟩,⟨(R u121 Z2981 121),(R Z7601 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4728 u60 60) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1291,Z5809,Z1291,Z1291⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z6868 u64 64),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3341,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z555 4),Z5106,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z6070,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨Z2611,(R Z7108 u30 30),Z2611,Z2611⟩,Z3613⟩,⟨⟨Z859,(R (R Z5394 u60 60) u124 124),Z859,Z859⟩,⟨(R u68 Z1854 68),Z6370,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2784 117),(R Z7384 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4548,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1120,Z5724,Z1120,Z1120⟩,⟨(R Z2052 u48 48),Z6716,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7657 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4815 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1338,(R Z5834 u120 120),Z1338,Z1338⟩,⟨Z2346,Z6940,Z2346,Z2346⟩,⟨Z3412,Z7803,Z3412,Z3412⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5145 u60 60) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1659,Z6150,Z1659,Z1659⟩,⟨Z2670,(R (R Z7136 u30 30) u64 64),Z2670,Z2670⟩,Z3679⟩,⟨⟨Z908,Z5533,Z908,Z908⟩,⟨(R u117 Z1903 117),Z6442,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z7440 u46 46),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4046 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R (R Z5584 u60 60) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1961,(R Z6532 u64 64),Z1961,Z1961⟩,⟨(R u57 Z2926 57),(R Z7473 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z228,Z4626,Z228,Z228⟩,⟨(R u32 (R u23 Z1184 23) 32),(R Z5759 u106 106),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨(R Z2131 u106 106),(R Z6783 u30 30),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3206,(R (R Z7696 u30 30) u64 64),Z3206,Z3206⟩⟩,⟨⟨Z453,(R (R Z4860 u78 78) u106 106),Z453,Z453⟩,⟨(R u32 Z1406 32),Z5954,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u112 Z2497 112),(R Z7018 u46 46),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3472,(R (R Z7839 u46 46) u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u79 Z732 79),(R (R (R Z5187 u60 60) u120 120) u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1787,Z6238,Z1787,Z1787⟩,⟨(R u53 Z2729 53),(R Z7234 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4301 u60 60) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z5679,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1984,(R Z6614 u46 46),Z1984,Z1984⟩,⟨(R u121 Z2943 121),Z7520,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4710 u60 60) u120 120) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1254 57),(R (R (R Z5786 u60 60) u106 106) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2230,(R Z6842 u30 30),Z2230,Z2230⟩,⟨(R Z3261 u111 111),(R (R Z7744 u30 30) u46 46),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z523,(R (R (R Z4891 u60 60) u78 78) u124 124),Z523,Z523⟩,⟨Z1497,(R Z6014 u46 46),Z1497,Z1497⟩,⟨Z2576,(R Z7067 u64 64),Z2576,Z2576⟩,Z3540⟩,⟨⟨Z758,Z5371,Z758,Z758⟩,⟨(R u4 Z1825 4),Z6318,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2752 117),Z7298,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4509,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1103,(R Z5711 u106 106),Z1103,Z1103⟩,⟨Z2026,(R Z6674 u46 46),Z2026,Z2026⟩,⟨(R u57 Z3011 57),Z7637,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4760 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1313 u30 30),(R (R Z5815 u60 60) u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2295,(R Z6879 u46 46),Z2295,Z2295⟩,⟨Z3355,(R Z7775 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z563 4),Z5114,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z6082,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2639,(R Z7114 u46 46),Z2639,Z2639⟩,Z3619⟩,⟨⟨Z885,(R (R Z5409 u60 60) u124 124),Z885,Z885⟩,⟨(R u68 Z1862 68),Z6382,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2788 117),(R (R Z7394 u46 46) u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4559 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,Z5731,Z1125,Z1125⟩,⟨(R Z2056 u48 48),(R Z6727 u46 46),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3158,Z7665,Z3158,Z3158⟩⟩,⟨⟨(R u1 Z389 1),(R Z4838 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1372 91),(R (R Z5854 u60 60) u124 124),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2382,(R Z6967 u46 46),Z2382,Z2382⟩,⟨Z3418,(R Z7807 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z609,(R Z5149 u106 106),Z609,Z609⟩,⟨(R u65 Z1694 65),(R Z6166 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2679,(R Z7144 u64 64),Z2679,Z2679⟩,Z3690⟩,⟨⟨Z915,(R Z5543 u106 106),Z915,Z915⟩,⟨(R u117 Z1911 117),Z6462,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2857 u87 87) u120 120),(R Z7447 u30 30),(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z952 91),(R Z5555 u120 120),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1924,(R Z6481 u111 111),Z1924,Z1924⟩,⟨(R Z2881 u64 64),(R (R Z7452 u30 30) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4579 u60 60) u106 106) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u23 Z1132 23),Z5746,(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨(R u112 Z2071 112),Z6740,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3183 u30 30) u46 46),Z7676,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4846 u60 60) u78 78) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1378 91),(R (R Z5861 u60 60) u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2415,(R Z6979 u111 111),Z2415,Z2415⟩,⟨Z3428,(R Z7817 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u79 Z640 79),(R Z5161 u120 120),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1712,(R Z6194 u30 30),Z1712,Z1712⟩,⟨(R (R Z2714 u120 120) u124 124),(R (R Z7167 u46 46) u111 111),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4158,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z5659 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1970,(R Z6562 u30 30),Z1970,Z1970⟩,⟨(R u121 Z2932 121),(R (R Z7483 u46 46) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z244,Z4647,Z244,Z244⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5766 u106 106),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z2161 u46 46),Z6798,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3230,(R Z7708 u46 46),Z3230,Z3230⟩⟩,⟨⟨Z466,(R (R Z4866 u78 78) u106 106),Z466,Z466⟩,⟨Z1447,Z5974,Z1447,Z1447⟩,⟨(R u112 (R Z2502 u111 111) 112),(R (R Z7033 u46 46) u64 64),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3495,(R (R Z7849 u46 46) u111 111),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z739 79),Z5192,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1799,Z6270,Z1799,Z1799⟩,⟨(R u117 Z2737 117),(R Z7252 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3753⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4382 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5695 u60 60) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2001,Z6630,Z2001,Z2001⟩,⟨(R u57 Z2952 57),(R Z7566 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z309 79),(R (R Z4721 u60 60) u124 124),(R u79 Z309 79),(R u79 Z309 79)⟩,⟨(R u121 Z1271 121),Z5794,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2239,(R (R Z6847 u30 30) u64 64),Z2239,Z2239⟩,⟨Z3318,(R (R Z7753 u30 30) u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4900 u78 78) u120 120),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1535,Z6030,Z1535,Z1535⟩,⟨Z2599,Z7077,Z2599,Z2599⟩,Z3586⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5381 u106 106),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u4 Z1834 4),(R Z6338 u111 111),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2757 53),(R Z7342 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4538 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1113,(R Z5716 u106 106),Z1113,Z1113⟩,⟨Z2033,(R Z6694 u46 46),Z2033,Z2033⟩,⟨(R u121 Z3039 121),(R Z7644 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4785 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1328,Z5827,Z1328,Z1328⟩,⟨(R Z2320 u46 46),Z6892,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3376,(R (R Z7793 u46 46) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z580 68),(R Z5134 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1612 32),Z6110,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2660,(R Z7127 u64 64),Z2660,Z2660⟩,Z3645⟩,⟨⟨Z894,(R (R Z5416 u60 60) u124 124),Z894,Z894⟩,⟨(R u53 Z1874 53),(R Z6400 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2809 53),(R Z7422 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4011 u78 78) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R Z5562 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1945 u46 46),(R Z6492 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2914 57),Z7462,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4608 u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u23 Z1143 23),(R (R Z5750 u60 60) u124 124),(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨(R u57 Z2089 57),(R Z6763 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3198,(R Z7681 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z428 65),(R Z4851 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1389 91),(R (R Z5866 u60 60) u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2426 u15 15) u48 48),Z7001,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3452,(R (R Z7829 u46 46) u64 64),Z3452,Z3452⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z5169 u60 60) u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1760 u106 106),Z6214,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7172 u64 64),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4179 u60 60) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R Z5663 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1974,Z6570,Z1974,Z1974⟩,⟨(R u121 Z2936 121),(R Z7488 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z251,(R (R Z4682 u60 60) u124 124),Z251,Z251⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5778 u106 106),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2198,Z6823,Z2198,Z2198⟩,⟨(R Z3235 u64 64),(R Z7723 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4873 u60 60) u78 78) u124 124),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1472 u30 30),Z5986,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2507,(R Z7043 u30 30),Z2507,Z2507⟩,Z3527⟩,⟨⟨(R u79 Z748 79),(R (R Z5360 u60 60) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,Z6286,Z1808,Z1808⟩,⟨(R u117 Z2741 117),(R Z7264 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4409 u60 60) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R (R (R Z5702 u60 60) u120 120) u124 124),Z1088,Z1088⟩,⟨Z2009,Z6646,Z2009,Z2009⟩,⟨(R u57 Z2956 57),(R Z7577 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z334,(R (R Z4725 u60 60) u124 124),Z334,Z334⟩,⟨(R u121 Z1279 121),Z5806,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2246,(R Z6855 u64 64),Z2246,Z2246⟩,⟨Z3333,(R (R Z7762 u30 30) u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z548 4),Z5087,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6050,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2608,(R Z7091 u46 46),Z2608,Z2608⟩,Z3594⟩,⟨⟨(R u65 Z840 65),Z5388,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),Z6350,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2761 53),(R (R Z7358 u30 30) u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4543 u60 60) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1117,(R Z5721 u120 120),Z1117,Z1117⟩,⟨Z2042,(R (R Z6706 u64 64) u111 111),Z2042,Z2042⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7649 u30 30) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4795 u78 78) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1333,Z5831,Z1333,Z1333⟩,⟨(R Z2342 u111 111),(R Z6916 u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3385,Z7797,Z3385,Z3385⟩⟩,⟨⟨(R u68 Z587 68),Z5139,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z6138,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2666,(R (R Z7133 u30 30) u46 46),Z2666,Z2666⟩,Z3674⟩,⟨⟨Z901,(R (R Z5529 u60 60) u124 124),Z901,Z901⟩,⟨(R u53 Z1888 53),Z6418,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7430 u46 46),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4037 u60 60) u78 78) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R (R Z5578 u60 60) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1950 u46 46),(R Z6518 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2920 57),(R Z7467 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4612 u60 60) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u23 Z1153 23),(R Z5755 u106 106),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u121 Z2125 121),(R Z6778 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3203,(R Z7685 u111 111),Z3203,Z3203⟩⟩,⟨⟨Z440,(R Z4857 u78 78),Z440,Z440⟩,⟨(R u91 Z1393 91),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 Z2494 112),Z7009,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3469,(R Z7836 u64 64),Z3469,Z3469⟩⟩,⟨⟨Z663,(R Z5183 u120 120),Z663,Z663⟩,⟨(R Z1764 u106 106),(R Z6230 u64 64),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2725 53),(R Z7201 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4278,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,Z5675,Z1023,Z1023⟩,⟨Z1979,Z6602,Z1979,Z1979⟩,⟨(R u121 Z2940 121),(R Z7508 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z270,(R (R Z4698 u60 60) u124 124),Z270,Z270⟩,⟨(R u57 Z1244 57),(R Z5782 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2217,(R Z6835 u46 46),Z2217,Z2217⟩,⟨(R Z3258 u111 111),(R (R Z7731 u64 64) u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4880 u60 60) u78 78) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1481,Z6002,Z1481,Z1481⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7058 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3533⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z5367,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1816,Z6302,Z1816,Z1816⟩,⟨(R u117 Z2747 117),(R (R Z7291 u64 64) u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4502 u60 60) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1100 u30 30),Z5707,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2022,(R Z6662 u111 111),Z2022,Z2022⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7604 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u4 Z341 4),Z4732,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1302,(R (R (R Z5811 u60 60) u120 120) u124 124),Z1302,Z1302⟩,⟨(R u112 Z2273 112),(R Z6870 u46 46),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3351,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z557 4),Z5107,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1557 32),Z6074,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2623,Z7109,Z2623,Z2623⟩,Z3614⟩,⟨⟨Z864,Z5396,Z864,Z864⟩,⟨(R u68 Z1857 68),Z6374,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2785 117),(R Z7387 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4549,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1122,(R Z5728 u120 120),Z1122,Z1122⟩,⟨Z2053,Z6722,Z2053,Z2053⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7658,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4816 u78 78) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1339,(R (R Z5835 u60 60) u124 124),Z1339,Z1339⟩,⟨(R Z2347 u111 111),(R Z6942 u46 46),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3413,(R Z7804 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z595,Z5146,Z595,Z595⟩,⟨(R u1 Z1663 1),(R Z6154 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2672,Z7138,Z2672,Z2672⟩,Z3680⟩,⟨⟨Z911,Z5534,Z911,Z911⟩,⟨(R u117 Z1905 117),(R Z6446 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2843 117),(R Z7443 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R (R Z5585 u60 60) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1963,(R Z6538 u30 30),Z1963,Z1963⟩,⟨(R u57 Z2927 57),(R Z7475 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z236,(R (R Z4637 u60 60) u124 124),Z236,Z236⟩,⟨(R u23 Z1186 23),(R Z5760 u106 106),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2151,Z6784,Z2151,Z2151⟩,⟨Z3207,(R Z7701 u46 46),Z3207,Z3207⟩⟩,⟨⟨Z459,(R (R Z4862 u78 78) u106 106),Z459,Z459⟩,⟨(R (R Z1418 u27 27) u60 60),Z5958,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u112 Z2498 112),(R Z7021 u64 64),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3475,(R (R Z7841 u64 64) u111 111),Z3475,Z3475⟩⟩,⟨⟨(R u79 Z733 79),(R Z5188 u120 120),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1788,Z6246,Z1788,Z1788⟩,⟨(R u53 Z2731 53),(R Z7237 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4302 u60 60) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),Z5682,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1986,(R Z6618 u111 111),Z1986,Z1986⟩,⟨(R u121 Z2944 121),(R (R Z7530 u30 30) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4711 u60 60) u120 120) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1256 u27 27),(R (R (R Z5787 u60 60) u106 106) u124 124),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2235,(R Z6843 u30 30),Z2235,Z2235⟩,⟨(R Z3263 u111 111),(R Z7746 u30 30),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R (R (R Z4895 u60 60) u78 78) u124 124),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1498,(R Z6018 u111 111),Z1498,Z1498⟩,⟨Z2581,Z7068,Z2581,Z2581⟩,Z3553⟩,⟨⟨(R u32 Z770 32),Z5372,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u4 Z1827 4),Z6322,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2753,(R Z7303 u46 46),Z2753,Z2753⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4510,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1104,(R Z5712 u106 106),Z1104,Z1104⟩,⟨(R Z2027 u111 111),(R Z6678 u111 111),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z3013 57),(R Z7639 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4763 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1314 u30 30),Z5816,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2310,(R (R Z6880 u46 46) u64 64),Z2310,Z2310⟩,⟨Z3357,(R Z7783 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z564 4),Z5127,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1592 91),(R Z6086 u46 46),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2645,Z7116,Z2645,Z2645⟩,Z3620⟩,⟨⟨Z887,Z5411,Z887,Z887⟩,⟨(R u68 Z1863 68),(R Z6386 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2789 117),(R Z7397 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4566 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1126,(R (R Z5740 u60 60) u124 124),Z1126,Z1126⟩,⟨(R u112 Z2058 112),(R Z6728 u111 111),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7666 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4839 u78 78) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1373 91),Z5855,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u112 Z2388 112),(R Z6970 u64 64),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3422,Z7810,Z3422,Z3422⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z5153 u106 106) u120 120),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1698 65),(R Z6168 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2690 u60 60),(R Z7151 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3691⟩,⟨⟨Z916,(R (R Z5547 u106 106) u120 120),Z916,Z916⟩,⟨(R u117 Z1913 117),Z6469,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2865,(R Z7448 u30 30),Z2865,Z2865⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29057 ok29057)
