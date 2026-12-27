import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s32858 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 828750296393383968) (lf 90117)) (node (lf 7010483411371519295630) (lf 1144040757645852700) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 98531217821732469624815622) (lf 1080983764853276750) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974509) (lf 1044959920871243838) (lf 1974509) (lf 1974509))) (node (node (lf 1384601) (lf 954857687928700972) (lf 1044931877553012784) (lf 1384601)) (node (lf 12416524453) (lf 9298239963929923944478) (lf 12416524453) (lf 12416524453)) (node (lf 7583965201) (lf 119854821310554) (lf 7583965201) (lf 7583965201)) (node (lf 138554908508340) (lf 792710504258076684) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 10134659219) (lf 1035944471454072916) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 837768493448773684) (lf 16174686381) (lf 16174686381)) (node (lf 5973401685) (lf 1022413882368851988) (lf 5973401685) (lf 5973401685)) (node (lf 3244301) (lf 7674521155976508391444) (lf 3244301) (lf 3244301))) (node (node (lf 50029859676187) (lf 94566053412892) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911211163) (lf 1144031961552699446) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076771388835266596) (lf 138003474546720) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244349) (lf 7674566193072293806102) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1138823) (lf 98964972404764) (lf 8560172043696106668064) (lf 1138823)) (node (lf 11208532131) (lf 810734799580200990) (lf 11208532131) (lf 11208532131)) (node (lf 5973352521) (lf 139646433427534) (lf 5973352521) (lf 5973352521)) (node (lf 2089199) (lf 138003474939984) (lf 2089199) (lf 2089199))) (node (node (lf 13624369291) (lf 1135006071070359604) (lf 8560226100085774745656) (lf 13624369291)) (node (lf 12550758563) (lf 837764092583657516) (lf 12550758563) (lf 12550758563)) (node (lf 14430134419) (lf 9372026979807314968678) (lf 14430134419) (lf 14430134419)) (node (lf 66528306077753) (lf 990910674673270796) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 83418980840614172431630340) (lf 1135024762768031830) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 9298113875234985246772) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439179) (lf 1022407285433204758) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227927) (lf 990879888884105236) (lf 3227927) (lf 3227927))) (node (node (lf 981886983952621714) (lf 117653515976732) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11658900734476825231388) (lf 954865381221711930) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 62129454243941) (lf 1022424878693253158) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293511) (lf 972859988790181910) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1351813) (lf 9060679708) (lf 828752495416639524) (lf 1351813)) (node (lf 99517413531813) (lf 9297996769550045495326) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794251) (lf 1080980466318475348) (lf 1794251) (lf 1794251)) (node (lf 974931) (lf 6051198665889813790732) (lf 974931) (lf 974931))) (node (node (lf 9961593097067841052678) (lf 139646432886791) (lf 8560226103384309628990) (lf 9961593097067841052678)) (node (lf 1062944631225090188) (lf 8043735273822407524396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510599237829) (lf 1022413881831981068) (lf 121510599237829) (lf 121510599237829)) (node (lf 14020088513050675347516) (lf 693632411967373326) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118207768879251) (lf 1144046255673950320) (lf 118207768879251) (lf 118207768879251)) (node (lf 1098979476296204436) (lf 1144013269855141940) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 745503) (lf 1022407285701640218) (lf 745503) (lf 745503)) (node (lf 3309861) (lf 828743699323617300) (lf 3309861) (lf 3309861))) (node (node (lf 10478020865789331144716) (lf 6711525404) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114325151) (lf 8855401027962940342330) (lf 17114325151) (lf 17114325151)) (node (lf 128108541313192) (lf 124809335144496) (lf 128108541313192) (lf 128108541313192)) (node (lf 3408225) (lf 7674638252865355120666) (lf 3408225) (lf 3408225)))) (node (node (node (lf 598033) (lf 981871589245796382) (lf 828753594928267302) (lf 598033)) (node (lf 1384489) (lf 8043744273325080887326) (lf 1384489) (lf 1384489)) (node (lf 15906414733) (lf 9371927891819419615318) (lf 15906414733) (lf 15906414733)) (node (lf 1859763) (lf 7674539165976971395084) (lf 1859763) (lf 1859763))) (node (node (lf 9731956877) (lf 8926298190) (lf 9731956877) (lf 9731956877)) (node (lf 1071961176731369638) (lf 9371981911925203976236) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 48934106488855) (lf 1022408384407977998) (lf 48934106488855) (lf 48934106488855)) (node (lf 17047716080) (lf 792711603769704462) (lf 17047716080) (lf 17047716080))) (node (node (lf 3825475609) (lf 981871586225405980) (lf 3825475609) (lf 3825475609)) (node (lf 66524279136281) (lf 117653516173366) (lf 66524279136281) (lf 66524279136281)) (node (lf 729169) (lf 1022413883174158368) (lf 729169) (lf 729169)) (node (lf 3424565) (lf 8560262109091584475156) (lf 3424565) (lf 3424565))) (node (node (lf 2080595983) (lf 117655797940252) (lf 2080595983) (lf 2080595983)) (node (lf 14161600707) (lf 9372080998813587701818) (lf 14161600707) (lf 14161600707)) (node (lf 1958115) (lf 138001863180348) (lf 1958115) (lf 1958115)) (node (lf 3408241) (lf 8560226083593100328986) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 286727) (lf 3473789) (lf 882793492458733600) (lf 286727)) (node (lf 855771900802154638) (lf 138546787581980) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 963880284776317062) (lf 126450683117646) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941677) (lf 1022435875822960708) (lf 1941677) (lf 1941677))) (node (node (lf 1138699) (lf 1135001673023848492) (lf 7969876242132420296752) (lf 1138699)) (node (lf 15637881001) (lf 810742494550982700) (lf 15637881001) (lf 15637881001)) (node (lf 131955422724240) (lf 1135026961187274842) (lf 131955422724240) (lf 131955422724240)) (node (lf 8121147479) (lf 7010591487311040937996) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 1144030862511161428) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 9371783757939645825076) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 137998641889300) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 693635710502256660) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 837768490630152220) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126002723126591642) (lf 1144034160575987766) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 108203214782563847118798886) (lf 1022418281489170468) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3350935) (lf 6789140491931134230550) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 102263507337244) (lf 7969930276531855818784) (lf 1335435)) (node (lf 12013854883) (lf 9371756724247253647390) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 8486466160781729382484) (lf 14027399367) (lf 14027399367)) (node (lf 13577312605488510992432) (lf 124809335472216) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 80999653353768227677749252) (lf 1144013270459334708) (lf 120959030247484) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1144008871808253996) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972369477) (lf 1144046255204139120) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872496543863466033208) (lf 666610814203101198) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 810731505810817156) (lf 119855693725786) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025196665124454420) (lf 8855401024664405458996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1126020867820241050) (lf 124804636573718) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3162395) (lf 738671706776043540) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236565) (lf 139646432886812) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705567) (lf 1035930175722340410) (lf 69823216705567) (lf 69823216705567)) (node (lf 66528037642343) (lf 1022435873809694758) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260753) (lf 990896381692985366) (lf 3260753) (lf 3260753)))) (node (node (node (lf 188423) (lf 774706000279355399) (lf 8560118002699601379364) (lf 188423)) (node (lf 810742502000967812) (lf 981871586225799198) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14832771275) (lf 8855473099850629562452) (lf 14832771275) (lf 14832771275)) (node (lf 2056437) (lf 7010429357724455305228) (lf 2056437) (lf 2056437))) (node (node (lf 711647915559436422) (lf 954865384510095418) (lf 8560181070686570725444) (lf 711647915559436422)) (node (lf 12819243175) (lf 8855401020266358947884) (lf 12819243175) (lf 12819243175)) (node (lf 119311307415701) (lf 1022421578413490188) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980549853) (lf 6493974567954688507918) (lf 16980549853) (lf 16980549853))) (node (node (lf 7895918115861830975622) (lf 138547525812344) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638441930791) (lf 9371981916323250487348) (lf 34638441930791) (lf 34638441930791)) (node (lf 1040463) (lf 124804905009178) (lf 1040463) (lf 1040463)) (node (lf 3227943) (lf 8560117993903508357140) (lf 3227943) (lf 3227943))) (node (node (lf 34636831121435) (lf 138546787237916) (lf 34636831121435) (lf 34636831121435)) (node (lf 1564849) (lf 981886980059775034) (lf 1564849) (lf 1564849)) (node (lf 893027) (lf 124806918275128) (lf 893027) (lf 893027)) (node (lf 3375461) (lf 990893083426488346) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79791760605869320014184452) (lf 1080950780913909790) (lf 936839987327369254) (lf 79791760605869320014184452)) (node (lf 7046766631) (lf 9298122870339612098590) (lf 7046766631) (lf 7046766631)) (node (lf 1062963874826322060) (lf 1135024762163855446) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 8389599349) (lf 6789122472035066576908) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715085) (lf 131950455947342) (lf 10805715085) (lf 10805715085)) (node (lf 1071961176328683662) (lf 1144008871808794668) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 135804250415303) (lf 1022424877082640398) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293443) (lf 936826793187835918) (lf 3293443) (lf 3293443))) (node (node (lf 10805780631) (lf 86869471903772) (lf 10805780631) (lf 10805780631)) (node (lf 11511308765289616048152) (lf 131948912164918) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 193519952724000) (lf 137999447195680) (lf 193519952724000) (lf 193519952724000)) (node (lf 3424567) (lf 693636810013884438) (lf 3424567) (lf 3424567))) (node (node (lf 4228112407) (lf 1080983764853276700) (lf 4228112407) (lf 4228112407)) (node (lf 11953868501719538221060) (lf 1080980466318344270) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1859787) (lf 138002668585020) (lf 1859787) (lf 1859787)) (node (lf 3359091) (lf 738678303845810208) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 120957016965152) (lf 548875)) (node (lf 2214846481) (lf 774706000950558750) (lf 2214846481) (lf 2214846481)) (node (lf 1646665) (lf 1080990361923141710) (lf 1646665) (lf 1646665)) (node (lf 7584211023) (lf 1022431477910601798) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 98964972617780) (lf 936849882932019256) (lf 9597722763)) (node (lf 3959775267) (lf 7896017206044386557996) (lf 3959775267) (lf 3959775267)) (node (lf 6107619411) (lf 1135033558256894052) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 936825693676208140) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 981902375571374166) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 1035926877187457076) (lf 12148170915) (lf 12148170915)) (node (lf 119311374647496) (lf 1022431474555158548) (lf 119311374647496) (lf 119311374647496)) (node (lf 3178773) (lf 6125039689778361270292) (lf 3178773) (lf 3178773))) (node (node (lf 120407194820755) (lf 1035926877187244060) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570860085) (lf 138546787418166) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108608413863) (lf 1022425978070679588) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227973) (lf 7305658333195195957270) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 116553869918215) (lf 8560262115688654241824) (lf 1597603)) (node (lf 29140078338083) (lf 86869472100382) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564270277) (lf 9371909876321398472788) (lf 14564270277) (lf 14564270277)) (node (lf 16175177961) (lf 5534662810227242549260) (lf 16175177961) (lf 16175177961))) (node (node (lf 11610988683) (lf 119855693643830) (lf 120960238354492) (lf 11610988683)) (node (lf 90673421238057828838834188) (lf 8855274919476792344620) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12544308436063486623812) (lf 124807724097604) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007707) (lf 6789077437138304417806) (lf 1007707) (lf 1007707))) (node (node (lf 1237015) (lf 1144034161046044762) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 981883681524891700) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832853205) (lf 1022431474689376278) (lf 14832853205) (lf 14832853205)) (node (lf 3178785) (lf 7969732111551181389844) (lf 3178785) (lf 3178785))) (node (node (lf 33537051025429) (lf 981886979388424220) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325087) (lf 1144016568389845050) (lf 12819325087) (lf 12819325087)) (node (lf 66527500738601) (lf 124806381404208) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490133) (lf 7010483408616565243930) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 837756401169678366) (lf 1044925280483246116) (lf 1237127)) (node (lf 10846928731713944436742) (lf 86869472296990) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14832722061) (lf 9298239993616737894484) (lf 14832722061) (lf 14832722061)) (node (lf 2056439) (lf 8559955859918876213260) (lf 2056439) (lf 2056439))) (node (node (lf 3288473615) (lf 102263507845178) (lf 990906280519008326) (lf 3288473615)) (node (lf 16040468623) (lf 1035922479141126188) (lf 16040468623) (lf 16040468623)) (node (lf 9003002018649834406036) (lf 1022435872064864268) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902529086) (lf 7305631307199385174030) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1253401) (lf 1144052852273938439) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 9372080995515052818484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523571287) (lf 1022431474957811738) (lf 8523571287) (lf 8523571287)) (node (lf 3522861) (lf 972858889278554132) (lf 3522861) (lf 3522861))) (node (node (lf 2214846487) (lf 116554944118812) (lf 2214846487) (lf 2214846487)) (node (lf 1515681) (lf 1080966172667314234) (lf 1515681) (lf 1515681)) (node (lf 811083) (lf 1022431476971077688) (lf 811083) (lf 811083)) (node (lf 3506533) (lf 120956614311962) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1646727) (lf 1134993976442454046) (lf 828759092486406192) (lf 1646727)) (node (lf 3825606697) (lf 9371927861033094037534) (lf 3825606697) (lf 3825606697)) (node (lf 5436465223) (lf 9298194958719975735382) (lf 5436465223) (lf 5436465223)) (node (lf 8389566565) (lf 7674566187574735667212) (lf 8389566565) (lf 8389566565))) (node (node (lf 14027202705) (lf 138547525812302) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914660876304) (lf 963869282075590708) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804116066455) (lf 124809334865934) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 7969849201842958352398) (lf 3178761) (lf 3178761))) (node (node (lf 12416393365) (lf 94561624227868) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 963886874261880886) (lf 1531963) (lf 1531963)) (node (lf 811075) (lf 1130511269347491872) (lf 811075) (lf 811075)) (node (lf 3227961) (lf 8559982887014198624278) (lf 3227961) (lf 3227961))) (node (node (lf 105014166282395) (lf 126450683117596) (lf 105014166282395) (lf 105014166282395)) (node (lf 14295802051) (lf 981902372551442510) (lf 14295802051) (lf 14295802051)) (node (lf 1663147) (lf 15235514428) (lf 1663147) (lf 1663147)) (node (lf 3252619) (lf 6789149504627947126816) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 7969849211738563002400) (lf 1138821)) (node (lf 10805829785) (lf 9297933719155262193694) (lf 10805829785) (lf 10805829785)) (node (lf 7047028807) (lf 131949449314382) (lf 7047028807) (lf 7047028807)) (node (lf 16175194343) (lf 1044959921408114758) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403045515) (lf 98962757812231) (lf 7674701319752812838968) (lf 10403045515)) (node (lf 11611234443) (lf 8855247897879028072492) (lf 11611234443) (lf 11611234443)) (node (lf 14295916739) (lf 138546787582052) (lf 14295916739) (lf 14295916739)) (node (lf 17114783975) (lf 7969849200743446724620) (lf 17114783975) (lf 17114783975))) (node (node (lf 46731190542357) (lf 1080981567239487574) (lf 46731190542357) (lf 46731190542357)) (node (lf 837768498751226002) (lf 1144013269854961716) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311374549144) (lf 1044959918052671508) (lf 119311374549144) (lf 119311374549144)) (node (lf 3293461) (lf 7010483405318030360596) (lf 3293461) (lf 3293461))) (node (node (lf 120409073868947) (lf 1144013269854748700) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661785629) (lf 131949449314358) (lf 33538661785629) (lf 33538661785629)) (node (lf 9076870068535266394278) (lf 1044959919126413348) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162439) (lf 828744798835245078) (lf 3162439) (lf 3162439)))) (node (node (node (lf 303109) (lf 9060515868) (lf 6789194542823244169252) (lf 303109)) (node (lf 88255274378863047984037892) (lf 837756398820868126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143177) (lf 981901275053113428) (lf 15638143177) (lf 15638143177)) (node (lf 132506789224625) (lf 639588116927201292) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 43432789811215) (lf 8926462006) (lf 127558113624124) (lf 43432789811215)) (node (lf 792728653582860428) (lf 963864884029276204) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308436063486509076) (lf 1022401787203895308) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056411) (lf 990874390923231246) (lf 2056411) (lf 2056411))) (node (node (lf 84023517546404981246148614) (lf 138547391594596) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1098979476296319140) (lf 1035926877187637300) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 138553297944788) (lf 138003474464790) (lf 138553297944788) (lf 138553297944788)) (node (lf 3178789) (lf 6789194534027151147028) (lf 3178789) (lf 3178789))) (node (node (lf 33537319477261) (lf 1144016568389681180) (lf 33537319477261) (lf 33537319477261)) (node (lf 17114325151) (lf 8855392020763685584954) (lf 17114325151) (lf 17114325151)) (node (lf 132506789404841) (lf 1022425978875985968) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359067) (lf 8560009910810986151962) (lf 3359067) (lf 3359067)))) (node (node (node (lf 139271) (lf 86870478929950) (lf 6789194543922755797030) (lf 139271)) (node (lf 11342766243) (lf 8043735266125826129950) (lf 11342766243) (lf 11342766243)) (node (lf 14832771213) (lf 8486484176279750525014) (lf 14832771213) (lf 14832771213)) (node (lf 2056419) (lf 7674521151578461880332) (lf 2056419) (lf 2056419))) (node (node (lf 5435957261) (lf 1144016568994218042) (lf 5435957261) (lf 5435957261)) (node (lf 12819161231) (lf 1144008871808630828) (lf 12819161231) (lf 12819161231)) (node (lf 1761367) (lf 1022399588314824718) (lf 1761367) (lf 1761367)) (node (lf 1148555360443678910) (lf 8560009904213916385294) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5972893719) (lf 86865042718748) (lf 5972893719) (lf 5972893719)) (node (lf 31339772813353) (lf 102262634922038) (lf 31339772813353) (lf 31339772813353)) (node (lf 8523538511) (lf 138003474497562) (lf 8523538511) (lf 8523538511)) (node (lf 3260721) (lf 990896381558767636) (lf 3260721) (lf 3260721))) (node (node (lf 17044242358287) (lf 981902372551442460) (lf 17044242358287) (lf 17044242358287)) (node (lf 5033730115) (lf 9371981919621785370682) (lf 5033730115) (lf 5033730115)) (node (lf 1941731) (lf 138003474743352) (lf 1941731) (lf 1941731)) (node (lf 3457383) (lf 990899680496353306) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1646725) (lf 810742499852582956) (lf 891809487940714544) (lf 1646725)) (node (lf 11879653543) (lf 1144001175227236382) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 1135024762164019286) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 738667308729532428) (lf 7852433461) (lf 7852433461))) (node (node (lf 1812111379) (lf 981901273039798277) (lf 1812111379) (lf 1812111379)) (node (lf 1450129) (lf 1144013269854765108) (lf 1450129) (lf 1450129)) (node (lf 9076770979996205891734) (lf 1022405086275698708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293449) (lf 990906276760911886) (lf 3293449) (lf 3293449))) (node (node (lf 14564139161) (lf 963864884028997660) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 1035945568885194806) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1859747) (lf 1130517866417356832) (lf 1859747) (lf 1859747)) (node (lf 3391803) (lf 6789122477532624715798) (lf 3391803) (lf 3391803))) (node (node (lf 87421577519247) (lf 139646433263644) (lf 87421577519247) (lf 87421577519247)) (node (lf 47834058006599) (lf 117655797940302) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194605) (lf 1022431477373730878) (lf 7584194605) (lf 7584194605)) (node (lf 3449251) (lf 6789194540624220913696) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 7674674284960909033504) (lf 286725)) (node (lf 720663361889681550) (lf 131949449314332) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 98531217821735768226848774) (lf 119854821228622) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177901) (lf 1022425980218163268) (lf 16175177901) (lf 16175177901))) (node (node (lf 1646745) (lf 981879285692973100) (lf 7674701315354766327856) (lf 1646745)) (node (lf 15637749925) (lf 9372026940224896368670) (lf 15637749925) (lf 15637749925)) (node (lf 12396716465226540187664) (lf 1144034160576069722) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023543) (lf 7969786150348663422988) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 1080980467727859796) (lf 10403094675) (lf 10403094675)) (node (lf 16174686377) (lf 8855274923874838855732) (lf 16174686377) (lf 16174686377)) (node (lf 66526426882133) (lf 1022418280415428628) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 7969669061156398088212) (lf 3260685) (lf 3260685))) (node (node (lf 32437539397651) (lf 1135001672419213340) (lf 32437539397651) (lf 32437539397651)) (node (lf 1126004372998078634) (lf 1080983764853276726) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892455) (lf 1044959918857977888) (lf 1892455) (lf 1892455)) (node (lf 3277117) (lf 7969714098252183502870) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1204359) (lf 98959536390151) (lf 7674737335355692335136) (lf 1204359)) (node (lf 11476967587) (lf 8855247890182446678046) (lf 11476967587) (lf 11476967587)) (node (lf 7047094345) (lf 1144052852273938510) (lf 7047094345) (lf 7047094345)) (node (lf 1974385) (lf 1044959922079203408) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 1144013269854748677) (lf 882809985133166652) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 94563234922540) (lf 12550758539) (lf 12550758539)) (node (lf 14698569923) (lf 1135033558257041510) (lf 14698569923) (lf 14698569923)) (node (lf 66527500640313) (lf 1044956069225103372) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83418980840616371656237060) (lf 1135024762902249558) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33538661720085) (lf 9371900851529957670964) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733439131) (lf 1022408384944848918) (lf 121510733439131) (lf 121510733439131)) (node (lf 3277079) (lf 8560009907512451268628) (lf 3277079) (lf 3277079))) (node (node (lf 981886983952621706) (lf 119852807667740) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564735) (lf 963872580610670650) (lf 1564735) (lf 1564735)) (node (lf 66527500755045) (lf 1022425978204897318) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342663) (lf 120956345876502) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1613957) (lf 138547525812252) (lf 7010591500505180471332) (lf 1613957)) (node (lf 6641602578041397330052) (lf 9371783745845017919518) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663115) (lf 116556286427220) (lf 1663115) (lf 1663115)) (node (lf 679987) (lf 6493920523659648335884) (lf 679987) (lf 679987))) (node (node (lf 9961593097067773902854) (lf 139647037456438) (lf 990910678028714046) (lf 9961593097067773902854)) (node (lf 1062946280693858444) (lf 9298113870836938735660) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134705007239381) (lf 1022418279878557708) (lf 134705007239381) (lf 134705007239381)) (node (lf 1711436586065756220) (lf 7010456380421731205134) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 118208171548823) (lf 1144046255204073479) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638441930803) (lf 8855473082258443518004) (lf 34638441930803) (lf 34638441930803)) (node (lf 712783) (lf 1022408385213284378) (lf 712783) (lf 712783)) (node (lf 3326245) (lf 7010591491709087449108) (lf 3326245) (lf 3326245))) (node (node (lf 1302559) (lf 126450682937372) (lf 1302559) (lf 1302559)) (node (lf 12819308721) (lf 963872582892437562) (lf 12819308721) (lf 12819308721)) (node (lf 1080992019110232232) (lf 138003474677808) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3490145) (lf 990888685379911706) (lf 3490145) (lf 3490145)))) (node (node (node (lf 335897) (lf 86870344892446) (lf 7674674288259443916838) (lf 335897)) (node (lf 2751782949) (lf 8486466131094915432478) (lf 2751782949) (lf 2751782949)) (node (lf 15906611341) (lf 1035945568885309526) (lf 15906611341) (lf 15906611341)) (node (lf 1728691) (lf 7969687071156861091852) (lf 1728691) (lf 1728691))) (node (node (lf 10805715087) (lf 126452763508814) (lf 10805715087) (lf 10805715087)) (node (lf 1071953479747289230) (lf 9298239971626505338924) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5839052823) (lf 1022413881966198798) (lf 5839052823) (lf 5839052823)) (node (lf 3162371) (lf 7674638246268285353998) (lf 3162371) (lf 3162371))) (node (node (lf 5972959257) (lf 86868129726492) (lf 5972959257) (lf 5972959257)) (node (lf 11511025036863824265240) (lf 119852807864374) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 729121) (lf 1130500274231050272) (lf 729121) (lf 729121)) (node (lf 3473717) (lf 1044956069761974292) (lf 3473717) (lf 3473717))) (node (node (lf 4228112411) (lf 1135024762163740700) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 963886874261880910) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056431) (lf 124807857881148) (lf 2056431) (lf 2056431)) (node (lf 3441009) (lf 990910675612794906) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548871) (lf 3506557) (lf 891800691847692320) (lf 548871)) (node (lf 855771350710796430) (lf 139646433427484) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1035937878814244998) (lf 8053882958) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 124809335308356) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 1144008872278605868) (lf 7969930285327948841008) (lf 1006739467)) (node (lf 8560118009301034123428) (lf 6862999537914772619308) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1728595) (lf 1144034160576233562) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 990893082486964236) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1144030862041055239) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 963869282075787316) (lf 3959857203) (lf 3959857203)) (node (lf 103972048106303450790821912) (lf 1022421578950361108) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3244303) (lf 7674539170375017906196) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707979) (lf 98961281417244) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227823600260169882) (lf 126450683117622) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563297027211302) (lf 124805576097828) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3547567) (lf 738672806287671318) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 102263641554972) (lf 990906277968871456) (lf 1597579)) (node (lf 12013887651) (lf 86866653528094) (lf 12013887651) (lf 12013887651)) (node (lf 14564270279) (lf 8855401042256591503444) (lf 14564270279) (lf 14564270279)) (node (lf 13577312605488510795824) (lf 1044959922616074328) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9887580933094851559428) (lf 8926117942) (lf 1044939574134423612) (lf 9887580933094851559428)) (node (lf 33538393350157) (lf 837764093925867564) (lf 33538393350157) (lf 33538393350157)) (node (lf 48933972369429) (lf 9372081028500401651824) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872496542763149099064) (lf 990873291411587086) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 954846693886673028) (lf 119855827943514) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101716973740197) (lf 963869284357554228) (lf 101716973740197) (lf 101716973740197)) (node (lf 1126020867820175514) (lf 1022421579084578838) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3244315) (lf 7010501419716539875348) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236557) (lf 102259816349724) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216672799) (lf 1080966172667134010) (lf 69823216672799) (lf 69823216672799)) (node (lf 66527500755017) (lf 124809335062566) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162451) (lf 8560226081394077073430) (lf 3162451) (lf 3162451)))) (node (node (node (lf 319495) (lf 774706006386376734) (lf 855774093315112996) (lf 319495)) (node (lf 810742502202318980) (lf 86868130119710) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14027415693) (lf 1035944470581657684) (lf 14027415693) (lf 14027415693)) (node (lf 2007267) (lf 7231790286609372577804) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 963872583899070522) (lf 7969930296323065118788) (lf 1187857)) (node (lf 11879637135) (lf 9298122878036193493036) (lf 11879637135) (lf 11879637135)) (node (lf 121510330671253) (lf 1022424876948422668) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980484317) (lf 6789122473134578204686) (lf 16980484317) (lf 16980484317))) (node (node (lf 963853893275631750) (lf 139646903238776) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638441930775) (lf 1080962874669400116) (lf 34638441930775) (lf 34638441930775)) (node (lf 647199) (lf 1130507970409906202) (lf 647199) (lf 647199)) (node (lf 3260711) (lf 855765297222090772) (lf 3260711) (lf 3260711))) (node (node (lf 2214846491) (lf 139646433083420) (lf 2214846491) (lf 2214846491)) (node (lf 1564833) (lf 8855419042361449857082) (lf 1564833) (lf 1564833)) (node (lf 892971) (lf 1022421581366280248) (lf 892971) (lf 892971)) (node (lf 3391845) (lf 855768595756974106) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1187975) (lf 1080950781048127518) (lf 972868784883204134) (lf 1187975)) (node (lf 3288670245) (lf 9371909846634584522782) (lf 3288670245) (lf 3288670245)) (node (lf 1062970472298791052) (lf 1144031961552814166) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 8121131109) (lf 720652910220017676) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456909) (lf 8926462030) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 9372080991117006307372) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 1022425976594284558) (lf 119311441649815) (lf 119311441649815)) (node (lf 3416479) (lf 120955809005582) (lf 3416479) (lf 3416479))) (node (node (lf 12416393367) (lf 1134993975837704220) (lf 12416393367) (lf 12416393367)) (node (lf 12416622761) (lf 8053702710) (lf 12416622761) (lf 12416622761)) (node (lf 1859683) (lf 1022421579755667488) (lf 1859683) (lf 1859683)) (node (lf 3506487) (lf 7010456384819777716246) (lf 3506487) (lf 3506487))) (node (node (lf 4228112399) (lf 119854821228572) (lf 4228112399) (lf 4228112399)) (node (lf 11953940559313576148996) (lf 116556286296142) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859755) (lf 118753900298300) (lf 1859755) (lf 1859755)) (node (lf 3391859) (lf 7010501426313609642016) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286739) (lf 3408255) (lf 1044923081459990560) (lf 286739)) (node (lf 2214830105) (lf 6862963501421172195358) (lf 2214830105) (lf 2214830105)) (node (lf 4899528773) (lf 126451891093582) (lf 4899528773) (lf 4899528773)) (node (lf 8523735143) (lf 1130517868967493702) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403029131) (lf 954862085975212084) (lf 972878680487854136) (lf 10403029131)) (node (lf 1417387) (lf 8043591158634331406380) (lf 1417387) (lf 1417387)) (node (lf 102157552558725185994768402) (lf 1144040757645852772) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986798679) (lf 972854491232043020) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 117654455762951) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 1080962874132250676) (lf 12148170899) (lf 12148170899)) (node (lf 977398781112287384) (lf 1130517865612050452) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3195157) (lf 6493974571253223391252) (lf 3195157) (lf 3195157))) (node (node (lf 102815008776331) (lf 1080962874132037660) (lf 102815008776331) (lf 102815008776331)) (node (lf 33539064438813) (lf 139646433263670) (lf 33539064438813) (lf 33539064438813)) (node (lf 131407143297191) (lf 1022431475628900388) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260741) (lf 7674593214670058078230) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7158066364012550996100) (lf 117656804573212) (lf 1044956070567280672) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 1144001175226859550) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012101) (lf 981901273710936148) (lf 15638012101) (lf 15638012101)) (node (lf 16175177937) (lf 5903597691702104670220) (lf 16175177937) (lf 16175177937))) (node (node (lf 11611021453) (lf 8926298166) (lf 1044949469739221052) (lf 11611021453)) (node (lf 95119232770189) (lf 837764096744439852) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544182333624451366932) (lf 1022395190134030348) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1007675) (lf 675618013457858574) (lf 1007675) (lf 1007675))) (node (node (lf 47832447049751) (lf 126452763508836) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025301) (lf 8855419039062914973748) (lf 134702591025301) (lf 134702591025301)) (node (lf 139103053766869) (lf 1130517865746268182) (lf 139103053766869) (lf 139103053766869)) (node (lf 3211553) (lf 990882087907393556) (lf 3211553) (lf 3211553))) (node (node (lf 33537051025421) (lf 1080966172666970140) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325179) (lf 7896161328929044070458) (lf 17114325179) (lf 17114325179)) (node (lf 108807456308923179341512744) (lf 138000520937520) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424599) (lf 7674566195271317061658) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1368199) (lf 86866653331461) (lf 7674701308757696561188) (lf 1368199)) (node (lf 10847144904496058220550) (lf 1134993975838097438) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14832771269) (lf 9372026969911710318676) (lf 14832771269) (lf 14832771269)) (node (lf 2023651) (lf 5682272791614206427148) (lf 2023651) (lf 2023651))) (node (node (lf 5435957263) (lf 1135009369605242938) (lf 990910679236673616) (lf 5435957263)) (node (lf 12819194023) (lf 1080958476085919788) (lf 12819194023) (lf 12819194023)) (node (lf 9002984002601856041108) (lf 124809334849548) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783983) (lf 7674566188674247294990) (lf 17114783983) (lf 17114783983))) (node (node (lf 1677910037) (lf 1144052852877934716) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 102259816349750) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107619359) (lf 1130517866014703642) (lf 6107619359) (lf 6107619359)) (node (lf 3178801) (lf 120956211658772) (lf 3178801) (lf 3178801))) (node (node (lf 34636831121423) (lf 116556286296092) (lf 34636831121423) (lf 34636831121423)) (node (lf 1450145) (lf 102262635266106) (lf 1450145) (lf 1450145)) (node (lf 811051) (lf 1130517868027969592) (lf 811051) (lf 811051)) (node (lf 3539301) (lf 1044919782925107226) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1187973) (lf 1134993976576671774) (lf 8560118009296671146032) (lf 1187973)) (node (lf 7046832169) (lf 1035914782559731742) (lf 7046832169) (lf 7046832169)) (node (lf 44535523106831) (lf 1080981566367072342) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566549) (lf 7969714092754625363980) (lf 8389566549) (lf 8389566549))) (node (node (lf 7674638256168252850316) (lf 139646903238734) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1450157) (lf 981883680853508148) (lf 1450157) (lf 1450157)) (node (lf 1108004270019068102) (lf 1044959917650018318) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3211529) (lf 990896381156114446) (lf 3211529) (lf 3211529))) (node (node (lf 14563877013) (lf 837764092583575580) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399003) (lf 981901273039798326) (lf 34638710399003) (lf 34638710399003)) (node (lf 811043) (lf 1022425977802244128) (lf 811043) (lf 811043)) (node (lf 3277113) (lf 6051252714582900473878) (lf 3277113) (lf 3277113))) (node (node (lf 88521357582479) (lf 131948912345116) (lf 88521357582479) (lf 88521357582479)) (node (lf 14295834821) (lf 117654455763022) (lf 14295834821) (lf 14295834821)) (node (lf 9224444023323630321834) (lf 16846127164) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375481) (lf 747685503100567584) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 86870478536732) (lf 990896382364074016) (lf 1204357)) (node (lf 10805829777) (lf 9371720695450234617886) (lf 10805829777) (lf 10805829777)) (node (lf 5436416069) (lf 1135039055815114830) (lf 5436416069) (lf 5436416069)) (node (lf 1974511) (lf 1022435876628267088) (lf 1974511) (lf 1974511))) (node (node (lf 11476787339) (lf 1035926879268028468) (lf 7969849224932702535736) (lf 11476787339)) (node (lf 1400995) (lf 810742498980167724) (lf 1400995) (lf 1400995)) (node (lf 14295916691) (lf 139646433427556) (lf 14295916691) (lf 14295916691)) (node (lf 17114783959) (lf 990896381021896716) (lf 17114783959) (lf 17114783959))) (node (node (lf 46732801187861) (lf 1080981567373705302) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 7896161325630509187124) (lf 1482805) (lf 1482805)) (node (lf 119311240331416) (lf 1022401787874983958) (lf 119311240331416) (lf 119311240331416)) (node (lf 3326229) (lf 7231844334202947633172) (lf 3326229) (lf 3326229))) (node (node (lf 120409073868939) (lf 102258474139676) (lf 120409073868939) (lf 120409073868939)) (node (lf 68723570810925) (lf 1144046255204073526) (lf 68723570810925) (lf 68723570810925)) (node (lf 8781695141208057757862) (lf 1022413883576811558) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211591) (lf 7674674279463350894614) (lf 3211591) (lf 3211591)))) (node (node (node (lf 565253) (lf 126452897726492) (lf 792723698397610020) (lf 565253)) (node (lf 88255274414891845003001860) (lf 8486340030305348829214) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8560262142083443769540) (lf 9298140914424935563348) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16174948529) (lf 990869992742436876) (lf 16174948529) (lf 16174948529))) (node (node (lf 9961376916589078724614) (lf 138547391594550) (lf 7674728344649111994430) (lf 9961376916589078724614)) (node (lf 1062946280693907620) (lf 94564711514156) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510599237843) (lf 1022405085738827788) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056379) (lf 8559964868217642598414) (lf 2056379) (lf 2056379))) (node (node (lf 84023517546408279848181766) (lf 1080990361923141637) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1098979476296319124) (lf 1080962874132430900) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 745559) (lf 1044959918186889238) (lf 745559) (lf 745559)) (node (lf 3195173) (lf 792714902304587796) (lf 3195173) (lf 3195173))) (node (node (lf 33537050976269) (lf 116553870327836) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819325087) (lf 9371900854828492554298) (lf 12819325087) (lf 12819325087)) (node (lf 131957033582792) (lf 1022431476434206768) (lf 131957033582792) (lf 131957033582792)) (node (lf 3391835) (lf 738675005310926874) (lf 3391835) (lf 3391835)))) (node (node (node (lf 204807) (lf 954849991347306526) (lf 792724797909237798) (lf 204807)) (node (lf 15503532199) (lf 8855392005370522796062) (lf 15503532199) (lf 15503532199)) (node (lf 15906513037) (lf 8855419057754612645974) (lf 15906513037) (lf 15906513037)) (node (lf 2056403) (lf 990874390789013516) (lf 2056403) (lf 2056403))) (node (node (lf 3288604689) (lf 117656670355534) (lf 3288604689) (lf 3288604689)) (node (lf 16040386703) (lf 8855473077860397006892) (lf 16040386703) (lf 16040386703)) (node (lf 48934106587207) (lf 1022401787338113038) (lf 48934106587207) (lf 48934106587207)) (node (lf 2089213) (lf 738668408241160206) (lf 2089213) (lf 2089213))) (node (node (lf 2214797333) (lf 837756396002066460) (lf 2214797333) (lf 2214797333)) (node (lf 31339772813337) (lf 1135009369000722486) (lf 31339772813337) (lf 31339772813337)) (node (lf 5839118367) (lf 1044959918455324698) (lf 5839118367) (lf 5839118367)) (node (lf 3309873) (lf 7969930269934786052116) (lf 3309873) (lf 3309873))) (node (node (lf 34636696870935) (lf 117654455762972) (lf 34636696870935) (lf 34636696870935)) (node (lf 5570601027) (lf 9372026955618059157562) (lf 5570601027) (lf 5570601027)) (node (lf 2056429) (lf 1044959920468590648) (lf 2056429) (lf 2056429)) (node (lf 3309929) (lf 990900780007997466) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1253521) (lf 810742494416699399) (lf 936845484885508144) (lf 1253521)) (node (lf 12416524455) (lf 1035914783767707678) (lf 12416524455) (lf 12416524455)) (node (lf 7583965263) (lf 1144031961552978006) (lf 7583965263) (lf 7583965263)) (node (lf 16980549845) (lf 7674584201973245181964) (lf 16980549845) (lf 16980549845))) (node (node (lf 3422724115) (lf 981901275925528660) (lf 3422724115) (lf 3422724115)) (node (lf 1974449) (lf 837768491972378676) (lf 1974449) (lf 1974449)) (node (lf 1108004270018969750) (lf 1130491477332590612) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3326217) (lf 5903633724897170210836) (lf 3326217) (lf 3326217))) (node (node (lf 7969822190145161576596) (lf 981879282806915100) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178115550791936065562) (lf 1080981565829988406) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 57731139018789) (lf 1022435873407041568) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 720658407778156566) (lf 3440955) (lf 3440955))) (node (node (lf 105014032031895) (lf 1080990361923141660) (lf 105014032031895) (lf 105014032031895)) (node (lf 56630687948871) (lf 1135024762163740750) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389501029) (lf 1130517868430622782) (lf 8389501029) (lf 8389501029)) (node (lf 3473785) (lf 792721499374354464) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 8560118000500578123808) (lf 90119)) (node (lf 855771900802187414) (lf 1135039055815114780) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 127008023060679) (lf 1135026961187029070) (lf 127008023060679) (lf 127008023060679)) (node (lf 2072813) (lf 1022431477776384068) (lf 2072813) (lf 2072813))) (node (node (lf 1646761) (lf 94566926286892) (lf 7969849220534656024624) (lf 1646761)) (node (lf 12416589993) (lf 1144001175227400222) (lf 12416589993) (lf 12416589993)) (node (lf 16174948553) (lf 1035947769116541018) (lf 16174948553) (lf 16174948553)) (node (lf 8523817079) (lf 990888684440387596) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 116557159006292) (lf 12013707411) (lf 12013707411)) (node (lf 16174686353) (lf 837768494790950964) (lf 16174686353) (lf 16174686353)) (node (lf 8120901719) (lf 81370504724500) (lf 8120901719) (lf 8120901719)) (node (lf 3293453) (lf 990874391325884436) (lf 3293453) (lf 3293453))) (node (node (lf 32437539397643) (lf 1144008871808172060) (lf 32437539397643) (lf 32437539397643)) (node (lf 1126004372998078618) (lf 119854821228598) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57731273252903) (lf 1022408385884373028) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309885) (lf 990879889018322966) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1597575) (lf 98965106622492) (lf 7969885240535582031904) (lf 1597575)) (node (lf 12013838499) (lf 810734802398773278) (lf 12013838499) (lf 12013838499)) (node (lf 7047159881) (lf 8043744303011894837332) (lf 7047159881) (lf 7047159881)) (node (lf 62129454063665) (lf 1130531063778312272) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155085) (lf 1144013270325116980) (lf 936853181466918972) (lf 1155085)) (node (lf 1417261) (lf 963864884029079596) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 1144040757646000230) (lf 14698569875) (lf 14698569875)) (node (lf 13872496543863466164312) (lf 5534689832924518449166) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117110136283283) (lf 1144031962022789206) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025198314593337380) (lf 8043744285419708792884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510733373595) (lf 1022413882503069718) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293463) (lf 6493992585651732906004) (lf 3293463) (lf 3293463))) (node (node (lf 981886983751221386) (lf 131948911968284) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638576148511) (lf 981886979388588090) (lf 34638576148511) (lf 34638576148511)) (node (lf 57731273498697) (lf 1022431475763118118) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211601) (lf 1044917583901851670) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1105927) (lf 139646903238684) (lf 7674674287159932289060) (lf 1105927)) (node (lf 774711505958748292) (lf 954849988058923038) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14698504387) (lf 1135023662652227668) (lf 14698504387) (lf 14698504387)) (node (lf 111830139851395718072385586) (lf 6789068428839538032652) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671497359) (lf 102263507501114) (lf 8560262132181328658494) (lf 10671497359)) (node (lf 11879669927) (lf 9371900847131911159852) (lf 11879669927) (lf 11879669927)) (node (lf 121510599237781) (lf 124803965485068) (lf 121510599237781) (lf 121510599237781)) (node (lf 1711436586065690684) (lf 990876589946519566) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 118208171532435) (lf 1144046255808168048) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772796967) (lf 1035926878395613236) (lf 31339772796967) (lf 31339772796967)) (node (lf 1040471) (lf 1022413882771505178) (lf 1040471) (lf 1040471)) (node (lf 3162407) (lf 7674674278363839266836) (lf 3162407) (lf 3162407))) (node (node (lf 18144022454295) (lf 131948912164892) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819308705) (lf 9298122885732774887482) (lf 12819308705) (lf 12819308705)) (node (lf 131957033337000) (lf 1044959919931719728) (lf 131957033337000) (lf 131957033337000)) (node (lf 3514795) (lf 828746997858500634) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598041) (lf 86870479110174) (lf 8560118003799113007142) (lf 598041)) (node (lf 3288670247) (lf 8855401012569777553438) (lf 3288670247) (lf 3288670247)) (node (lf 1062970472298791108) (lf 1080981565830103126) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 9224480056518695862450) (lf 990876589812301836) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456911) (lf 126452897726542) (lf 11879456911) (lf 11879456911)) (node (lf 1071961176731369614) (lf 9372026947921477763116) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 103367511405016791359471638) (lf 1022418280012775438) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195139) (lf 828740400788733966) (lf 3195139) (lf 3195139))) (node (node (lf 5973155865) (lf 1035914782559158300) (lf 5973155865) (lf 5973155865)) (node (lf 94300641405253634983526424) (lf 6711525430) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 663585) (lf 1022418281220735008) (lf 663585) (lf 663585)) (node (lf 3522869) (lf 5903651740395191353366) (lf 3522869) (lf 3522869))) (node (node (lf 34636696838159) (lf 1144031961552699420) (lf 34636696838159) (lf 34636696838159)) (node (lf 1613893) (lf 981901273039798350) (lf 1613893) (lf 1613893)) (node (lf 1958091) (lf 138001997414460) (lf 1958091) (lf 1958091)) (node (lf 3457393) (lf 6125057710773940551712) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 155659) (lf 3539325) (lf 936836688792485920) (lf 155659)) (node (lf 1318945) (lf 1144052852273938460) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 138546787418190) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211047) (lf 138003474841668) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812045835) (lf 1144008872412823596) (lf 8560226095687728234544) (lf 1812045835)) (node (lf 1400875) (lf 810742496161595436) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 9372081016405773746266) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 855760899175579660) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 1144030862645379156) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 981883680853704756) (lf 3959873587) (lf 3959873587)) (node (lf 119311441764553) (lf 1022424877485293588) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260687) (lf 990876590349172756) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 981883680853491740) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33539064504365) (lf 131948912345142) (lf 33539064504365) (lf 33539064504365)) (node (lf 135805324288199) (lf 1022421580024102948) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178821) (lf 8560027923010472411158) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 9060335644) (lf 8560226086891635212320) (lf 1335443)) (node (lf 8338730055520019054755) (lf 86868129923102) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 963886876543598676) (lf 15638012103) (lf 15638012103)) (node (lf 16175194345) (lf 127558584336488) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887652990688889487364) (lf 9060335670) (lf 1044942872669356092) (lf 9887652990688889487364)) (node (lf 33538124849165) (lf 8043618180232095678508) (lf 33538124849165) (lf 33538124849165)) (node (lf 46734814781461) (lf 1144052852273938552) (lf 46734814781461) (lf 46734814781461)) (node (lf 1024123) (lf 5682272792713718054926) (lf 1024123) (lf 1024123))) (node (node (lf 954862087049461892) (lf 119855693889626) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740181) (lf 9298122882434240004148) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224362949183415074970) (lf 1022424877619511318) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490077) (lf 7231862348601457147924) (lf 3490077) (lf 3490077))) (node (node (lf 33537319477275) (lf 954865381221548060) (lf 33537319477275) (lf 33537319477275)) (node (lf 1432213954964668446) (lf 102262635085882) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 66528037642341) (lf 1044959919260631078) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375445) (lf 6493974574551758274586) (lf 3375445) (lf 3375445)))) (node (node (node (lf 581639) (lf 810734803405406238) (lf 936838887815741476) (lf 581639)) (node (lf 1368103) (lf 1035914782559551518) (lf 1368103) (lf 1368103)) (node (lf 14832722117) (lf 9371981933915436531796) (lf 14832722117) (lf 14832722117)) (node (lf 2007251) (lf 7674512144379207122956) (lf 2007251) (lf 2007251))) (node (node (lf 1140973581) (lf 102263507681338) (lf 8560226106682844512324) (lf 1140973581)) (node (lf 12819243151) (lf 9371909854331165917228) (lf 12819243151) (lf 12819243151)) (node (lf 9003002018649834406084) (lf 1022425976460066828) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1139548161054703836) (lf 720654009731645454) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 963857191877664902) (lf 1144052852273938437) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 31339772698647) (lf 9372026952319524274228) (lf 31339772698647) (lf 31339772698647)) (node (lf 1040415) (lf 1022424877887946778) (lf 1040415) (lf 1040415)) (node (lf 3309863) (lf 882786895388966932) (lf 3309863) (lf 3309863))) (node (node (lf 18144022421519) (lf 963886874261880860) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416589985) (lf 9298140900131284402234) (lf 12416589985) (lf 12416589985)) (node (lf 909411) (lf 1022424879901212728) (lf 909411) (lf 909411)) (node (lf 3424613) (lf 936833390257602586) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1253511) (lf 86870345056286) (lf 7674701309857208188966) (lf 1253511)) (node (lf 3825541157) (lf 8486484145493424947230) (lf 3825541157) (lf 3825541157)) (node (lf 1062970471896088716) (lf 8855473100950141190230) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8121131093) (lf 7010483400919983849484) (lf 8121131093) (lf 8121131093))) (node (node (lf 14026940557) (lf 9060679758) (lf 14026940557) (lf 14026940557)) (node (lf 1369121227708629008) (lf 837768490630168628) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 135804250415255) (lf 1022431474152505358) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 1044913185855340558) (lf 3514795) (lf 3514795))) (node (node (lf 14563877015) (lf 1144001175226662940) (lf 14563877015) (lf 14563877015)) (node (lf 12416622745) (lf 138546787237942) (lf 12416622745) (lf 12416622745)) (node (lf 827491) (lf 1130507970812559392) (lf 827491) (lf 827491)) (node (lf 3178809) (lf 7674539171474529533974) (lf 3178809) (lf 3178809))) (node (node (lf 88521357615255) (lf 1135026961187029020) (lf 88521357615255) (lf 88521357615255)) (node (lf 97926681115941660810297348) (lf 1135023662652096590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056395) (lf 124809065988156) (lf 2056395) (lf 2056395)) (node (lf 3424627) (lf 7674584212968361459744) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548899) (lf 3441023) (lf 7231979448788838760480) (lf 548899)) (node (lf 2214830097) (lf 774706004037566494) (lf 2214830097) (lf 2214830097)) (node (lf 5436416071) (lf 1135033558256894030) (lf 5436416071) (lf 5436416071)) (node (lf 7449927759) (lf 1022435875957178438) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476770955) (lf 963869285229969460) (lf 120958627577912) (lf 11476770955)) (node (lf 11611234467) (lf 810742497637990444) (lf 11611234467) (lf 11611234467)) (node (lf 14430150867) (lf 1135039055815114852) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 120955674787852) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 117656804687958) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 98964100202548) (lf 12550824099) (lf 12550824099)) (node (lf 119311374647448) (lf 1022435872601735188) (lf 119311374647448) (lf 119311374647448)) (node (lf 3227925) (lf 6789122476433113088020) (lf 3227925) (lf 3227925))) (node (node (lf 120407194820747) (lf 98964099989532) (lf 120407194820747) (lf 120407194820747)) (node (lf 68723570860077) (lf 126451891093558) (lf 68723570860077) (lf 68723570860077)) (node (lf 135805189808295) (lf 1022435873675477028) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293509) (lf 792716001816215574) (lf 3293509) (lf 3293509)))) (node (node (node (lf 106501) (lf 119855693643804) (lf 747687702123823140) (lf 106501)) (node (lf 55528894341157) (lf 837756397344473118) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335817) (lf 8486484175180238897236) (lf 14564335817) (lf 14564335817)) (node (lf 16175145169) (lf 6051171644292049518604) (lf 16175145169) (lf 16175145169))) (node (node (lf 774698310208405636) (lf 126452763508790) (lf 120960775290940) (lf 774698310208405636)) (node (lf 97318390243469) (lf 9297996777246626889772) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486623764) (lf 1022398488668962828) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2072827) (lf 7010438366023221690382) (lf 2072827) (lf 2072827))) (node (node (lf 84022336846697872777953286) (lf 126452897726564) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702322458773) (lf 981883682867068980) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353243) (lf 1022435872735952918) (lf 16980353243) (lf 16980353243)) (node (lf 3244321) (lf 8560027921910960783380) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 102262634922012) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564831) (lf 8043735281518988918842) (lf 1564831) (lf 1564831)) (node (lf 108807751456828358694338600) (lf 1022421580829409328) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211609) (lf 7969714100451206758426) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1630343) (lf 86870344712222) (lf 7969849213937586257956) (lf 1630343)) (node (lf 88859811120682653817520134) (lf 1144001175227056158) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027366541) (lf 1144030862041350228) (lf 14027366541) (lf 14027366541)) (node (lf 2023635) (lf 5903633720499123699724) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 1135009369739460666) (lf 8560262142076933308496) (lf 2214731789)) (node (lf 11476983951) (lf 94566053871660) (lf 11476983951) (lf 11476983951)) (node (lf 9003002017000365523092) (lf 1044959917515800588) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783935) (lf 7969714093854136991758) (lf 17114783935) (lf 17114783935))) (node (node (lf 2214797335) (lf 774706000279355420) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730988573316399126) (lf 954865381221548086) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8523571279) (lf 1022435873004388378) (lf 8523571279) (lf 8523571279)) (node (lf 3211569) (lf 1044916484390223892) (lf 3211569) (lf 3211569))) (node (node (lf 2214846479) (lf 1135023662652096540) (lf 2214846479) (lf 2214846479)) (node (lf 104465954111648) (lf 1135009369001066554) (lf 104465954111648) (lf 104465954111648)) (node (lf 614443) (lf 1022435875017654328) (lf 614443) (lf 614443)) (node (lf 3359079) (lf 990896381961420826) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1253509) (lf 1144001175697211422) (lf 855780690384879664) (lf 1253509)) (node (lf 7046897705) (lf 86869472477214) (lf 7046897705) (lf 7046897705)) (node (lf 5436465167) (lf 9298239994716249522262) (lf 5436465167) (lf 5436465167)) (node (lf 8389566517) (lf 990879888347234316) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 139647037456462) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 1080962874132054068) (lf 16174686381) (lf 16174686381)) (node (lf 972895731106496662) (lf 1022399588717477908) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3227913) (lf 8560145012202737745934) (lf 3227913) (lf 3227913))) (node (node (lf 12416458905) (lf 94563234840604) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665770) (lf 116554944118838) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892579) (lf 1130512368859136032) (lf 1892579) (lf 1892579)) (node (lf 3309881) (lf 6125039690877872898070) (lf 3309881) (lf 3309881))) (node (node (lf 105014166282391) (lf 8053882908) (lf 105014166282391) (lf 105014166282391)) (node (lf 954873085387358340) (lf 1035945568885194830) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7584194661) (lf 127558583386172) (lf 7584194661) (lf 7584194661)) (node (lf 3408249) (lf 7969741125347505913888) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335429) (lf 94566925828124) (lf 8560145022098342395936) (lf 1335429)) (node (lf 88521290481808) (lf 810734797969588254) (lf 88521290481808) (lf 88521290481808)) (node (lf 5973286981) (lf 1144046255204073550) (lf 5973286981) (lf 5973286981)) (node (lf 17114718439) (lf 1130522267685158992) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 1080962875541815348) (lf 990896383974686776) (lf 13624270987)) (node (lf 1532075) (lf 9297969755648862617644) (lf 1532075) (lf 1532075)) (node (lf 14698602707) (lf 1144052852273938532) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 8560145011103226118156) (lf 16577781975) (lf 16577781975))) (node (node (lf 83417800140907063963435012) (lf 117656670634070) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538930286629) (lf 8043735278220454035508) (lf 33538930286629) (lf 33538930286629)) (node (lf 1794139) (lf 1022405086409916438) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 7674566191972782178324) (lf 3162391) (lf 3162391))) (node (node (lf 837756402512576650) (lf 5234933788) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570810909) (lf 139646433427510) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870067985174806694) (lf 1022418281623388198) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227975) (lf 855766396733718550) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155205) (lf 131950455947292) (lf 7969786163542802956324) (lf 1155205)) (node (lf 88255274414894044227608580) (lf 8855274911780210950174) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1663051) (lf 9371927890719907987540) (lf 1663051) (lf 1663051)) (node (lf 8892402629997261095088) (lf 5682263784414951669772) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 81605370651179753903570950) (lf 138547525812278) (lf 7969876249829001691198) (lf 81605370651179753903570950)) (node (lf 8707655931444491223180) (lf 1135001672419491884) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311307530437) (lf 1022407284762116108) (lf 119311307530437) (lf 119311307530437)) (node (lf 2072701) (lf 5903651735997144842254) (lf 2072701) (lf 2072701))) (node (node (lf 84023517546408279781031942) (lf 1135039056419192944) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002839869819446395028) (lf 98964100382772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 745551) (lf 1022405086678351898) (lf 745551) (lf 745551)) (node (lf 3227941) (lf 7674638249566820237332) (lf 3227941) (lf 3227941))) (node (node (lf 10478020867438799962132) (lf 117653516173340) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 17114325179) (lf 8043744288718243676218) (lf 17114325179) (lf 17114325179)) (node (lf 131957033582760) (lf 1130517867491098672) (lf 131957033582760) (lf 131957033582760)) (node (lf 3440987) (lf 990883187821690906) (lf 3440987) (lf 3440987)))) (node (node (node (lf 204817) (lf 963857190736281630) (lf 7674638259462424887334) (lf 204817)) (node (lf 15503515811) (lf 954849990474891294) (lf 15503515811) (lf 15503515811)) (node (lf 15906611397) (lf 981902374564741206) (lf 15906611397) (lf 15906611397)) (node (lf 2056371) (lf 5903651734897633214476) (lf 2056371) (lf 2056371))) (node (node (lf 5436088337) (lf 117656804573262) (lf 5436088337) (lf 5436088337)) (node (lf 16040583311) (lf 1035922480349102124) (lf 16040583311) (lf 16040583311)) (node (lf 5973401671) (lf 1022405085873045518) (lf 5973401671) (lf 5973401671)) (node (lf 2089201) (lf 747675607495917582) (lf 2089201) (lf 2089201))) (node (node (lf 3825410069) (lf 86866653331484) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136309) (lf 1144016568389681206) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523538463) (lf 1022407286104293408) (lf 8523538463) (lf 8523538463)) (node (lf 3375413) (lf 990906277163565076) (lf 3375413) (lf 3375413))) (node (node (lf 2080595991) (lf 1035945568885194780) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 1135009369001230394) (lf 13356277955) (lf 13356277955)) (node (lf 1941707) (lf 124807320944700) (lf 1941707) (lf 1941707)) (node (lf 3285391) (lf 8560181047596826542106) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1384593) (lf 94566925910060) (lf 972874282441343024) (lf 1384593)) (node (lf 15637749927) (lf 9371981904228622581790) (lf 15637749927) (lf 15637749927)) (node (lf 5436465169) (lf 9372081014206750490710) (lf 5436465169) (lf 5436465169)) (node (lf 16980549813) (lf 7969732107153134878732) (lf 16980549813) (lf 16980549813))) (node (node (lf 5570207763) (lf 981901273039798279) (lf 5570207763) (lf 5570207763)) (node (lf 11879686313) (lf 7896044232040197341236) (lf 11879686313) (lf 11879686313)) (node (lf 1108003719927611542) (lf 1022407285298987028) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178765) (lf 6789077440436839301140) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 1035922479140667420) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 117655797940278) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 107598678076773038304280644) (lf 1130522264463933472) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506491) (lf 7010483406417541988374) (lf 3506491) (lf 3506491))) (node (node (lf 105014032031887) (lf 126451891093532) (lf 105014032031887) (lf 105014032031887)) (node (lf 98530627489893313900199942) (lf 1144031961552699470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693613) (lf 124809335259198) (lf 7315693613) (lf 7315693613)) (node (lf 3187075) (lf 7674638256163890004000) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155655) (lf 3441021) (lf 855771894291857440) (lf 155655)) (node (lf 855771900802187406) (lf 1144046255204073500) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 127008023044291) (lf 1144034160575987790) (lf 127008023044291) (lf 127008023044291)) (node (lf 16980484269) (lf 1130517868833275972) (lf 16980484269) (lf 16980484269))) (node (node (lf 7379454317793767374980) (lf 1135001672419213317) (lf 8560145030894435418160) (lf 7379454317793767374980)) (node (lf 15637815465) (lf 9372080983420424912926) (lf 15637815465) (lf 15637815465)) (node (lf 16174948497) (lf 9372026973210245202010) (lf 16174948497) (lf 16174948497)) (node (lf 8121147495) (lf 828739301277106188) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 1135023663256404052) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 9297996781644673400884) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 124804502355988) (lf 8120901717) (lf 8120901717)) (node (lf 3162383) (lf 5903651739295679725588) (lf 3162383) (lf 3162383))) (node (node (lf 50031738724379) (lf 98959670804508) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998013082) (lf 1135026961187029046) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 108203214782563847118798918) (lf 1022413883442593828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162431) (lf 8560009908611962896406) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1204363) (lf 9060139036) (lf 8560181050895361425440) (lf 1204363)) (node (lf 11476983971) (lf 9297969747952281223198) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 963886875201421396) (lf 13490512069) (lf 13490512069)) (node (lf 13577312605488510992464) (lf 120960775381080) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 24740957921293) (lf 1144013269854748679) (lf 972881979022753852) (lf 24740957921293)) (node (lf 33538393350181) (lf 1135001672419295276) (lf 33538393350181) (lf 33538393350181)) (node (lf 1744981) (lf 9372081023002843512934) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164280) (lf 5903624714399380570126) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 117110136316053) (lf 1144031962157006934) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337364) (lf 8486466143189543338036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1126020867820241098) (lf 1022418280549646358) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3326231) (lf 6789140490831622602772) (lf 3326231) (lf 3326231))) (node (node (lf 8043618172539877081226) (lf 138546787041308) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823216705591) (lf 102261292908602) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273498665) (lf 1130517866820010022) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244369) (lf 7674701301061115166742) (lf 3244369) (lf 3244369)))) (node (node (node (lf 122887) (lf 139647037456412) (lf 7969822192339821985828) (lf 122887)) (node (lf 810740302977712260) (lf 963857187447881758) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14698504331) (lf 1144030862041186388) (lf 14698504331) (lf 14698504331)) (node (lf 2023669) (lf 666609714691473420) (lf 2023669) (lf 2023669))) (node (node (lf 10671480971) (lf 102263641718842) (lf 1044956072580546622) (lf 10671480971)) (node (lf 11879669903) (lf 8043744281021662281772) (lf 11879669903) (lf 11879669903)) (node (lf 134704738771141) (lf 137998105018380) (lf 134704738771141) (lf 134704738771141)) (node (lf 14020088513050675347516) (lf 8559982882616152113166) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 711652314142883974) (lf 138547391594616) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339772796951) (lf 9298194940028278063156) (lf 31339772796951) (lf 31339772796951)) (node (lf 712735) (lf 1022418280818081818) (lf 712735) (lf 712735)) (node (lf 3211559) (lf 7969822183543728963604) (lf 3211559) (lf 3211559))) (node (node (lf 18144022454287) (lf 8053702684) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564857) (lf 9371909862027747311674) (lf 1564857) (lf 1564857)) (node (lf 909421) (lf 101161714024504) (lf 909421) (lf 909421)) (node (lf 3539297) (lf 7010591495007622332442) (lf 3539297) (lf 3539297)))) (node (node (node (lf 598057) (lf 1035914784774340638) (lf 855775192826740774) (lf 598057)) (node (lf 3825541159) (lf 963857189729648670) (lf 3825541159) (lf 3825541159)) (node (lf 990906280788394124) (lf 117655798054998) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 2007157) (lf 6493974566855176880140) (lf 2007157) (lf 2007157))) (node (node (lf 14026940559) (lf 131950321729614) (lf 14026940559) (lf 14026940559)) (node (lf 1071961176731336846) (lf 1135001672419835948) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 119311441748119) (lf 124804099702798) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227907) (lf 855761998687207438) (lf 3227907) (lf 3227907))) (node (node (lf 10268893333) (lf 1080950779503951900) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289750265880) (lf 126450682937398) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 5973352481) (lf 124805307662368) (lf 5973352481) (lf 5973352481)) (node (lf 3408183) (lf 6493947550754970746902) (lf 3408183) (lf 3408183))) (node (node (lf 2080563215) (lf 119853479051292) (lf 2080563215) (lf 2080563215)) (node (lf 55531042054213) (lf 1035944469373550670) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958059) (lf 124808529051708) (lf 1958059) (lf 1958059)) (node (lf 3482023) (lf 6789140497428692369440) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286731) (lf 3359103) (lf 972865486348320800) (lf 286731)) (node (lf 2214846493) (lf 6641602572536254922782) (lf 2214846493) (lf 2214846493)) (node (lf 1035945575462789254) (lf 139646433263694) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8523751535) (lf 1044959921273897028) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812062219) (lf 837768495663366196) (lf 855785088431390776) (lf 1812062219)) (node (lf 3959791659) (lf 7822230229749414133804) (lf 3959791659) (lf 3959791659)) (node (lf 6107603027) (lf 126451891093604) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 882782497342455820) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 981902375437156438) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 98962758025268) (lf 12550840499) (lf 12550840499)) (node (lf 119311441764505) (lf 1022425976996937748) (lf 119311441764505) (lf 119311441764505)) (node (lf 3326223) (lf 6051252713483388846100) (lf 3326223) (lf 3326223))) (node (node (lf 102815008776339) (lf 98962757812252) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064504349) (lf 8053882934) (lf 33539064504349) (lf 33539064504349)) (node (lf 135805324288167) (lf 1022424878559035428) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195205) (lf 747680005542428694) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 116557158711324) (lf 990910676015448096) (lf 1597587)) (node (lf 1351717) (lf 1080950779504148510) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 9298122900026426048596) (lf 14027399365) (lf 14027399365)) (node (lf 16175194321) (lf 5460875833932270125068) (lf 16175194321) (lf 16175194321))) (node (node (lf 9887652997286160605188) (lf 116557158711350) (lf 972891874627551292) (lf 9887652997286160605188)) (node (lf 90673421238059478307651620) (lf 837764095402262572) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933972254741) (lf 124805308178464) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040507) (lf 5903633721598635327502) (lf 1040507) (lf 1040507))) (node (node (lf 954862087250813060) (lf 1135026961791287386) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973625493) (lf 9371909858729212428340) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126020317460381850) (lf 1022425977131155478) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522845) (lf 7674584206371291693076) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 963872580610506780) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564859) (lf 1135009369000886330) (lf 1564859) (lf 1564859)) (node (lf 66527500738633) (lf 1022418282294476848) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424597) (lf 720660606801412122) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1171591) (lf 86870478733342) (lf 972867685371576356) (lf 1171591)) (node (lf 56628540153895) (lf 1080950779504345118) (lf 56628540153895) (lf 56628540153895)) (node (lf 13624713357) (lf 1080980466855444564) (lf 13624713357) (lf 13624713357)) (node (lf 2007219) (lf 990873291277369356) (lf 2007219) (lf 2007219))) (node (node (lf 2214731791) (lf 1080966174076698682) (lf 8560262135479863541828) (lf 2214731791)) (node (lf 16040583345) (lf 9371927868729675431980) (lf 16040583345) (lf 16040583345)) (node (lf 8117540287063797563540) (lf 1022431474018287628) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2089087) (lf 7010483402019495477262) (lf 2089087) (lf 2089087))) (node (node (lf 963857191810515078) (lf 1144052852743716988) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638307581975) (lf 1144013269855305780) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107619407) (lf 1022425977399590938) (lf 6107619407) (lf 6107619407)) (node (lf 3457325) (lf 936830091722719252) (lf 3457325) (lf 3457325))) (node (node (lf 34636831121431) (lf 981901273039798300) (lf 34636831121431) (lf 34636831121431)) (node (lf 1515697) (lf 9371927876426256826426) (lf 1515697) (lf 1515697)) (node (lf 909355) (lf 1022425979412856888) (lf 909355) (lf 909355)) (node (lf 3457381) (lf 972862187813437466) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1384583) (lf 86870479274014) (lf 8560226090190170095654) (lf 1384583)) (node (lf 7046766629) (lf 8855419026968287068190) (lf 7046766629) (lf 7046766629)) (node (lf 1062970472298741900) (lf 1035945570093285462) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 8121131061) (lf 7231844329804901122060) (lf 8121131061) (lf 8121131061))) (node (node (lf 14027071633) (lf 138547391594574) (lf 14027071633) (lf 14027071633)) (node (lf 1369155862660448272) (lf 98961281433652) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 118211661586583) (lf 1022435872199081998) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 7674701296663068655630) (lf 3383707) (lf 3383707))) (node (node (lf 10805780629) (lf 810742494416699420) (lf 10805780629) (lf 10805780629)) (node (lf 101716906541208) (lf 139646433083446) (lf 101716906541208) (lf 101716906541208)) (node (lf 843875) (lf 1022424878290599968) (lf 843875) (lf 843875)) (node (lf 3211577) (lf 990876590483390486) (lf 3211577) (lf 3211577))) (node (node (lf 88521357615247) (lf 1144034160575987740) (lf 88521357615247) (lf 88521357615247)) (node (lf 11953940565910847266820) (lf 1144030862041055310) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 2056363) (lf 138003205521468) (lf 2056363) (lf 2056363)) (node (lf 3506547) (lf 8560027928508030550048) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 7674701306558673305632) (lf 77978150488493595035746308)) (node (lf 10625473221738958618640) (lf 8486276979910565527582) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5973286983) (lf 1144040757645852750) (lf 5973286983) (lf 5973286983)) (node (lf 8523735119) (lf 124809335324742) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624254603) (lf 981883683739484212) (lf 1044936275599523896) (lf 13624254603)) (node (lf 12550774955) (lf 8486313016404165951532) (lf 12550774955) (lf 12550774955)) (node (lf 14698586323) (lf 1144046255204073572) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 1044912086343712780) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190509587) (lf 1035945571099918422) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550824083) (lf 1135006070466002996) (lf 12550824083) (lf 12550824083)) (node (lf 977398781112287384) (lf 124809334915092) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3277077) (lf 720657308266528788) (lf 3277077) (lf 3277077))) (node (node (lf 120409073901723) (lf 1135006070465789980) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860061) (lf 1144040757645852726) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076870068535266394310) (lf 124809335046180) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342661) (lf 7674638250666331865110) (lf 3342661) (lf 3342661)))) (node (node (node (lf 172037) (lf 119855827861532) (lf 8560036937906308562980) (lf 172037)) (node (lf 88253503491431971867082756) (lf 7822257243650597011486) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638077641) (lf 8855419056655101018196) (lf 15638077641) (lf 15638077641)) (node (lf 16175145137) (lf 6493893502061884063756) (lf 16175145137) (lf 16175145137))) (node (node (lf 1171471) (lf 131950321729590) (lf 1044953867785797692) (lf 1171471)) (node (lf 130303739076749) (lf 9371783753541599313964) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308434414017740820) (lf 1022399588180606988) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089211) (lf 7969669057857863204878) (lf 2089211) (lf 2089211))) (node (node (lf 84023517438318590189256710) (lf 8926462052) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 828761849185206420) (lf 9371927873127721943092) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16980353237) (lf 124809334931478) (lf 16980353237) (lf 16980353237)) (node (lf 3277089) (lf 747678906030800916) (lf 3277089) (lf 3277089))) (node (node (lf 33537319477269) (lf 1135009369000722460) (lf 33537319477269) (lf 33537319477269)) (node (lf 2089151) (lf 954865382295502906) (lf 2089151) (lf 2089151)) (node (lf 132506789404873) (lf 1022424879364341808) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342681) (lf 990879889286758426) (lf 3342681) (lf 3342681)))) (node (node (node (lf 57349) (lf 86866653331463) (lf 8560145024297365651492) (lf 57349)) (node (lf 10847144912192706764806) (lf 7896161313535881281566) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 15906611409) (lf 9372081013107238862932) (lf 15906611409) (lf 15906611409)) (node (lf 2023603) (lf 675616913946230796) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 1144016568860000314) (lf 1044956073788506192) (lf 3288473613)) (node (lf 12819193999) (lf 1135001672419672108) (lf 12819193999) (lf 12819193999)) (node (lf 9003002018649834291348) (lf 1022398488803180558) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114718399) (lf 990879888481452046) (lf 17114718399) (lf 17114718399))) (node (node (lf 3825410071) (lf 810734797835190300) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 963872580610506806) (lf 1515577) (lf 1515577)) (node (lf 6107553823) (lf 124809334964250) (lf 6107553823) (lf 6107553823)) (node (lf 3244337) (lf 7674701299961603538964) (lf 3244337) (lf 3244337))) (node (node (lf 4228128799) (lf 1144030862041055260) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 1144016568390025274) (lf 4765294659) (lf 4765294659)) (node (lf 1958125) (lf 124809335210040) (lf 1958125) (lf 1958125)) (node (lf 3424615) (lf 8560145018799807512602) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1384581) (lf 1144001175831429150) (lf 882802288551755824) (lf 1384581)) (node (lf 11342766245) (lf 1134993975838277662) (lf 11342766245) (lf 11342766245)) (node (lf 5302181903) (lf 9372026971011221946454) (lf 5302181903) (lf 5302181903)) (node (lf 7852564533) (lf 8560009903114404757516) (lf 7852564533) (lf 7852564533))) (node (node (lf 1543675923) (lf 963886877416013908) (lf 1543675923) (lf 1543675923)) (node (lf 1450153) (lf 98964100005940) (lf 1450153) (lf 1450153)) (node (lf 1108004270019068054) (lf 1022401787740766228) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3260681) (lf 990900779202691086) (lf 3260681) (lf 3260681))) (node (node (lf 14563942553) (lf 954857684640038940) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550665754) (lf 1144030862041055286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1859779) (lf 1022431475360464928) (lf 1859779) (lf 1859779)) (node (lf 3359035) (lf 6493974572352735019030) (lf 3359035) (lf 3359035))) (node (node (lf 105014166282383) (lf 138546787418140) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630279) (lf 1080981565829988430) (lf 1630279) (lf 1630279)) (node (lf 8389533805) (lf 1022424880303865918) (lf 8389533805) (lf 8389533805)) (node (lf 3424633) (lf 8560036935707285307424) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597573) (lf 94567060045852) (lf 7674728328156437577760) (lf 1597573)) (node (lf 2617548835) (lf 6862999530218191224862) (lf 2617548835) (lf 2617548835)) (node (lf 7047028805) (lf 138546787582030) (lf 7047028805) (lf 7047028805)) (node (lf 1958119) (lf 124809335406672) (lf 1958119) (lf 1958119))) (node (node (lf 11476885643) (lf 98964972961844) (lf 990906279579484216) (lf 11476885643)) (node (lf 1400971) (lf 9371756731943835041836) (lf 1400971) (lf 1400971)) (node (lf 14430134467) (lf 9298240003512342544486) (lf 14430134467) (lf 14430134467)) (node (lf 139654554501334) (lf 990906276626694156) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 83418980732527781374738436) (lf 117656804851798) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538930286613) (lf 954862083760619572) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696388194831515674) (lf 1130491477466808342) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211543) (lf 7969714097152671875092) (lf 3211543) (lf 3211543))) (node (node (lf 981871590588432522) (lf 116553870131228) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 68723570745373) (lf 1144052852273938486) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908841) (lf 124805710315558) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 936831191234347030) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1220741) (lf 8926461980) (lf 8560081973902582349860) (lf 1220741)) (node (lf 99517413499043) (lf 837756400163045406) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663171) (lf 1035944469373681748) (lf 1663171) (lf 1663171)) (node (lf 958547) (lf 5903624713299868942348) (lf 958547) (lf 958547))) (node (node (lf 9961593089371192508422) (lf 139646903238710) (lf 7969930293024530235454) (lf 9961593089371192508422)) (node (lf 1062946280693907596) (lf 1144008871808450604) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530389) (lf 1022408384273760268) (lf 119311307530389) (lf 119311307530389)) (node (lf 1711436586065756268) (lf 6493947546356924235790) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 87421443301523) (lf 1144046255204073477) (lf 87421443301523) (lf 87421443301523)) (node (lf 1098977826827436180) (lf 1135006070466183220) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1040475) (lf 1130491477735243802) (lf 1040475) (lf 1040475)) (node (lf 3260709) (lf 990888684977258516) (lf 3260709) (lf 3260709))) (node (node (lf 10478020867438799962124) (lf 119852807864348) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 140200551866527) (lf 8486466146488078221370) (lf 140200551866527) (lf 140200551866527)) (node (lf 1080992019110232232) (lf 1022435874480783408) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3318163) (lf 792718200839471130) (lf 3318163) (lf 3318163)))) (node (node (node (lf 335889) (lf 981871589111578654) (lf 8560081975002093977638) (lf 335889)) (node (lf 1035920284480454790) (lf 9371900839435329765406) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14832672909) (lf 9298140915524447191126) (lf 14832672909) (lf 14832672909)) (node (lf 1859795) (lf 693631312455745548) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 119855693643854) (lf 5436219409) (lf 5436219409)) (node (lf 855780697633505422) (lf 9298194935630231552044) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 5973401623) (lf 1022407284896333838) (lf 5973401623) (lf 5973401623)) (node (lf 2072817) (lf 7674593210272011567118) (lf 2072817) (lf 2072817))) (node (node (lf 5972893717) (lf 963857187447488540) (lf 5972893717) (lf 5972893717)) (node (lf 66524279136297) (lf 116553870327862) (lf 66524279136297) (lf 66524279136297)) (node (lf 8523472927) (lf 1022408385615937568) (lf 8523472927) (lf 8523472927)) (node (lf 3391797) (lf 990910675210141716) (lf 3391797) (lf 3391797))) (node (node (lf 34636696870927) (lf 1080981565829988380) (lf 34636696870927) (lf 34636696870927)) (node (lf 13624729795) (lf 1144016568390189114) (lf 13624729795) (lf 13624729795)) (node (lf 1941675) (lf 124807723647036) (lf 1941675) (lf 1941675)) (node (lf 3375473) (lf 990906277566218266) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1646737) (lf 837764097616855084) (lf 120958090706992) (lf 1646737)) (node (lf 11879653541) (lf 1080950780041494558) (lf 11879653541) (lf 11879653541)) (node (lf 7583965257) (lf 1035947767908565082) (lf 7583965257) (lf 7583965257)) (node (lf 16443416757) (lf 747674507984289804) (lf 16443416757) (lf 16443416757))) (node (node (lf 1812127763) (lf 116557158842452) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 8043618184630142189620) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 1022408384810631188) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 675621311992741908) (lf 3195149) (lf 3195149))) (node (node (lf 32437673631771) (lf 1080958476085461020) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276699) (lf 1135024762163740726) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280612) (lf 124809335013408) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522875) (lf 7231844335302459260950) (lf 3522875) (lf 3522875))) (node (node (lf 105014031999119) (lf 1135033558256893980) (lf 105014031999119) (lf 105014031999119)) (node (lf 98531217785703672605851654) (lf 119853479051342) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389500973) (lf 138003474792510) (lf 8389500973) (lf 8389500973)) (node (lf 3219847) (lf 7969786161343779700768) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p32858 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa24884425f80a6097a206c0550819102e02a840a88130154204440f80aa103a36cc6b70db1091602082448a571ae4295438b8d760e2a297c6b90a5d149e35c85268a5b1ae429645bd8d7216f2116c57904590f8e2bb83e2825b00fc096412b807e04aa094c03f025116762ba859c829301440a4414b80a2052a0a7c051029d0536028814c8193013c064414780a2051a8eec03f025d166e2ba859a8b3315d42cc45978aea165a121c0410485092e020824a848f01041234249808209221fac04307e90e0e35d8382870b1aec1c243878d760e1a1c4c6bb071143ae35690ea8d9b1ad436651d1809e47428e5c6ad2395437635c90dca36f180c8db517f8d7245fa371c6e3002d027604e85f287c310342bb83e10cc9476e332811323a947662f582a3054219948ebc49f094200ca8eac5eb0bd2028c8ad51d3a0b641c41a68f94a3a3039c8e7c09d01914736027805305c5472e35886b31799472602a84f4a38f15b42b78c90a38b15242a28bfaa387125426951c18a9214fc602501b9d363d640da901aa37f10ac21883e2a37b06a40da8e64a3773edc7c281d91dad200e0108023033d1b1e35686c68f8315a43e08802a08319c42fd86c18d5a1b0281ad0411f160d3481a474f8fce1d3a361c6ad0d85428e855857b214546e63bb8e6b035e3eba3bbc1a9036a397a363c6c70eed1f3e18c86648ec71f3c3f38762a36f00f402091b585ea0a4c15e51b3846a362a8d8c2631b5946868d08068a35f0b1c166838aa35b01a48d080aea35718642cc51a98fce1f3a8d3c6130b0d1bd63f886f500d11e9e3d380688f9b1f343fc88068e3b1ff438e47eb900a1fac32251a58f6a1c4e3ff8712a3472a7c1c88ab6a3431bfc379519f81ee04da8cdc6b72336467629d853d0a7e2ff28cdc6b90d6e46668cb8c610a86301a8cbc5450a922fc28cac16d028d1da63fc87688fdb1fe43f686448ebf20143af47078ffa1c1a3d2c7a50dff1ffc37f519381de021a495c92b1252021a8c8c5510aaa2fca3d3c6f50fe21e9a8c7c04f05d11cf63f8873c860b039c04341a382f2021a0d0c1a3004e0682181c3050606021a8c1c2f509af186c17244cf899e193426b45298d7214ac29485e52305463618b831522c50a461478291046d1ece3fc87b28eff1e2c3bf518b85e60b828c4c2f305c91f663f387d8a2a31acc1d39150a30f1acc18683a506e92bde57b8b04a30b43e440051838caa1b623e0c8050f81162e2b7858aa3030394064517f8bd2197c296517d87f6161a8bdc64f062a13341f88032a2f310cc04350dd8882125c298852ca1b71aec86d838921ba0c5418b91668e531ff439447378e6e1bde37b8068a1b71aec2f882a10546436a3b8c7f10ee11dd63df8774a2ef16442e051758c360b828b2c6bb0cc60c5418b91650a5d1bae3758802a2e71aec14e83af070d45c614e85f2a2df1aec14e83bd0c420e0c32b86d88f7320443dc419b8d760a8c0cd8388a1df01fc041821c8f871aec87746ed8dda1f0a8a1c06922860da28b6c109029d145633d84d08a2314440418514a2d7126424d8032a2b31aec1df86d8a2931aec8ac44fb8d76452227ac4fb0caa13d235fc6af0d7e203c368c6af0d1a184c3685169850e17023ddc8050f75459e2239165888a00ca8b1c443087e00ca8b0c02f033d457e30382baa2bb16842c4515b8aee15e4019515987620e2a8abc803100a1f823efd0e10fbd45563049122a2a71abc3685149832e439257bc3a715ed203e8a4880e8faf1fe43eb458b87f6162a8a8c30d06e9453e2fb914d8d5a1afa2dec4970b79452e24e84fca293204440051478c3e097a8a2c61f0f31450e3b986f78fba1bda8a0c3dd08150d0602082770442091a19bc3370c9e0d0289fc7130ffe1cca89ec49d0a5144ee06a8216a273041c0828664a26f0c3c1c140b58c3602d43009135812e0a7c2f951338cae198c2795025a266409420a9028a267105c2109022a26300fc0b88086a227164421691128b2715d42c985f2a25f0884122512d866e0a0c2e0512b867619fc1fa512980aa44a2893d1272042106c816512987be1022893c423083e407a892c427085211927fcc27304de3fe415a8fe6a2471aec14b85f29fcb09941358fe4a24344847fb82631fdd4486134826f1fc9444e0299112a23f014c13d8086a23b040c094511b84e20d8a88cc10302e204a288bc2930c12445622085f2a227097c018840ca22310a4244510f80aa10b4043510d8aea1adc34c8664a217441c30482baa21310dc31a85c2a20f00f405a473b8ffe1cea3ccc2770f3144161e283cd20e91e66029822104bd0076029827b04be0074043400180220014000806907fa1bc4377c7fd0f311b1e37788010d8d440e21b8086a203440436388010dde1ddc3f483750ba61912880c5c90b9619141ba87ed0ff21dea87fc3b121e943f60c88195006543ee24e86b90a5e111420550f990221dda873d0e7194143de357830d0d220df487486d0a1b3436429750f58d760a5c1c350f38c0e0afa2c0c56d0cee17f42c050f1861e0cfa877c385070e193c2ef86cca1db1ae4220852ca1d719d42ff839b0d8143a64098779900a1de22c0c2350b01439e2a48c10a1cb127429750e3861a0dea870c811101d437e33d86cca1bb14b43318388a1b714b486cc4a3094a00ca2dec5330a4d16ee2dd80850b79) (ReplayFast.packedGroup 6 0x146297bc135002609428cfc441233d4bd62eb85e508d54bce304925ca5e31e2438d52ef82ee1462976c71d0fb54bae042807d09114ba60849194a5cf106437a52e58bba17c415d52e386d60f52970c60725bf19f4366445b8896116c2f944c782be03dc270813886cb017402f86a306c912f625e84c70cc94b76189836ea5b7043c33252d9805e102296bc0f7023d4b561128246a5a713ac28c4335850600b489c8335048d1c16032806100ce08dc3a087190e0a4b4608e800d01514b260328061001e004c96452cf89d6052a966c58d0b814b2e081812aa59302a4938811ea58f03e40d7811ea58b027c0cf52c3823a49e409b52c187ba0fd295fc63509114af604580bea577131409552b989124ade03d85188e5703fc0c681370e421caa95ac4c707e94ace04880e1019143a68a990e906e94ac613f8246a55f0a0412252ad839a055494b80ff0e161c8409b52ab843e0954954c5830b8145e60219178a54f127427b52a58f5e1a9a951c50118854a868578565201d4a7e33f916b09a54a762e39152a5371be43f952998ac237a294bc08f01794226210841b21114a5670a8da90b0a38aa949c7410de54a468f886c2a51f475c27b528d8cae198c27b528b822600ca7fcc4271ff14a2610f8236a50f0ad412252859a320c8c6cc52838d9219ec1fa8464a503010c01e8468a4ff05cc8ee527d8a02046c24684b4a4f705a40a652798e261c7a93bc1d91d9d49d608d8326a4e719a436152718e061c5a8ecd1d907051e963d280aca4df04240a4526d8cfe1992935c22f0afd49a621c85c4a4cf046c5035265846a19dc2bf52638d0e1fb2930c293057d497e14982e4a4bb0a4c2f9525b846a0c9292cc5fb0bfe2b4a92bc621077a1b6292ac30f23b244da929c69d0cc949460488032a42f188490b524f8bfe4532926c3af247d492e0b38146a4930c3c1c452478d3a1662922c56f0d2a1fb2921c30f070949061518386a47f0a7489b523d873a19d4361523b851e0e548c347818f021c5408e52398df2200239bc737042d48de37a870aa46b0214040851aa46717c415f5231861a0dda917c16d029948b60748468a45701f4040821ca453125426852278cfe0cea912c3c90705488e1f884cca44305fc1bb521f861e0cea90ec69b0db1486e1e486d8a43305a40a35217876e1b6290ac7130de128be517854b16d1484e03d851aa4230a5c1c1520f861e19923d3c7a7090548362fd86712299025604a9106a41708fc15d5209875e40c2903c813240b1bac8a6480f901e1b02901c61f0b2d48061ee8408a3ff1b048c28376a3fb187434c842b0872165a8fdc61d0d3216742cb827d0b8947e61f4878900d11fbe3f791f78d4a47d63d487f2a3e70d5c19c51f18dd61fd28f7c10923db05ac0a351eb82f2146a8f4c66b0b461a9a8f3c2e505ce0a6c12f475b8eb61bca818c29d07053fd67fa85852061479637991e38eb60bba8f0c5ff0d8146d609c91af8e3a1ba28d6c0992301469e04c80c885f304240ce42f785f20bdc043519f8a6245f624b8526a2f703bc10e512f8a6e0fd217fc2ff05fa021a895c109028d440633685070d4943ee379875b05e143de24e8526a1c7141435250d9850e170a7fcc3dd0819204628186a4900b0c5c8bd47ff806a46b23fec04322551fe63569100816b00f405a47f78d7243623f8c041225d1fbe349917c8fd309d47fc47e780aa43ea3f2c3a721ed1f7635d91ae8eef06dc3bb47db8092467a3eac56f234d1f2e30191b4852300e4148412f807a04ba1bcc6b306f115f62b6857c823b00dc08e45878ade161a11cc039047108ee01c823a846f00e411b43eb80760faa1f4c03b07d10fb601d83ec815b00d405640a9806a02a2055c035015502be01a80ae8273012409c4137809204da09ec049027904ee024813a826b012409a4121806e048205dc047017502fe02380be817b011c05e40c3808e030a060c0470181094e025825284ab012c12a425180960942091c03702450fbe01d83ee847b00e411e42578096095a08fc037023d1f1635990e287ff01341ff4401809a10021fec04d07f9100e02684028b1315bc2c447bf900a1f2a37cc8110df11ea640887d48f271f743c9474b8fba1d2a39fc7dd0e7d1c0e3ee87028eb31f743ac470d8fba1c323cfc7dd0f511e763ee879e8dcf1fc437347918fe21e423a4c7f10e911c863f887208e2b1fc438a478b8fe21e723b2c78b0ec91d463c587508e5f1e2c39747b18f8a1ec2396c7c50e591ede3f387e48f5f1fe43fb47618ff21d823cbc7f90f5d1e263c487968f571e243db47a38f121e8a3c7c7bf0fb51e163df87848eb71efc3ad474d8f7e1d323a0c7bf0e811b963ff86e48f0f1ffc3c744938ffa124a371c7fd0dc51d163fe87868df71ff43a246458fde191237cc7e90c89124e3d5849280d31bec03446f38df201a2378c6f300d11ba63788068802f1ba400b46e78dce005a372c6e5002d4576306856f22b90dd6359837486fb1acc1be43778d660dda1bdc6b306f51b1635686c48a3f1ac428f457f8ada15fa8e7c04f239d46fe2bb91bea32b01448ca5181809e46028d5c5752355460e1499182a28f014c8a350df8d6a437a8a0c0552281457e14b915ea2db01448b650e58d72439289ec6b9227944de35d9136a3bf09dc8975119807e4462889c27d2225447601f911ca213)) (q (ReplayFast.packedGroup 6 0x2e641e98d649733181c32586cd0f0a312ca0b85eb0cc215e4a0c82c1173209fca0dc33b048d2e662bb84cb282a0fd421986df07a62e646bd86a31b055066303864b0d9a117c62554178bd6117c15f4c4b8c0e312c1e983cb26d619842f5860705761e14325941706760d049e654178c0e17ac15d85750af2504412f93cd8bd617841704c4b8aea1b7c2dd87850af235946bd8d6f1b061a8c9f493eb18964f3467c9411282a097c5cc541582ce040409553eb8c0e4daa5cccd5f0aea16ec6c18d651a3a0d345c78b950b422e625a5c5750d464faa5a2cb4b1689504ea098d07063a33f2a09c31f0642362a9f4cd671aca19843258d5d06720c749f45411810209048ee540f9bce159c6f647858f0a50362ba940b8dbe16ea9f0c57527c22652a04c26f04d23612949d2930479501601d80391b1d500e211841f1c094ffe9ff81b7035a33da9ffcd07035235223c2c3d10dbe1e129fec0d501ba333a9dec6f50de21c04968c71325a11e1630385eb0f0a0f3c15d4c27984e30b23c2c6070c961b343c2845927794fee01b803b1a194ef62f583cf057d1e161e78784a1cf24ec66281b51a0d24ee0db94028f0b4f94197831b05024ef42ba8579054a097c2ba86bd0f0a360c6bb8d731abe35842c286250db6439a3c2cd9b0aea4ffc9fe804b0f0a343c68c8d010b0a10544fd86251276084c9ec47858096037401b815b0f0a27ec21181b7280236c23c2c15b006e037470c93fb082a1e1437953bd8c0e192c36693bd2809501e19793e4a7af388c2b38e2aa77b01542f585750aee10a4206845905820afc020828101e24ef49eb8086a7fb367c6d693fd19fd50162ba8577081610ac9fc5403837232d23f1c7e30c51345668a93ff0ace37b49fe8e2aa803189487d4d9b9b3637141328dac9b3709cc1348d9aa7f74fec6fa53ff9bce388c68893fd836e27ea9fdc1b707414fe670d8d7b0ac235da70dc5650ac6386a68acd150ace34429fbc17927eb10ac28d53f39ade06a46a653f19a1e138467a47df8bea1f7a4fdc57513f54fbe0b791dc989715d46278c43988616846254a03820604b24fdca0313f64fb62d485ad13e14fae5a28b3d169716845a54b438b462d0a9f4c57b16794e9e0b393a6a7cf1c1c05d53e58af24ee29f1cdd70d4638a29f0c9910b46263a9efc57b1add4f760aa8136a7b701340248d2ea7b3036c87d53d782d64f52613c5751852168c61353d58ca6197c2ba8577081613e24fdc57513f6168c4f953d38aea15e412f53d19c3e159c71453cf8af20a0c12353cd9ade12bc6bd48258aee13041fa48219042209404353cb869a34729d9c03f27654f260a990faa78f366468c83211bb5280e2ba89fd93ea280c2d089fca57310d495c53c582e247729e1c0690f120fba9e0ccd3036a345a3adc75b05d94ef60bc8087050a4ef29dfc34105c14ef614082bca77706540c8915aa7730a0412353b782b609a498753b59aca35741908cf8a767040c049915aa763131493f53af81e212229d6c60f0d0a454a5dec545177945de2169176a7571bcc3ba911aa753175c2ef82e4a59f05b496753a7820204a29d2c16d09d610ac28b517784fa45da277c4ef09e219929d1c71302394e8613d825ea73f04040b3814a84430884121539d81d6441a9cdc31505420e0a9ccc16f02513eee7dd8e79035e3ca29cbc60905814e560b9911ca68f19ac9a3522d81de48b29c9c601090e03a423553918c760f529c7c051009e082a9c6c19722ca065c9c5838aa2cb198c8b2538b8be20a8415187f6a7131a448a953878502092a8f9c5a323e54e162ba869d24d94e0e269845f09a149b624a926ca7031fcc354537f8d1214149bed14d26f747c435253798fc6189a9bbc69907664bf23f7c6110ade16a43f7537582d605323d4c7a910014dce40487b70c4d4dc68ab914ca2cb14bc2239164a6df13ec0cb85f107154db62d686a4a6d714dc86f53698a66437a40cc77f1032454a9b3c44121c94d963df857ea6c71c0405453618f7e1a929afc6a523ea161a9aec75f0fe94d6e8a985cf06e94d663b087af0fda0c9c25586a8a6af1a9c3f1c7af0fc54d5618486f8a6a70a3c1ba47df8c1e1a142d687df22a54d461f883e2a3e7205c40a91a90f5e15fc353822f23e54d3e32b8338a69b17dc362533fa67e205a952d2a510294d2e2d6857f0f7e1a9a9a4c4950a314d1e2d6857c8f7f1efc3fa526ba35249aa9a2d0e122a54d0e16182bf047e0a640195341872e1b1299fc7b70c514cf633a83910d81495635d92548fbf1f7c313533b8ce6453299cc02d004e05049475325a2724c9299bc14b266b04340858664a6670ff4387c7a30e1d1e2e06980ab0e021e2c23983fca6630a6c12e861f05c14cbe2629324a65b12bc07b812088df175c2f2846888cf11bc2ee8466a657118c22885f2a6530c541508388a64f1dd438c52f188260f5c08f92f107d14c960b7812aa6471d043ca532185b64bca98fc58504a54c760e192b2a637035401a815b02461c5c38186f7000a02aa98cc16b04f60dba98bc34f0b0a095298ac6fb04a14c4e01a80d90dd14c462c684e908194c3e06a8035009203dc378871326114c362ef85f108d54c2e0ba80e322f14c260da811ea60f03e40d4811ea60b10e42e0423384660fb2981c7a30e4d4c0625792ff87ae0fa297ec61d0db14bee2e192f98102) (ReplayFast.packedGroup 6 0x38f604780ba8eef1ddc71e81ad1c8d450e33e824687430e840dc81ad197143ee2708d3a9a2b158c7154ced8132456a61fd4131b1237241918d029733033c6764b318c4a35da58fc4c5282924ee2d48c3e91330c7c0ae811c8f0b054c3c1c0f702691e061a483628eb315d459c8b3d0b522cea350d4031c1e106c71143d9a81246c46cc434786464a2217ec6370b7508f637b8717023d05ee30385eb054a1af43c2823d281a1e0c0bd878105fa0aec1a386a111320f646e28d5b04e2036c49d8d3b0eb20c6c18f93a71a3124ee0b0857501fe071410b87310e3a04d41a687991b5922661ec8df4868f181c2bb864b0d9a44bc15293ff16624faca0a8347035a116444c43479ab6353468d8d45083e01241a3862508b2354244ccdf51b6234a46f394030c4a01241a342fd8f0219842f5817b071215dc303864b0d9a1e0c897940d047a1e142f482b506720bf49ff8b3117324ec46fa8d491b16377c6f6857b0d462f4c0c38c810a6643949518c6685fb1e140bd940d0d420bf458f478182f61e0ca06823d0f0a181c32586cd0bd6198416082bf04fe509c19d8781163e50849da478197320e866a481ab198905ee2f5860702f60e84160827f057d0e86303817b010201bc32586cd0f06503411e85e1276614dc22c851b074209fc31e8d148743020403785eb0f7a0bfc15d417b8c0e192c3668783047a08343c2817b00da0e8429b84590a364fe21d0c06d00460084303864b0d9a17ac330857905820afc123833b025614cc91281a482f715dc303864b0d9a1e0c897940d047a1e142f587bd0cc215e41528c4b02f601ec07280eb0582091c18d833b020604ac8ad84c501120e8449d816121f637d46f68425228505ee3038785189615dc32586cd0f0644bca06823d041a17ac3de82a50d7a021c0a893e1056a024c9d9915b0a6e116407a810902f6144426c889925264914a018ddb0f02346244cc459056a50149d9889925da372244cc459276606dc44c8d1908463442976cdf51a0e377c6948de704ea107c02480dd0dd2083c97653e182a2181c3c28c4b0aee192c3668783225e503411e85eb0f7a19842bc82a50582091c18d833b0206059c0b9915b011202641d0893b21f637d46ef8cc51bda339c694842504ea00ec06a8047039a4f9c37450fb837233546658cd11966109413a90fa927737240dc8cc28f7b010401e82c08f07503411e87850c0e192c36685eb0cc215e415286bd00e201e4041808508221ef4625893b25260b04123831b0676040c095915b098a02241d0c3a11bea27ec31d940e87431af41d087830e060f6466a80d501514ed66ed8dd513f618ec2b38dd0a527198432582a5056a024c9d9833922b603d492288990f02376c6c4832327c11e060ad94130f020e82922c6610c960ce46fa8dc928264f8249dcc4b054a24ec6fa8dc904ea05848a182b501264ecc6c5915b08be11649fd94130212377c6f38d290af603740249292a287058413a85eb0af20b048738cc5048e040c01a80d5063604ac8ad84c5013237b467386a3008e450a49dcc4b0bd615e40dc81b711320b0449d8cd51986091c081827502c20c6c095915b0996131404c8ccb19a232cc87dc03b0d46011c06791429133198432582a5056a4ecc19c8cfd08be11649fd8d191a063444686826d063a15ec0b080dd11324a4a625c5eb0cc215e432582bf05764ecca0d47bd88220214a06823d0f0a181c32586cd0bd615e415287bd27fe2cc40b08c4b057e0aeca0b8247063649140d68d5b1a8a353413a80db007614dc22c94151aa243ec68d524582c2104403c80711bea36c46ef827501b600ec922915b08b204046f38d2921f7189402490faa48b09d42088083004e02440958ce7098a011c6f68caf8dee1a8c3b98368989708f43de93ff010650343c286070c961b343308b991a9206ac66282b506724dac8ee4b9996624ffc330864b037206b465c8d5b056a117c19c8d411a9a4ec418e857b1aaa1a8c59e4b319b9206b46a347bd810a50343c287bd0d422c7ea06823d0f0a0a9435e83d90cc217ac1c485791bea356c58f82471b320c744c483c906e6380258fcdf50cc215e4325831b06720e84943878319aa1c0c06a87e9811a02a23dec5eb010a503411e87850c0e15e415286bd0576091c18d86a10dbe27ec6fa8dc504e2036c3acc3a10f061d6417646a19bb60f6636f89fa868f0d1c1388db1035a35121a3c16107b206b46d883471bbd0f660b08d451a9a0d1e01d93d8847b15d4a0e942522d21e14303864b17321b34a1285eb0cc25074a10833b284e0b041e98d6519f205749da8d5d0aee312c6b78caf0aea0a946c187e928464fa420f817d0d4215ec29b853527c208f459c8b1f1662507c288851b0e72045c25683d909b205b438e851f1a3a04e43de83472489509e2bc92b0a84b181c32586cd17325074a1086610f0a0cec2f585790576091c040936b0a35508e330864b067635946b38d831a7a33e40d8831f27c150860b984c50a3550765cc8435085610e420880850aee181c32586cd18961e142f485eb0cc215e4234941d0676091c15d83d31ade35cc9da8d5d07ae360ca0fc2a50fd215ec11e932307d55076303864b0d9a2e6429b85110856194c32f941509f9506606f80d119d9312e218912e973315dc303864b0d9a312c89780850f0a505c2ba857904be))) (q (q (ReplayFast.packedGroup 6 0x18c8388275210209b481d826720b609840168db11b66093a119c06320e209d4840826d2076099c82d8261005a36c46d98233049f163c19a4233849e08ca2cac177281d093e017806320e209d4840824f285641dc79d826720b61e947ca831b06260cec89686470c9a164483c948920fa13f4288424f80c608cc1899226846700b4031907104da40ec130824680cf0acc995406384664204137903b005a09841238261005a08cc840826920b6097c137903b0046006c013913922d6129c033806301ea36c46d9831b0626049419593851e76165409090790e221c5c3c9824f20fa05e428c843125fe41da127c71d0f4a3e54033806301ea093a119c023003600b4013913922d609846d88db325523cec1199079085a524482d82632076091c966832aa5530494a4b4233805a1e947ca8261288a0c6ca4a907d295641dc123836f2076020c9548232a9570984a4a907d06de05d4a54cffb0ace529e83d94a388a641faa22d139094e1e947ca806700c6098407a81210e221c74a22907725ba41f4127c24f0a964fea96ec4331b6605e496e947aa91b4e142e05445a2721e947ca82611b66522483e817928f610e496ed4950b824b749c25139a88a3ceca5191390636523483c87a51f2a00bca159077291241f40bc94a58872146aa22d4a322720c4c130802d1b6236cc0838333288a199482d858f8b1e097aa44c063265a12bc38b87932911528e130802d210209bc81d82450c1200b4840826f20760984134905b228e091414982bf1b6236cc995907ea9430f1492f949f83de4acaa4ed2b324bd526e740949988be41fa89cc261005a44e4840826f2927091c81d5139a926523483c8261292a44e483e549782e20dbaa40c1c328d651f289cc7a51f2a0984016802f1b6236cc123903b04c6416c12f85830b1e44e479d8233290152560bc836e84670f5c03384e108021e6c38987870465524ea468261005a191ca49836f01061a0436f85c4a9270984840826920b6097c8a38596a923164412f548f89b21022a46d47927ee158c83e548b8ace41ec2148408a913019c97f54878b8210dc83d423380ce018c99684af046552160d79462a90350ac83b547b82f251de21c8518a8e306bc22f8e80a74705e421c85168f4b09843d2907102d651c23f8c023003610bc8c947a582023cec0848fbf00c6098407a802d005e36c46d9826704da09d482d903b2102097c2c8858f20f24cd41a0867f285641dc3d2816d02d241f47fd84af03524bc23d2c27521020984016826720b6097c2c89079005e09b481d8db11b66163c99a83410cfe50ac83b83d70636160c0808f3b00ce018c07a87a520fa12bc09087110dde137420047a5805e09b481d8275210236c46d98261005a099c82d825f0b1e4cd41a0867f285641dc08087f1054a164483c8f3b02123efc21c85170f4a4e8ca39c1a91ff54e8e13084d9274641c4a38d47106dd4e8e0808f3b00ce018c13080f5005a099c136827520b640ec840825f0b22160c83c83d70682100418d93a30f3544fe08e913f042d1e96011801b010e1714a0780e301de188c7408ee120f611cc3d2547182d651ec84094710636040479d81091f7e043413080f50046006c6d88db32902416c131903b06561a740a6947328ee021c10d8ffaa9030c6c0808f3b02123efc031805f01ea52047fd81a9023a1c4c399821728d60724a2dd45b1dc15206130802d228e0c6c0139105078a52040f9948381c60322a40c1011e7604247df806300be03d40138ee124be077c71e870b0e2a04740d78e8128ff03a4883547b8636040479d81091f7e03d413a947b20e151c6130802d28e24204134946ca8e30c6c0808f3b00ce018c13080f528e21702a3ec0c91dc151eea3b947987a23feaa3bc06300be06a408e87130e6651d60e58216a8e7019c03180f528e310b421c843320f241f483b84af02421c5c3c99300a8df0434016832b048d093e130871d0dde03d401684e10272100c2c1824f28db097c82d546b839a071c7ca81091f7d51a62188512a8cf036405554658d465182a31c08d015551861e89070a8bf10541fe545d82ae09d409a836725471dd4392478382a64a8c3c1526f83da49baa2dc2d920e951662158408a8af070c0e69455a5663b82a29c109029550760fc941ca8a304040ff8148a89f0a0c887544d8202052aa25c49721d9512643b8875010d511e21a8518a88b099c1319071065e40eaa21c0932215510608192baa5cf0134973543f8036008c043543d844a0c62a1dc0190042021aa1cd13902550cae198832b0cc94b4637f92d0a86f057418f911b264f4c9c09154358092071439b5433809a0f5c8fc54318656091aa17c2890b8150b60e893dca60f056c983542b88660fd2110c277044150a623980bc847b00dc11e5425806e057c210823ca84707cc95943ff87ae16141ff541f811602b2a0ec16d24dd25864ae89610aaa25b2a0dc0e1220d505e24a84fca81f00f407480868f4b106c069808b0f4a120aa04c41307ae0ff41f487870f350b4633486c0858f0b1c16885f2a80710443c69300a7f7138409b53eb81f20c8408e478184ce1e029f4c6f30eea0d8a9f0c74d04a94ed6136834b06c54aee0b992baa5db098c10f823aa54749e408f529389124916300846ca403109c900510381e2440a2dfc4370b7d46c601d841d0ded) (ReplayFast.packedGroup 6 0x29c253908928aa3a040d78fbf02123e541199473292f41f4a44c1770a3551ce11984a7005e12bc1fa9076a8ab008c2ca907d25ff12bca4c90768b2b10e42ca50898232129c01b806301ea3fec0d481b51f7e3a0483f810928e63e540249457066a41f422f907708b241ec20d86f70e464bfc9ee4335895e117c83b40a7865640ec79d803700c603d419a87091f2a054c0538ffb035206d47df8e8120fe04440879457211241f4a2a907928e65224210841d28dd52362299076a913054c024803700c603d401786f70e464f7426c948aa8e7037422c907aa8ab012420b93fb0e46085437b50899ff6054c01b806308be41dc844907908261164a1980dd20f542266d88db302a603d401793110cca130c28d948702f21c7c838871306420482053cf3b066a1c247ca8153065640ec01b80631b6236cc8448fbf0222043c83f80a7287e032c077907b28aa41f428d851909861304332907709d2106ca199078a8ab03bc83d80cb02a6012401b806301ea108437b871702420c84a3040a79e760cac19a87091f2a5154740907f02a6012481d803700c603d4016817702ea41f4838832102421c5c39f80a7046e4a2400a905b0172524483c40b9882e02e2053c063014e1bdc8d8842128df41dc161c45320f50ae615c85df0585515601380e9220e44b6149910aa1131c247ca815300c6009c01181af1d0241fca0780e9220e1164a38817702ea0a9483d907720fa41c48448321265a1c5c39f8793046e00541f44709804604247df81a9035e3fec7408169281d0cd6208842d086e10e4219907920f641f483b815f04663e54084858f28e63efa119c43920fa057c2199077085a41e41eb843720f601fc07a802709c208cc377871d28be4fec23983348b1f00dc03181091f7e06bc740942329123b82195cf3b006e018c011832b1f2a04247df87090b1e3fec0b4945528de44b40d78e8120fe503ca11845928e210b4770907b20ee41e4a44c0d3286551be0b4802f094e50ac83b84af294a41f2896cf3b06563e54a2a92cd0b1e3fec0b4870900c603d400d912d047a41dc065910f25e241e2a2acdb11b66057c0ae907d20e251bc98dc4ed28f54b36016948ca25b0cac7ca858f1ff605a43848f3b00c603d40118db11b664b348bc90790196013411e458f8e120cac7ca81091f7e043479d8063005a00bc0d4912d20ee50ac2c784a7048e0c6c33f931b27063a02896cf3b06563e540848fbf0352056c384806301ea008c00d802d291244b483d8437010e05b409f907d095e523411e80d5019e5154740548d809a012c83c949120b544b61958f9501ba159c83e816d087244b2a44cf3b06563e54384807f00f6032ca44907b225a4e962b3907ca25b3cec1958f9502123efc0d4815b0e12018c07a912d094e08f428c804d09d641e2896c32b1f2a36c46d9870902163cec01b8063005a4e9428b907909b213b4026946f0dd2091c89684710dde160c2015489819601ec03f81091f7e06a40ad806301ea039c7708047047a129c913c4af0a3641f2384c32b1f2a00bc6d88db30822489c83c92cd20ee10742c8d07d066313ac204432b9e76018c07a801b005e36c46d9813102a60cc483c842d259a41dc195841d083641f483d93a31ff61c248878179290e1c943a6859108151c260e8841b20f6018407380ed1dc23a0404594890e121c7c05e8543285952260da8061283f1bfc05553a382ee03bca1f432b866241e42168f3b02a6012401b8063004600b401793a32622522403d80cb0dd21bd438e87010656444c7fd940f01c63a04770941f054a0912195c0270046006c0168db11b6651ec8eb832b06dd52262168153009200dc031801b005a443c0bc9071290e1c9439187750dee4b74123831b06c5521e0bb8ffb02f2444e07a813103a250b409a84d92226474a9d1d3a320f9516e2b3907aa88b01ec1b753a39b6636c41989079259a41dc2168f3b02a604c4031802d048e0c6c189932d0e221bec9d1912d0b23160c2c8905b23a6095a9d1c02d048e10b40178db11b6617042c6832b0942102294fc0270046006c016929ea59b10b40138023003600b4017942b22d6091c189867f259a1992198cf3b02a6012401b806301ea009c011801b005a00bc913833120fa093c83b942b094e45ac123831b0cfe048426893830e2e114c74086f70f4b036483d424f82a600dc01683d7049e02e6270804900c603d401387110e2e1bbc38e86f707fa4fec06580b9066b070ca3e4331a44e0cd479d8153009200dc031802d1b6236cc21c858f20ee0f5c96e86e90dde091c3d28313066244b42c1840125ff136428852dd8262008c00d80cb010e05e40bb907123a63fec1a580cf28b5489e20b841320fa163c83b43359e76054c01b833520fa163c83b84e3244d4aa622c907ea44f0f5c21c804900c603d4011801b027244e439185830dee032c04381771ff60374a43513982721ff6981840086630c4c21c80270046006c01693a3066217048eb92528f4b0c4c21c8db30cfe0ceca46947a8b1f10e4016802f2856091c18992dd0ff90cd60a980f5005a00bc263871f0e260cd483b942b094e091c18d8120866b131c38f871302a6093e19a932c846710cca01907680c700b413087a51f2a018c838826d04ea40ec8408233085a10e4219907920fa41dc1278f3b29120cd618d8246849f)) (q (ReplayFast.packedGroup 6 0xb496c84d925523fec947869d04be4a5c39287230e4e1dd437b87ab0196021c0ba823320e20d94351811b0a154a5e05c8f3b252e1f6a954d1eb28b54a5e000907d017203d4011801b09be07440f381e902723fec770907501c60b6411980868f17034c77040af8dd21c74033d48f026d0006033907b000215947fd406780ce41e42158001014e008c00d802f015e039c0438409081605e4274861f0912166416c9390815f000405c80a721023fec77080cf28d6011c79d91eb00c641fc057841f291902be01b873680cf00047fd80b9014e420479d803700c6019c83d8435015e3e54084816d1f7e50fc06580e725ce3b84385946b08ee4a5a057cf3b00023fec033907b23d610d405c80a72102018c07a8023003600b46d88db3222602bc06580d525ba033c0438e81026a3b840bc87250e3e41c43a68713023a0c6c190903b04860acc22d82db0f1502be0008ffb00ce41ec8898f3b23d602ba889c1c3222547ae0da9177a5523a02889c02728d63b841ffc0e70191019e1ff80668f17416c2c2825687ff013403180a72102106405c8f3b006e00047fd80dd0dee1c5c1ff8f95021205147df9307094e14421ffc1c3009a029c84084191e7600dc05c806300023fec06e86e90e3a138c3ed40af809a018c0539081083202e479d803700021cdc7fd4067809a018c0539081083202e479d803700023fec06e86f70e2e4b9c38083ff02f241c40339077015e06d4a4d40af80023fec06e80b91e7603d4016811d06360c8481d8243054a02bca4d40679e7600dc02680a72102106403180b901ba1bc43c3806687ff3cec01b804d014e420420c8063017200047fd80dd0de21e1c3c5943f086241dc033c3d707d6013403180a72102106405c8f3b006e037437b87170dd21bbc07a802d1b6236cc2bd903b048e091418d811d036a3a0483f92b300ce3b84239914707fe416a3c5c07f009a018c0539081083202e479d80011ff6037407a91131f2a1c243c5823ca227013403180a72102106405c8f3b006e00047fd80dd0dd21c7407a84e3285900068bb907922263e5402480a721020fe483d842302ee02e479d803700c6138c2388001086241dc1eb83fd0dde1e8c37493130e4e034c74087db263a3b82000c47109c6012403180230036503c0438e810196038c98980011dc21c1c0f39428a2ef444c7ca8049014e42041fc907b084605dc05c80630046006c215940f010e3a0406580e326263b84383808b03ce11d405e511382ee444c1959078a227029c84083f920f602e479d858d809a04247df8423006e018c2c68e81035e023406c91a128cd16360848fbf02ee00dc03180e908e20874a1181c31dc2034c973870b252d0fe621a93a2865710ac96940b99e760574838815b28f1029e79d80230172029c0ad815f1ff6165483e40a781724b34053832b20763cec01b806301ea008c00d858d20fa10e42ca8ffb07f2021c28c80cb01c203b426c8ee120f651ac88987db1f2a04242758fbf20f2023c20a92372851444e38f8713023e1e2e253851a87f3008c2ca8ffb08724b3401b806301ea05b40bc8f9520e20c8408e87110e2e1c64383871d0df61dd488993b520f241d43c5917725ba1bdc16c8ee128d603041fc87daa2ef03d408e87110e3a3feca2b81348f17416c8e992aa8b1b02e40538f3b00c603d497f811f0e221c5c37d8793293241dc20e930107d241e400a842d22ee170482d858304a508ce0b4817523a502e679d80a7259a3a0411980b90b1a41f40af931b01ea047c3238063005e1e2c98791eb047a105c985c40920f147aea1f907d02be03540668ffb1dc205a48f5930b20f14c6e03180f5082210dc3d2823ca61f13647408233014e03d479d80b90b1a41f40af811f0e221c74327864d0c8e1e2ca1f81411f2a044c09b813909f2070c01691a729223b848e9946b02ea3fea3c5c0f5259a018c065942520f6121c2e2458da59a018c07a8023003600bc21c92b520ee16347ca8153023e1c4438e878b010e146406584d9047a106c83d93a3285a3fea3c5c15300c605dca438ffb20f2104c987458d88724b3403180f50046006c0b680870196163411e841325a641e22c6c1091f7e023400d8439004605b4043806502b605747fd90712746038ca3d907b1dc21364275907907ae1e2a05ccf3b1b6236cc05c815302be05747ca907d20e24c6c99a40b99d0208cc0538f3b01ea008c00d802f023e02e406580d501b203347fd907b1dc210dc9d1808720fa05a498590790b1a47aa985cf950e221c7407a802727f6070c06451eb8046006c0179089a672102205cce810466029c79d832b20764b3407a8063047a104408f87190eea1c5c38180270046006c0178db11b6602ac008808d01163efc77081090222043c7ca8665017241f49889079082a41ec073808702f241c419093b520ea07f406440b981ea018c11e8411023e00dc01780b920f216362c6840a84674b34053832b20763cec01b806301ea008c119907d02be12bc83b907f08a641ec06c84210dee1bc438b86ff023a02ac190808b20e23b8498585671ff508ce25380a7065640ec79d907f087208cc7ca816d0a3508ce0a98439006e03d4a448ffb01aa08cc08e832123d641c2119c0490872018c07a87110e2e1c7437b8233290e41e4209841528dd08cea448ffb0a2e1364a1640a79e76) (q (ReplayFast.packedGroup 6 0x1c8c033414180d23fec1278ee1019e00040808f9502aa040c7df81c50092018c07a93fb0e4646c40a09076866b01a47fd824f1dc2033c05c907b000204047ca815502063efc0e2804900c603d42148435085e41e483e907727f646c4391424f817241ec0739177000202e483d823120fa050483b81011f2a01a47fd815502063efc0e2804900c603d401780d523621c8c09b93fb09b2522c83c42318046006c0b98435010d0506a5380b9828200ec83b80630002040c7df81011f2a01a47fd802f020a041c05780b9293505060178001020a041c05780691ff603740808f9502aa040c7df81c50092018c07a86e90e3a04dc26c814120f2102421593a4842310ac0434141800204047ca80f500d23fec0aa81031f7e071438e84e3026d02be2088423082a42040579078817306ac01a80dd02aa50d2057cdb11b66106c2109077028241f2034c001020e0414011802f1b6236cc0b7806920f602e4a1f940f1d0202bc211841b08421054840907720fa41e40a0d2b526221992057c1031f7e04047ca80e31dc2076404680350196012403180af20f250a4385907f0dea0564a10907c815f040c7df81011f2a076401a804900c603d4017813f20fa0564057413fa84241fa05cc0b920fa10ac83c8439210200040808f95005a117409f815728c104fe05c907d085641e4218907707ae104403f800102de04047ca821d01ea070c2718401260604da05cc06925b1029e0e181d928f901a6000816f02023e5407a8023003600b41fc80ef0fe241f4043907702b2104421b8429210241e427083d7043a070c9fd87230f3a1e2a000c069027e05a4000907d1e7605042579077014e013402390791dc2109c071943e814f3cec03481091f7e04fc000907d028212bc83b907f28e208440539081084a02e401b80630de21bfc11880e90467518c74042319e7603d403481091f7e04fc000907d028212bc83b907f28e202e40539081084a018c10880370dee1c5c08e831b0de21bfc37486fb02d2008c00d802d010e117c2138e8120f2023405482a5048640ec190823120e24c7c98c905a828304fc108806902123efc0539081000241f421280b91e7600dc03180f5005a05040d78e8120fe508c22f8ee120ee011c37b86f10e2e1e1c9668120828301a409f81690422029c840800120fa109405c8f3b00c603d4011801b047a047c026804700161c5c83c8ee10f26038c043842707d241da09fc00120fa3feca2d8f3b00d204247df8ffb035208440539081000241f421280b9006e018c09f8e81011a08cc2178141283e1bc20a0c023003600bc026804720f23b8407384090282021a119c21100d204340539081000241f421280b91e76018c07a8023003600bc83b84af047a0134023883120f23b84269842901ce191c8448086827f3cec03481091f7e3fec0d48211014e4204000907d084a02e403180f5004e008c00d80ed08aa41dc257823d009a011c83c8ee10852021c09f80c8842301a4000907d1e760844257907720fe08cc7fd80d5066a3a02119c1690fe2117c1274211846641e40658069014e4204000907d084a02e479d80f50046006c10880870e1205ac83886a309ba0b0a108c069042208cc83c80a72102000483e84251e7600b4217907707ae500c37784c70f17117420044c7800241f411983ed89ba41e2108d07b01ba036406982111ff508ce0658069004e08cc0a08145287e10a483d80c90f15093e3d28e808467000483e802f0466522c7fd423380d2032c0b4943f085241ec06c80d304233a04a118ee080d3029c840800120fa109405c8f3b00c603d47ca8049046601a483b84af047a137c08f87110e3a109416187db0d460844a3c907080d33e54000907d049e01a4a54424f805e13642709079084e1022034d49b00d241e421382331f2a01240539081000241f421280b91e7600dc03183ed20e205d4a1f80cb01c61bc477086ff049d0fb683c8427084a03d401786a30586129c1fa42c3823e469428540699f2a01240539081000241f421280b91e76018c03484c70e3a41fc22f8e8126260b0a034cf3b014e420405c800120fa3e540248425006e018c016845d23a63a041f68ee108aa41ec23980d308061e8c03443ed9f2a1ed479d80a7210202e47ca823307da0fdc013802d228e097c16c859720ea195c32a834b022641c4a509106a3a7029c84082331f2a000483e80b91e76474c95480d9019a41ec77087f105b205d495ed075069641c2954c04907da109401b8063004e1ba438e92978fb6070c0f3947ca3a73e543dad05b23a60d3c882445d8b061614a3643ed806e018c06580e901c64b9c7408ee10e02093e04580aa84673e540539081000241f405c8f3b006e018c94b907909c24aa47fd824f20ee08cc06580e901c603bc9738e811dc241ec38584732579093e000907d09c2029c840842501723cec25783d7049e40ec2bd83ed0f0e1ed4a32850a8467529c0539081000241f405c8f3b25ba526c0539081000241f40ba90710092109405c806301ea00b46d88db3262641fc38e813904660d2c8a39075089a117416985f2a5bb0124212806320fe117c74093130e3a4aac3ed52a9a55241f294bc00120fa4a5c21492d98ac241ea966c3ef063615eca4952ab8386087294bcf950092029c840800120fa109405c8f3b006e018c01380230036) (ReplayFast.packedGroup 6 0x540319078815f00bc19840a7803a3e540008085005e029c84084250b21029e017801d1f2a043408580af20f6018403281011e7604247df800101ea0a0c144903b20e20c84031907d020a048438b8703290a1074740845520ed018e00e8f950002020404292d2802b00747ca8001010202140178db11b66005420b841320fa41dc95a851909da4cd200ac065003a3e540808f3b02123efc00080bd20b609f48408015035206bc7fd907f1d0251c422c907720f6163c257858d20f9005600e8f9502023cec00080bd20b609ec838827720760c8413e9081009a019401b81091f7e042c040808500c600bc6d88db327d61c4438b871b0dde1cfc37b87ab027a100c1fe801507ae08ec83b85a3014e0fd477084a70186142c0a6907d09da12f209ec04d000201f40138477027902f6026800100fa009c05e813d9dc20324061c065003a3e540808f3b02123efc0008081010a018c07a814503e63fec0d4907f018608f425385630a2641f2061cffb01ba035409e907a817b00747ca81091f7e023c12781c308ee02f406180152665093e23b801d1f2a013403281011e7600dc03180bd002a0ff437786e9019e047e7fd922b000102f60268065003a3e540808f3b006e04247df800100fa018c01380bd08060ff42c283d7210241dc1418289207641c405386f70de61c5c3a093eb023e06bc74040a781a6033405340bd803a3e540848fbf011e013403281011e7600dc03180f50f361bbc37286e907ae034c0669077014f41ec22a8e8080cb00747ca81011e7604247df8001010201f4042802700ca01740af815d20fa41c413d832b0512416c83c90810b0a146426c814501923b840f0808f08ee02f43878402803b0074000808509b20204053813f8a3241f2083c001005e021420440b982224b6a053c01d09b20004042802f09c24c2a033c08b020d00760338ffb003a029c838401d817241f40ac80671ff6000407a801d026e070c915401d817241f40ac801d049e3cec081813f1f7d093e39387ab0e3e1c4c00080f5020a0484190903b0506420421286a30a1504fe39287750e9a02e483e8159003a019c7fd81310002020403e8063027e3b8410e81f720ea0d2c1b386a3210209f4141863520b640ec10f82550b0616ea09fc17d016e0004040807d04660872082c4af066902e607a810520e2055c000807d00ce3fec040821d038604dc391870d0e4a1dd43a6813f1dc204c40428063005e093c79d83651f7e07c483a834b06c60c8481d827720b6094400780c304ae11dc05c43658262019c7fd813f000201f4040821d02fa08ca127c00100fa020410e810304670f2c105413f820a41c40ab80671ff60004040807d010a03d410e81c303de04dc7df871f0e26146c2538233027e3cea119c01d258e45da09ec4591d01041e06680aa820b019c7fd80a7a20a000413d905b050240ec10f828921020214031802f069e029c392874d04aa4c5c05cc583081641e2053c0f5027204f40a981db1e76040c7df401d80ce3fec00080f520f60074032815302ae056479d907120fa040c13d8fbf20b6029c88281db069e04f2053c00105124204140903b04f6416c042802f0e4a1c7c3a08787014e41dc2bd83ef25da129c18d93ee814f13241fa401d8092018c07a802f003a3cec0818105020e3efc05780b9014e04dc391871d00d24c4ca4d9076814f000403e8027014d050615985f2817300bc00e8f3b020a041c057800100fa018c07a802701b2034c7408ee12566441c0e182a5026e1c9438f87410f0e02e482d827704fa40ec840907f08be41dc2bd83eb002a08e205cc0f501a63b8406c8e8100ce3fec95981c3026e1c943a681f720ea0d3c000807d004e441c0428063005e0a4c12b910b0b060a0c2058140803b019c7fd8001010a018c07a802f046603640698e811dc24acc0e181f7026e41d4392871f0e461d343ba87130f3a007482d834f04ae09442c18015081641e4238945e803b000405c825b003908ce024800100fa009c94b871f0e461c4c01b806300d21bdc83b800101ea00bc211908105060a2481d9071064250ac2538120823f0c8494482a5220d02e6000808501ea09ec13b827d20e240ec840832102420d942539496803b020403e8085003a0b6495e40678092000403e8063004e00bc0aa80671f7e044408781031e7600dc05c907b01ba02bc37b872329021f6a05cc0671f7e040c79d815501ea444c8f593dd0e3e1c4c08f8335094e00040408085244d019e033907b017203548bb4231843e09420a0d0790b0a420205cc06720f601240aa80f5038a4f743918001010a018c01794a320ee00ec37b8413083e41e4840840b0b724baa033c04902aa03d40e293dd0e46019c38f86ff00c6037483f806920ee117c11940698076106c37b406780c600bc0d481ab1e763a0483f8105020e526483b8459007641ec06e80af0ded000603180f50002040c0808fbf1f2a01240348ffb038a055405c907b049e3b84067806720fa08c40768e81006a050483c84e327ba1c8c37b8413066b528c83b414180d23fec00081031f7e02e483d806720fa08c40768e8103560cd41278ee102023e54017948f011e033c0aa81c5255a14f43954067866a01a47fd824f1dc2033c05c907b000204047ca815502063efc0e2804900c603d4017814120f241fc22990772362))))) (q (q (q (ReplayFast.packedGroup 6 0x128e8bf84a30a594d169a28800a91f1ae4a46c61b222d522e3bd881526b545c630d9170a53f186c94f54878862146aa42c64d09f951f635b862122e150ce35b8621222d4d669ac8806a6530efc0cb9328a2b31a6c8ac44a389461294a1985f2a50301e4021803d00e64a4c940532388f618449914aa5a8fa2a92a0dc50b283552060dd8e5ca8fb51e450853558d164d52a3dc61d0b2d1756344929b0ba94976303817b24b951e634d9470a8e71a6c27954718c420f0436c546f8d46404a931c56f24c551b63b2880ca8d7459ca33c5e90cc91a5e18686730d2d459e1889166a8cb131c3325461805600c422287f68d2f123434b545f831205fc4f7545b8af60faaa2bc1af1ce91fe608d88a48d2f1a5c3fc54558d4a12a483b545180a601542ce474b84a21d2c39152578d36495a2c4c60d0b521a1c2c444b7806e00ec25b54358b521a1c35340178e9a005a3e7c02f00621f3aa19c29f053600caa18c0b9033903ce06280f28c8b1ec432248118f560cda2eac66d10210de628f85d506f14c4e3369312800300040d481b51f7e3a04a14c0930349509680481b51e99507e013812a90231a24408541b81720692a01c5f50b5a189a9fdc18714e14fae8a282ba8fc717d42d687e3252d4f9e2d48c90845b0c4411653598cda4d629daced903ce3e1a116c29504594e96020803d05714e8e015802f03394e5e01781a6a72309749c551158c0244529c5c69d23554e2613f8244a6eb3d4c74a81b520213dde7d681dd1eed3b567c181e71da94dae76681e71ef54d5e0dd9010a69f3b5c0f38f849d9707440ea8eb29d633ac47bc81e71d953ac60e881d51d614d2e99f81bb268f3bec0f38ea6a67f38cc0f38e54a67305c49655333852e4922996c29d070d327e9c591650711325664a85a3193d328e2d68ca2a6530e2c2f385f10db219542974f3f9e7e3f0c0d78e8488c3113c23085f2a6471edc315531f8bea4d2a728c1b70372394298ec1b70372391298dc5d70bca11921fac43107e945860159160a62f0eec91f53138d12140c354531180aa101c019530f8bca14ba985c0ed017905260b68148a61316a464953018142024c23552ff891e147a97ec051009e0822933d26716994bee899919509f947d6343860d0b5216248fa86a6a5bb119c235804322c54b6e358848f0fd54b669c5916507154b5e14e9148a4d716b433585f5255a4eb4175881724d60aea969c647269d482e14a920aa59b4dd40a6816706754b262fd86710afd14ae220852aa2cf198c18991670a5d4b1e25184450a4d08b611f822ca5831b048c29186a56f180c95ac29705754ac69439328a54b16b495293aca55b183c2fa93ad0b5a4cfa954c61b05260bd430182e106820aea94fc2930c0617ca94bc6770b5a492a944c609272e4ac415f5287805200b40cf5283a6ae18a23dfc5fd0cee16b492587bf24c9203e4079152a4b30c2c1c79220927716b449d524b86ba1a2c35351d98d764762402c66310091e6e2fb879a9897104ca1947ef8bb2312a349c6930fdd489e302928287c301541f047a58d221e925dec53f1779483e03a9338a40f040492551eb85124c128f4c43925f51e8e18687a28b0705742c143ed80a20fb2127c535049d477e0ae93eaa3a705649fd434784c60d1a8d8c15b261146960ac932ca32709a498f51778d0e47a2395c16d0e551c9e1418726a28305dca2340a78886029a889c125253d44161409430a207059ca2850e985125252844c27d292141e61319288a0ef17d49a3505b84fe4a1a3edc5f724b11f560a987da8d1b1a343ea412f82de04ba770c0d105de4f9c3a94db38122506a59ec16f259520c621392c0904b10c441248198d324bf23f8c60526d51ed621391408f5701048ef47a5874e20648a847a3851e0e9c1ba479ba40e4e22263c313098d1e4e0da8f408f230bd4930478b8b8e172c87441a3850a068a3c1c27f04851cae276814a866705c48ee833328710fbe20f857b220e0a941f793230e1d1c9e21985c08e3700b40a5470f84d215ec10f823885b70a7c16d809c818311d40f380c08e13180c31e46f380761e4437a859180160fa22c7c0eb0179163696487048b070c8409145578bae179c15d4513850e440a285c0a1013e17ca263c3110065117629b86e0880718042f943f98fee066401943ed82d2464a1b2c6bb241d0cd62bb85750cbe194c27983318852102a195ca6b14aa153c53842e785ce2ff42ab8c6085cf156c2a98c0685bf01fc95b42c385ce179c16f424f88821814293864d0d9904fe89b867d0bbe1b3209ec29305e64ea415f406380c6119208fc57707e9043607191a6820f191c32b833a820b0f4c31e40c381d202f60499106814f02c4032c2990145018e304910708cd007607b8782802b054c96b400180020214040801509b204fc00a83ed002a136408340158002005483c801d2102018c83e856120f618d4975401d803a41dc05e907d0ac2529a00ec105003a3e540618145017a41f40808f3b095e005483c80a700ca04247df800101ea0a0483886a30219041600e8f95017a41f40808f3b000240ec2bd810504f641c419b86a306422cf2086c2c30352047a082c59f00020a2c81d857b003a3e54061814502023cec0848fbf020a0f447fd81a912c5041600e8f9502123efc0e581e3220a3fea061c02f0002021400a930a817b) (ReplayFast.packedGroup 6 0x61c24786b30d86201c40085d10fd927468f89100931b0ee440c48fda6f2440247cc68b06ba0e4494886a8910f14f461148158a7a303a3f2cb4d16821f7e2b6929b26d91e8e07b92c28e13184423d940288ff141461243278cae13da129c327024e094c8e0437d88f618aa129c127064e0e9c345825329ce467c8e242538d72094c0938327074e1a2c186881510261ebc3bc87a306fa0a34147847f13a252dc88087090b46186c56f8575222911fe1298127064e0df414788870b960a343d1866b061a1a2c1d388150ed22b0c40987790d72129c86e847f02fa1c241bb861b28c2445433f85750cc247cc56f437d88821acc18688150f4615b4345866b0fda122c4098779074e53041be47a390261de41298127064e2b5c3d189f68e132b8c3d18a048b8f183c31344a38a923032129c327024e47040938327074e1a2c8cf8253238a539a129d19f05e60a4c0938327074e1a2c40a82530f5e18242e382bf05761e6405980b10fbe128c88088f924d6314430d88fd05c617361da80c889470bcc1498609057e171c9d2859f0b9a186c25184590e111f7e59f8b21168e168c88045cd992a49ac9f345c78d7215d430f911684a719bc1ae8127064e0e9c345830d102a1da43d7835124961aa412682690b3e141412989e313ee53d48bb89fe824f53dc3ef8397024e15244ba4127861a0e9c34586690b9a122c0938441131a171c2e594c10fc926362e6848b229a200429790e121f241da3cdd2b305c5049e18683a70d1619a494e85cd091649643cd94f7072e0c9c29c898d254a0c04304920b274a19fc30d8293239a0aec15f8241016602c422f845908a218f42cf86a509fe444c2698033024e443c1f1498d87220e5c29f898ca53b4dbc2208669074e1a2c186929c89470c0422086090d72186c14991cd09461fbe15d82410c120c0415d861b239a523c47e83c70fdd4dbea7b8397255b14fca8652a58a7e27a294ec5cd0916149a92cc7f50fe61bac870929ca0ef454c0be936e8f3719a41d3879a9867188c3704ac3809601241aa49d58cfe133426883f32a05274656187a313a923f635c94ff291a15d43cc48f9988a27441cb94f68fbf0e54a7b43538cde492a193c7f10fbd094e40987790f4620543d787690ec20e9c345830d06ba19bc1c7948b064e49641a88353064a14143ea82530e491f7e29f950b2a12093c47c88fd186611fe1d393ad102e46a440a868b061a1acc2b6866b255a4a943ef90770fda037c1b0835f08fe0f6c8fc550b8a7e542412786df186d5426127950b2a1154362a489beaa170e9c18694b70a7e15245ff55098dbe14fc1278549180116f629990df0bba16f29b6c66b26d9522e1d3868b061a0d74337838f0d521ebca4555078cfa52faa82c43109a9540e093808695330f9426a497faa062a641c7897eaa070e341c98992aa030a4c15d4253843e094aa7fc2930c360bd417054fd8d3a1ed2a7dc3b505c153e627a84f70c8e1a743da84d2a9ef1a2c33485ce84a71d343a0825322ee08e2a73d3ad22a6185c60d51c5874e1a2c8a986d10c2e47142a68c1511e223bca5d8a528f4b0a3c3d251518cda0c34a7345cf861a0e9c3c586c10b9e45423d2c60f0f4953d634e861f0b3153ce9d1840aa88b01f4a2254f18d3a1014279459b8c32166aa77c5b70d3a18642028596a9db0ed41025461953a0e3c4c14025803e00949d19460a9ab127435c869d24a6535427954558f5e19b42b69454a2a31e2c40745cf9002173c87c9150a9d7045419b54dd8cda5372a2ad4550fd9494e2ba9252a9d3179487254c38f16530aa73c35d02360e3c19354c3901e173ca6154e58216053aa61c6c706e94d161ca92c08b9b530c2e485cd268a4532a71c5e505c553862fb86ad0cda4534a6f8809100e46a43d79454a5eb1d84192459da622167296dc5d725b546263109188a5b74bd4236842f09114b162f386d8a2b30e1c1c285e729251eee2f585e70d76456434d80b9258917462e887b925fd147e3dd848f0a3e174496d54df8ada48e490654dd86ba0c241ce9274a9b70c5c0cc8384a9b3146c27c54d78d7648243309170a9ab0c448b394d3880e43f2929c49d24a51e8e1c987a2a96f52dc9d654d1805a06723aec11b0df21d72a67c5a90d161f5c3d7858906921a9a2eac56f0ba952ee30d8575299a101c30d86b908824454872809f053652eaa66c69d093a13f42798597028652922eac5a90ba9532e0be9366a95f0e5ca5786c2a9930b0c13e91e6a7034d549c05205a40a1fd23cdc60f0f35531e3cc82e0a8ab19b42d69454a6c316b49b090768ebb1d7419354c5888214d487b536f8b9e0df28b2c19722ca4dbaa61c6ad0fd61fb440988072539142e28581a48bab19b424685d48ec708d49328763065153060be852ea97f18148bf54bd846a0e6479454bb832200caa5cc50b033952de2d6856d0d0a1abc3368817102a46a43d794550fd952d60ea8ee6a9670bec16154b18bce0afa94ed29d229952be40090e121f24d6aa56c603057d4fde27b93f709f94eae13893aa8d870e5c36154ab888243daa54c66d091a140c3448deb9bd61fb2a53c7db2299528e32587ab0671528634d8664a8631ae434d90f7227a17a42239430a5830a3c960546ba8d64392a4dc1a91ea15266020803f067d525e310921ca927195c36c5491832e4b5a8bfc5350d99)) (q (ReplayFast.packedGroup 6 0x312633e86e0988b00dc01d84b897ab0ecc96291368f6718043d94a2d9472045c516477b8ef6049c5c64bd18c360bec31e4b8da49a3122093c4a30a9249345d3812716c91dee3bd8b8b022e493451d477b8cce128c283877b0f531a1c2fb85a926f91dee92686dd17a2045c5c645898bee16243d4914c894719f43bd867d0946327464c867f188a191c5ea8c4f8c421b625eac3bf17a9128e33e84a297ab2e4408b8bd498932e4c08b8bd69883310462785a31891310e49d8c4298d326c408b89a2981b16a42d08c9897b3026417c4ba9885610325a6c099033928ee5a68a3b0a962ea25dfc30129592d3659f8bbf0a862ea259fd47917b215245d44b3b861219e43f54b21805200b40d24ac98e421d2497b49f3811602ea4f8c16f2239274629e8b1892a31584848494d8c024b5c330918d0f652466875839b046a4bd440349138b52189a454d2c90f9b1f34906488d81ee08f23f7c66129451ece35d91708d8719cc36146c7883e516a2eac1b526ad174e35c91148183034c06045c980da483a2d9c6b924a515ce35a925c8ae317f49324225844a4412272c59f0b46165c65344b785e65402258c60721bd12b62d18c9689171b1c91843eb871e0e4c54f435f8d3251ea0c2c5ff268905fe1c68aea822f061436e83eb08820d7c08b848d091606140bf866d0d160c34297817d095a1b0c1cb880710021ebc87c9101167e0ddc3e283a3051e206425894e10b52318a258cac91236246453293bb286512b64ef94e113b50fae283817f094e14441af86bd022e1234247853913b20e5c85a435f822e12340bf848f030a1b6c62f848b0dba11042978c69022e12340bf8c750a0e129c28881850cda1a2c2d685f526da4d843fd84ad0fb20edc40c8c710b76183447e915d1ec2161c2b2824d167a3fd208bc66d0d161acc18685d529be06140bf85070fde174c2b785c90ae215cc8a688071002202c3cb87b30f5e43e437684b7096a12c488086a9083e0d841af83eb0f2a1e343c3878f0b66045c27287e50de227c410a84810ad1045e4ed8913022d1fbe33686b329be1fb440386c3229a17dc3efc6dd13e517562ea856d030a05fc36d888d18d117560c286dd0d160614359830d0cda1fac0bf85070fea44043f786db0a8e1f7c2ea898d14ed1f7e283866d0d661f7c2ea898d15011fbe36d87ef0dba31d23f7c6b30a0e1fba446c185238e15b440c83b90a8e29da2eac66d192a17543ef8c908fdf19b43f587f50d4a16a463887e58d32485a371c5a90b462cea0c2c17f0cda094c3f2888d091612343f78925124e27940c286c3072e200487c8b3f14d6186c35c84410a5e05f49dd87c5051a44520c2c88d091a22a43f24117872e045c1bd81850dc522a60bf82530dbe31f2446c17f0cda129c129868b061a1acc44688a90a22253436183972952201a4a6c66d29be27e2454c8a9111a094c47cc543184522a636f87e4911b141c3f2817f0cda129c129868b061a1acc4f285110dbe31f436183971bd6201a3f2c7e5091a05fc129850713ca2c8459787ef2a0e1b82445c60525bd1f9633682530d160c34359888d0fda1f94403888a911b141c0bf84a70a221b8471385350ada223412988f88fcb141c33682530d160c3435987e519561f7c64e47e5861a19b4359868b0fd62234283866d0d161fd4354835d04a60c3435987e50cfa52fc45487df11f314ec64148a984a614ec643488d82fe094c345830d18ee1acc33685070fbe31aa445d14d0d8617dc50344e5809a012427247ef891e1234630477d93a248320bfcae302fd1dee53b854b1819147e2d6862682ff454488b8b4d0a3e19b425382530d16141c590817f11522d4445283970d86201c40087af21f2440459f8a29297641dc2d18b4082ff2d348a8851f0cda129c129868b061a11040bf83970d86201c40087af21f2440459f877b0efa286c14794cb0f891df6872817d06f60a3c56c888d1116168ca5d8ae08ef711043f790e482ff454488b825323e22bac1478393193a445c129894d12a2141c8a88b4d0c46147c336868b061a23e4543817f041e461c3bd877d0f5e1bb439691010d5215a40df85b10b5e0d842a580d90f4d23e64a9894f08821ae4872817d032a06449dd837b0ef61ebc47c9100a3e32d3488b82530a3e47c4909ca870a96308a3f7c3010c020a4c3f751f384820aea8f8c25312a6253c22086b921ca4eec94f48f98b3e168c65386190d3a165c9c59115044e4c42454c253115223e44a95151a2a2094c4b691c58a96272a8a8c51f222e2d3425382530d16211c4228a0d13f2483440387af2202168ca5d8a00a22f1b7c5a6cb4d0dc127462d189d0a0ef19b41298ca716921b0ca3694dc98a301fc9094b4da98a147a5a3c7b70c4d23f630685a911f9147e28f8ae38d36485a28fc2530a3e27bc336868b15c6141c36f8c8d0d86201c400880b0f5e43e437691010d52167c1ab82fb0c362d1c2b484790c0218f25a3c397167e29c41da820d07a92cfe18683a524412b8e129851f190e094c28f8ae319052c86336868b06ba45449ae86a895c7141c129851f0d1617d42d6936d0ff61edc60386278c2211ec31345d18c1a189a28fc66d04a61a2c186851f0ba2281256fc6bd0dc1147e28f82530dbe221a28fc68b04a60c343368a05030e147c3fa9101102a16b4561c53d1839281629e89ca8ba3) (ReplayFast.packedGroup 6 0x1cf437a8009046d0b161f385af0af90a4698786d883072d1c40441278d120fec30a9114803f0b1433f868d16ee049c33f868d0cfa0b1462b85fb003e199c24589d7189213948208809235215f4964880121f2201c3d786ad0ada0c6c34586a70d4a428c20e924d17760c3421e87ed07b60fa43ca878d0e820a443e28183030e124a272c397073e2eec5628301256e11f611788a8887b1a2487144078c061e42162c68d0cfa0b14909848b024e007c33385070bf64cec404880723521e5c3d792c922021aac117864106ae53ac25a43f98bf61f342be42c5824e007c16285fb09164cec40491a92592199c28388070f5e1aac3cb86a50c8212d40ae868b0afa0f9c1368c4510161bb4346831b06c61dcc5b788c113521bdc23e82150ad10b16346867d058a221c64642c58d1a19f45cf867d0d1a122c327811729222f82113c1171711066608b8b6e803f007c093848b0b5a1a340cc8ac3190d06662458227003e1a3433f8199187a045c9268bce83331a3433f81990a7a2fba0ccc48b0d16049c27285fb0b46167c34686670c96191c283848f022e4cec40388010f2e1ebc3dc84b50d5214f408a8357182e2ec430c91ab03322042113c01f0d1a2e24346819b8a7a2dba0ccd333087a455200fc4410c9a14bc24581270d1a168c00f867f189a06640cb8a3b022e2e5a0ccca7d0a96305a00fc59f0cfa191c00f85970c321b8208ccb9b022e2f6a00fc48b024e16b4346867f003e314c5038b9b022e2f6c08c8e27032e083c54141198c9a1104a60848b024e16b4346801f0cfe314c5cd811717b6139450389410882193c3248119073e066c57294910c124ccc14b8a830332164c60e822d2622156c63b41198916049c2d6868d0cfe314c08b8bdb09ca250c49f85fb0b6216bc333864f0d82202c376872d037a06fc28381190ad20364a4887a70a962a0a00fc59f058a191c2cf91ab088219243008593044e0154272868d0cfe11e400f840707f224245f78cad0a96297a1fcc441024e17ec346848b0c9a141c99d880b0dda15a4297809f16be0fe443a84fb11ae045c45f43f98882122c20380550d1a32b41fc8a43022e28ca5afc20f2389007e220864d0a5e167c32391ab088219243008593090a102400f829d2745007e2cf86472356110432486010b2612142048055003e121c169825b05f6021c1b6821907a9253e2a189ca89cb122c346867d0c8e049c27285ad1956167c2d18ca723561864326864b16be323461185d30882089c4a789530a96150c2978a8729a631f25afc68d0cfa221a272c5a30b5a32ac653861909c904360f7810c967f152c603468d8a9a1a323bed4251d1d1a368a885490a8a122c346877d146f094c5b0477d8c9e2d7ca4885490a8a2e8a346d1870d1a01443278b5f292228dc2458685024e19f433f8549118a2ebc8b8877d167e52ec5d551878d1a01445af8a3709161a14093867d0cfe094c2a48b6d115617ec99d91710efa201c5b48b670f5e1864a669101080e47da346c64f16be524424581270cce193432384f709fa13fc1fb868d230e28ec129854916cd461e09386470c9a13dc27f84fd00aa199c24591870bf610ac5af8a370d0a19fc20391c704a6146c2a4933b00ea45c44038b690f5e1a948fbc59f26ce4e4487e51c789161a14323864d09ee13fc0938b5f0c9e524427e8055230e483440387af26da101c21591c723e315245d551c78916199c34284ff0d4a167c5af867f0c8e18642cc825d076a146c03a817721fa08128c3c64f16be524433e91870a922eba8c3c48b0cfa094c2a48b6ca2e3483440387af0d0a16b48805151891645441298549145545469268549146944fe2a28549148d445e5b1825317492d7e2458b5f04a614fc2a48b628d1b1a1434651158b464d7a5afc53f249a15245d24a378cfe152429f8be50a92153433f864f16be28dca48867f174128de9268a3696bf152424582530cfe2d7a346c5a323ee1a32882c2b101ae0aba86fc2150379428e2d8826d259132b622090fd21c932565e68253170d0b16300864b0c8e18648d585d3058a18f25b8c25316e12a9e326864709e51a3e1c98aa68b9f094c4d344a3a49a28d2245c4a30a7e122c2a48c028917122c25190a3192a32b434783970cce173c2ac8b6a8917122c2518b758a922fe2245c6672146325409385fb195a128c9b3817d09162dd2851c4a30a922eb425185450a7e15248518c03032e4d9c5fc50a3894641de2a4854d14a132b62518c718a92271a5bac54916d5128e6568c2116ea2ba429e8c8b0946192ca474b75992a19fc6568c55024e17ec99d8cad1fea389c6568f61191631c40be880121f232b464a819717be0e545ba4ff599163d8629e8c209c4f1104326852e887b05f421e92fe995b1b742514c95894619f464a86dd195937ae851904a992b19f464a448b872e0e9c2454c9985e60ae253dc5a114f5325e1d38b6a992b152460f4c71950a2f4e2a58c208ba316842e84bb781f2056c89f4b75851e1f145ce44a396ca3122093c127171e049c9268bd3061a128c3338b6519361a441d394af13e91dee30d85d2824f19fc0938b7516ca1dec6234b658c8e485a3bdc253249a2eda093c1270ef528b62fb933a8ef731c43bd8a2d1472152c5d34a2d98e21dec08b8a2d0a962d925c6c4410a5d1dee3bd898d171931c65c693770ef5))) (q (q (ReplayFast.packedGroup 6 0x15d432591c71a52048419c833b0f32481c0fd81ff23160b8a090c3b5079236c409080d101ae339c9598cc482434d5c6e48359238e34a41e48db104e20ed45148b51168217ec3388b0902421d5c96082ec82434d5c6e483c91b6209c41da92071a0e057445388a30ee21c549b786f506d237d420881170f22048404080f50e61462e33085790c96164c19c833b20b6462a9b7c8a31682169437a51c786b24d5c6e486610aea15e43258049069a055c6cf825f05b20b243cc826104fa339c6d883391bea03444518b41238e16948f24359a6ae37242ba857906360d641ad936f1b3e097c16c82c90f32020413e8ce71b6230fc6fa93791a524e249c8d11d1a914e2604781d91dc216841da8a78a6f30404398536fa6ae37241ad831b0af20d34694936f0e6202040b3824728254dbe18d93571b9215d42bc85770202504c9e7824726bf37d404285850816378a398c147038607ec0fa81ff1a92359c67380cf1c7a1c1c398821702524ffa909c05100a64dba0c4c1890cc22b8490491a397c22d44584839713312f868d1839d071e2f828d1ca0d072226e28bfc661241205fe8d18be102fe2d422e6d3570b992b869ab85750af205ec36f82490b7612b42e6ce010792494a0c4d3570cc2192c19c8ae10aea192c9ab866106721e642f085eb0af2173495286ab03124d7c1c982e1194e286c1e5921322fd4d7e32593570cc20ce42bc86ab254a15d43cc85e10bd648241708ca7156e290c96486df079612b48bfc20f1b0506263308189241226e26a3cd231a76161469741898c964d5c33083390b9a4a942ba87990676164c2f085eb1a8e0624081915b01320b8a6a3c64b26ae198419c92a50aea1e64653c5e10bd653ea0c4d3570cc2192c19d920712da4d5c2ba864b0cc20ce43cc8ca70b9a06246a385d90c9628348bf89ee9a8f0e544c245cd8aea192c9ab866106721e642f085eb0bb20bcc15f82e305c2024407085cc994f350c68d834d1a8d2b862ba87990bc217ac2bc806f009e091417982e294034f2c6af479b8aea280465393570cc2192c9af8dc91bba0ed43cd8ae106761fbc903936e95c315d45708c930af209248d98b488f3715d42f085eb0bb20bcc15d82bf0f321e6a9afc5750cc248249af8a3a940315d4330817b15c2482436f8a3b0b7612b46fa839314014dde11a8d88a6df34a41a68d9ea44b17ac3309224a6bf0e5c500535d8b462f7a9abc5eb078e17841e7930f05c132969d38d3a99434d5c6b944ad994a15d453e84ad19414d6e20c84171c554d5e6af85851b054cee20f84251c114ca66c792ed1b414c3e2ba857927414c262ba857708154bfe6ca84af19f94bee97a92d6a5ef15ec6ca51f7a3ee360a97ac18f0326456a8e2d1c51b7d4b7e5cf8af907222d72967d2c915d626141cb8ab6a5934b245f0839f13714b261ca839314194b1621c92c3850e1e42909c57524262b62952c57927114a766b082a71acd468e8d1839b072a2c2294dccbb1ac20aa46ae5291857e0912940cd411a8a0aa465c526b9aba359418e8d66a4cf10e43c852538bb217ac15d92531b89499603f807d0f2149766d78d890552330a92ac3e509a5342e6c68dcb0642342a929c64b0cc20ce46ed8d991bea0c741538a9ea49715d42bb84eb081948c626491aaa4430e6c8d9521395d2168c570520fa1d64cf455b51f7a7be35728e3c575168216845a4432586160e4419251c59a0212bc6db51b18ca6197c33086590c9607d40f891da994b15d465251ab8862047a652d1ab0b5a168465251ab8aea4c2464d518b82024752598cd83166235828c3cd970af6382a8c2c5e90bb210bc2355171801a46c2676c10919d945566289151886a12223fcc7f91089438e9338c52a14710dc3c84e2794162d3c08d8c5499532d3c5a085a3169131de00f949924a931ce6298c550b5a311a182c43506093136391813a90430e6c1cf88208a2b125428a47a98cd21ea2624c69b093a2a0a60ec07100da14625edc61d0d3251425e0c39d247a51b419449458082513a057c42b015e4b3a473c30f2921124e24988e712892a0e028805509f925164a28a830a92293a541c54d128b2a0c2a58c1c9283195c97d48e7928a124c0e188e707622502473c945032e2f049c7938d0a92239a5e0c3b1128b124c8f88bda892725141dc8493076625164a28bc0988b43bca444c198ac2405a5e0d4971782152c2a18a649783293c2a38bf6928b0a445d582910a8651e45e04291832e4ca432b8663052125065ed8a83128a25049c6421180aa084260bc5f10bbe4a025b2c0e3288a0f525afd4bf0c9e0e0a5a3c6070d9929f653e8ca90a92306253fd0e50bca487253ecc1914fa152c53f4a7d983251e42a18c72940f1ed427a475d8d62123c33c875c928706d4746493f82363d7a460c4290819221e00f86b90bd2111ca3248118d72519c29747cd803e1ae424e869b28d51f1640086c48f2315d42e0478d8bee1b02373c69126b5199e14986668d570a0c122468d848a0ce233fc44507c519f633c811b0651199e310918a8b63024c019457d8afa1b022d7c5070a0231ea2cbc205013208222c9c01f008200fc19e4333803e0ce4199833e8afb46141bd44fb8aca42fa02dc7150dce016c08e44e58a76150c6024493947a152c5d5448b822e28ba00fcb65003d0fa65bf811717890f6e13582ed0eae) (ReplayFast.packedGroup 6 0x377c0dd92d10fd2054c6a68ced1a59205e156834684af38142bc80df01a603646db8ce91996416c12b8ddf1b1e0a941a347498822205a1e2d30f07891a561e68d6e878b36843a48d2d02a61a5401b804b0e3e2124378861501ee054c09c834f1bee0f0c1e28db6909315d42bb8411102e212470784191147102c70148498512428a23ec4110ca6198432c85750c96382420b93d508f9205e2ba8816878b036c1e28d6e902f50bc35047499b421d541e78db704ca1d2470280df05de1fbe2ba86230c4a16ec70747499b420f3c6db8265009600dc2ba91091c1e16ac3f786f101b61d223f7c15b0e930f446b7469584ca09a46db82fd1c1d185626c85750aee137c2718e091752380a128c04b04d21bc2001cd0b1b42000c0b087d88007094469680030fb10946128803f02021854133804b240e1a543a447d987a635ba3a4d20700a200fc080915b018e09342f085eb05d11a560e180510af207fc0fa81fb19d247546b78d4d019e416c71e9405246d18562ba841122d21044350861381e2173631d848884a30d5c256825106920f246fb45ab88224cec20c858ba496380a256c6610c960ceca1342519a1a05741338d8f043e0c8412886fb0eda0d8a17ec57505f90fee20892c30d41095e048939c8007095c1a6826706c6000c6c7831d1bbd095e1a6876d0e3a1bec1fd801303a204d2001c34d04ce012c2bc836306ce0c6ca138249279e36dc1528e0f01b60bb43ab874907f6095c00185ab0de911f61f08e0287f7099c1a6825087b7168c2d08a7c86b31eac02985e10bd619842ba85790d22097c9878d0b00ee0fec23e84ad075e0e2c6e582e51b1a0d646da8db319da00e46648d2b0552035c0ab8a95152e16941ed44ad8aea28ec580861322a6205c40987d90dd645748208b030dbe2c1a23ec5750af2097c0408d0b261e1eac029847d1bba0b641da8d8b095a30fc9038d2919ce07649c8447d8bc217ac33083af0716228c17243fb8aea15e412f826100ee342c0c4930f0f56014c2f085eb0cc20e8c1d582e507f636246d78ddb007211f41c58b411b662d74676879b198628544248a171a4e340c06b85a50b424f22256ca13046a28e223ec57514764c3c0c48ddb08fa2abc2d18ab288fb342c1d1930f0f562d721fdc5e10bd6342c1d182e5075615d42bc825f00ee1eac029866106960fec1c58b411b6633b43cd8d211a4a32dc67a82a90642283a1fdc3ab07f6287c1ae8a3e87f717842f58d0b07460b9498784ac824315d42bc88a70b1604841fd8d9f04be062403b8b4117ad0fee1fd87ef0b9a45fa090c58b07f6229c3f7847d02420e8c9ab85e10bd61984126834f06920ba45c98d2703f20e2a2c5c3fb0fde173423e812126ae0dc40bf858b069237222c5c8a70fde17341fd837126ae048423e817f1b3e342c2f085eb07460b94256c3a307aa37240f9834b1a510fee09083a3114e1fbc2e6847d0bc217ac2ec85750af215dc5ce8bdf05e6497c17082bd018e093412f8189007a00cc042840b07f612b46498c9d181e27e434a8615247a20243ec858b0a7a31ac6568c8287f7229c3f7847d02424d5c2ba8b4916322e5c6ed8e1906960fec69d8145165d2e5e3f78575195112b62f08121074617ac17081890fde2e7423e9357172e12b49ab812108fa1fbc5cb85e10bb218f422a8459230d2f5e09083a30fde2e7423e93570aea2c2451d8bd726ba2e5a453c12108fa455c8c587ef07464d5c4538a29173a329409083a30fde2e742f085eb0bb2463a453c1210fde0e8c2f085eb0bb22e74453918f85e6527415e48a782421fbc8ab847d074a2c244538b92a3172f5c1d28a78a2af04841d185eb0cc20e0a652ca1b046a36241ae8a8497bf17842f58b9f809e014c1744b9d8bc217ac2ba8799284e0b823f7c12107464d5c2f085eb0cc215d432587ef05c21e6419c47ef82420e8c9ab82f30fdd18a631491570f192e5e6ed93c7069632925c9cab717ae4d5c2bc824926ee2c225aec5e10bd62f7c17247ef8bc217ac330864b0fde0ce495282e08b9b05ec23e812126ae15d42e686df0b7612b43f78ae19bb60d246d645cd8af205ec124847d02424d5c2ba86df0b7612b46ed83491b5a342c929447da6ae1984325847d15c205ec55492a5244a0ce42e68b5d071a2be2570c47d26ae198432582f315524a94912833925be17365c993570cc2192c19c918e88fb15d423e8b9f0b9a04841d193cc8b9b1e648c5447d88fa04841d193570bc217ac2ba86df095a0b843cc925288fb15d423e940b173d11f62cf847c824304845c98ae1173e15d45cb8b9d0b46173417e847d88fa462e5c993570bd619842ec864b2315463e8d98af888fb11f45c945cd8aea04845cb8b930b462b845cf847d0b992b8609093570cc217642ba85790c9605ec36f8aa9095a16ec70083c9079617343668ae11bea37146c1824506760aac042942119aa11649eb518b85760ce4554922115f1342e2ba857904f2097a5a0cb4100a6342a500ca011ac9342e2f085eb0776463c5a04bdf9b6649725a0c66125f5229e1ae8bde9147342c3cdc03f0af215dc04c810300651cc6a2f93fb12d90d662f085eb05c238040c4c5750af209f412f4121a6ae1e6c0c48ddd024205ec57086610aea15e42bb864b06721fbc355824526be367a090c1210cc24822090d3571b92484c2f085eb0cc2)) (q (ReplayFast.packedGroup 6 0x3bc1e8821d27320f2c1e98dcd03da0c6c6fb8db702ca34b423e834b275503f607d80fd08b2332a07ec0fb0006343409c80a51a9a03ec0018d0d0ca6197c2f585d91c12158c0c48d6f01fa13dc1e98ddf1b6e0afc0d982ab12f108de027879a8313136426e8e0302eb15d42bb88c0827310d4a1040fb9c0a000c68686530cbe198432585650ac235bc7049441102203ea07ec16f007e014408091d503e6038c10e40fb8bd21764262932f0a72009c0bd8469245a441a001c003199603ec6b78e0b08b2159470240fb81fa17842f583cb01f648ac9e982e081f70f2c0018ccb007a03f408a85e10cbe17ac33085790aee03ec029813905ca02440f9928a81f703f4653400381f6000c0dd8dde827317842f593d3245607c40f782e481fb0f4c07d80031ade06dc6ef40fb82ea373408a827104da36dc2568d8e800703ec70281751b9a05740018d2d01ee0af408e871701fa1cfc12b40fd81ee012470281751b9a057401b85750aee1c4438b871d0dee104435084151c06103426c8139069a06246d0400381f638140ba8dcd02ba00dc02880fd058a1c5c1e2856b19d2011c378873b0b06363c19091df023a353407a8013046e162c66582a9000636da2c5c5790aee00f42d8458381f638141e2803701fa05d46e6815d0ad633a402386f10dfe0b1438b8051022a17842f585790aee010425685830636047407a800d01f200cc6a68093199602a415287ab05c5160e0ba8115095a36dc0238dcd02ba00dc2bc93cf0492383c15294008ad70b1438b805102ea37340ae85831b1e01046768d4d01f215ac08e4583858a1c5c2c18db701f638141e280fd00a205d46e6815d006e0c848ef811d1a9a001c0098ced0de200f439d8ccb055208da2c1c05102ea37340ae8115095a363c19091df023a353407a88a719d90f1606f80dd0fb236da162c0fb1c0a1cfc162825781be034c12b8db719d20b2c6d042c5806e03ec70280fd02ea37340ae86f7009636840ba8dcd058a0d046c7832110450b1608a86610aea192c3cc833c81fb104421084150b16382207dc175058a03ec6a680f902ea37340ae82bd023a1c4c39983c51ade03f46db80db28e903f60ba8115095a03ec6a680f91b9a057415e811d0e321dd438b873f01fa15d41b482fd1a16383c994863b0a1316b45a143c587a6160c6c780fb1a9a03e40ba8dcd02ba0af408e87170e0636dc1e28ccb055214222c1c0fb1a9a03e40ba8dcd02ba0af408e87190eea045425683411b6e368488d8349079637da284c08d01ae02a215ec1750ad6373207dc1751b9a15ac0ba81150cc2192c07d833d078a37340018d8f199617ac2ec8db7057a0aa44b740fb81f635bc1e28ccb0b0605d46e680fd02ba00dc2ba85790a124f3c12483411c1e0a946d092d100961bc44c885a5131d160e06b83d31b6d03ee0ba8dcd02ba045407d80db01aa033c6db8ccb19d212b401e804f19da30fc696861503a21e8a07dc1751b9a03f407d856b863e377a07ec57504c209d41388e0f1b6e18e42df40fb82ea37340ae80fb042e075c6fb81c301fa1c043ab856b079205d408a86610c960cf46c78dcd02ba36dc2c185ab2616332a2d5c037055202a4968887b001e1c1437845838bd617641e282bc8ad705d408a8579095a36dc2848249054a0bb2284c175058b0454330864b067503f60ba8dcd02ba1dc438a8369023a048c28380f71c124ba469640fb82ea3734658856b0e6a0b146c780fd063603ea07ec1751b9a04542568db704e2057401b85750af215dc9e782471c1e021497388a281f705d46e681150ad632c41628d8f095a36dc13887350ee21ccc389815d006e0474091836906c6001c07b80fd01f61a2c33686f51a5a1fac28485ab0fea1a92162c7350ee21ccc39d871302ba00dc13683210b0604741b48363000e004c07e80fb0d1619b437a823704761be42fe87c9058905d62ba874902ea36dc1e88d6f02b61fa43f787350d2a442470747ef81b6085c1e381d71bed1a560ba8db704e60f446b780db02b61fbc01b88490de905d60ba86950fd31d240da8ccb078b1164705417582ea0f1438985790fd2332c01e809320b6363c6ef8323079a35bc0ad811d01ea03dc8ad80511a591fa61e286ff0fd2205c674808b01520a949528d8f055a377a40bc81702ea0f14389804f01320f346b7815b023a03d407b915b1a5a229e03a81f9028d1fa606a869482eb285c6b783c50dfe35340ba8ccb035e1fa41e68db68fd3035c45387e8942f35340ad8a1e82eb35340ba8a168fdf012c3f74175879a36dc0ba8a1f9bbe03e41e287130362047418d832327ca363a0bac1750e9203b401e83c50e76057c0a98e091a5a10d488f83ed1b420a046c78ddf054e0d1a50bcd4d01f20f143898d6f27e6056c08e881786364f946c783231bbd1fbe9878da08e930f1439d8037261e36840258257102e36dc13283d11ade056c70287ef0e924792453c579054a0aa49578d8e902f1a5440b8ce9114e332c1e286ff036a019a453c57920b6363c9878da1078a1cec3898ddf06460d1c152939d0126353407c81b1023a056c34a4817878a1cec9878da104ae1c4c02788a71b1e0f346b7815b102e00f4048915b01ea377c19181b70239205e9878da1078a1cec12b88a71b1e332c40b8dde914f013c14283c50dfe15e402093e5048a416c18d82a51996) (q (ReplayFast.packedGroup 6 0x13dc7fc86a107a219842f583830d1a278462e8bc3030e355a346d3e31c5914264d08253135d041633680bf0df2000c2848453020914261e883d30c96010c2f586610bb215e428484cb08be047c9f782bf010a1a32284c6610c960cec3818c3f0182142468c47038bd617642bc8247049248ac1fc82be8a1337d46e285eb0bb20aec6cc8db3054e33540dd896e818315d43ac8509018102fe37c866d017e000c3818cf1104a114c6778cd719e6178433085d90c960f4c1e88ce7067618f4672831f16951c0e6788cf308a6117c39a8cb319b61c140d98ce68df3000c33686f908664b0c2f085eb07960b9237cc00308664b0c33685e10bd6013c071870302ee45e413e86f88e07000c33687150e9215dca1586530bc2197c32584d10a621dc491581f703e61c0a3b8c00308661e423a4c0e3009e10cc9618577285617a42f585d902de132c8bc846b1b660a0c15d47158cda038c0018433257d1be61e582e08ad735ac6ae82cb1abe087c07a8cf90bd619843258d1d069e4c546b3833f07061c4439c8323068e04741c98aec87f315e42bb804f012200cc143c65f0cc207cc0f78112818315d45a28758817f000c06080bf050e000c1fc811f085e15d43da857728561be21fcc57500061ed41fc856a8e0b04144fd46f9820a27ec71184731c31160e415884104a6209a1fcc00307f2197c229864b09a2160c21781770aea1ed432984fd0a3119c60458ee08b0710bc077817708aa114c2c18051016e010c8ea92ef028a154a1fcc00308aa15d43da80b700860fe402881010ce2475234ac47719990fe600192310aea1ed422986a10bd2197c293865309f214f44ec42878aea1ed423b8d72817f030405f800307f210cc2ba85c1016e17842f5828704650fe62138e190aea270c4e085a3138d02fe060800307f202fc2f080b70bd60f2c34a8d0b05d11a5605b85e10bd60b92338c6950ca6197c91884f28c73054c446455387e608722a8c5750aa102fe6bb84551976022c06680ab0dfa1c1c05f45518c7243621fcc0c108f215440018d7f07ee15dc4e085530b3e10cc89783f91391154e2ba89c3138217842ec8d83194216844e28d0b0c79154606080030ce203a422f83f307ee194c2f085e90cbe149c4df8551137a13f410e853f03ea1b6409045518bd2197c29389bf0ca6178438285510aa604844ae81f50db119c600180c107ee11e437c8715104a194c32f84f30d2a19c239ac4cb16791c562f485d908d51be62f484790bb211ac00183f70bc202dc416804323aa1be4329865f0c96198441287151aaa204427989bf137a07842a8895d024246c436c4715800620941fb86530cbe13cc26e89bc8df30fdc329865f2462040427c86718d4226f22d8ce2909c234da2d5cafb162e0e54546423384fa0b8a060c003018208cc20b845f1afd105e69e8cbb0366359a119c0c1000616ac20b85b10996047ca0a80b7046643ba2d8c003084e16c433881b1035e3312338ccb50366341a2d8ccb9019a00d4001841708a635440238d4f08e616c467b81bb1a9116c66a784531aa220946aa84210ca6197c2ba8577099650aca0a8d5b09f2346c0ac84e117e616c45fa4417a30a105a082c5e10bb2041220bc3f30cbe17a429680b70086176423580ef082e48c4244821d0dba19c41f686f88ce3194c32f86610cb2192c03791d523b605148a044178bb217a423580ef023e0fcc2ba87b50cbe011c05b80430c961344338806f04c2475407a81010e2a355465c8d4f1a36105c01a80cd02b21ba438e92ab23a51c560238e1719a638a469b8035019a105c0ec8159235e474a338c65f0bb217a423580ef07e615d43da852d00860fb404393d51aae385c7148d3709c219c4488818711950fce021865f01060204036807b02ee0fcc08f45ab818216aa1f9c9d50cbe192c1f984d102de50fc09446718bd619841c445ab800611542d5923108be387c2b08e288b5716ac6ab8d17036237c22d5c45f000503062d5866d0ce2162c2ba800308aa1ed422f870501811c361e586d88e0b385c2718d368183345c70f8d3703ce1f54391870d018119c600186530bc217a432f85d90c9619c42939185023e1344235817701de08742c181f10e071b6437cc1210ca6197c2ba87b509fa46748cb4671800615d422987b50ad6000c41285750f6a197c32984f30d2a1a845f98bf50ce2168437c8bf68ce3000c412865f0ca615d43da84f317e6114c2bb8703086644bc5fd83f98ce20fe2381ce230ac238aa37cc57517ea2fcc5fc866b0b460fe436f8bfa8d431a8426e84df1a5d1a8670a84e31a691a560b4926e8cdb000c3368d7f104a4fe22c5c0510212162a336c4531afd18560bb821c884f109c98445bf81d208722d8c5a10b4e1e9a2d5c003020616c42658d7f0b5610bc07785e90cbe149c9188e290aea1ed419a8e1708ee13745f884890dba46722d5c1030b62132c2ba87b50ad616aa2d8c11f010604aa2d5d2310cbe194c2ba87b509e6040c02185d91c52385c26e88dd2602456a2d2c25f1b55160e0f6821c8ad711d423b8e1088fb10ac92544118ca6197c028805509f110360279250878b05cca2342c58202456a15ed41f220d095e1b9834f13350626262853881fb18d42dd40fb8c961b32001ce0b0006343407d80fd0206510422c82371c12332c6748563006a011c0668d6f02de) (ReplayFast.packedGroup 6 0x8e4152939c8317019c1e180fd01ba019c14382cb1b4a379c2bc905b1b2601746e8831d25da1cec3b78781059a37e207ec0671a16033c07e818b047633ac0018067020a33cc2bc905b19be15ec6708585079e33bc679857519ca1a8c647418b819e03f411d8ceb0006019c0828cf30af2416c66f857b007a032c2ba8435031633646858ce10b0a24d40d18ce5069a2e2a0c5c4350006033c07e823b19d60f5c033810519e615e482d8cdf0af600f4065805102da068c0438ce504f233842c2818b0f2a1b1a0c5c21f00c2017c3a687410f1e0954976835d0b6901f602e806100f903f607e8067023f0bcc2c740fd809e00f4048915b00ce0b2c082857920b60164330857501fa0b343ee818b0476047c0c68d851a8236446c6858514760dcc6c5411f81ea000c2f4865f0aea346c6908d231a5e351c22c821f07ae464c51d852d023e1d1a11dc5750aee0cc20c6c003031615ec04880672302013c01e915b0596194c32f86610aea192c1628145102251c40ba812127fe063467f823b1a1d063604891810ca651c409086610c96197c40880030af6070c027803d22b603d41658575031a0c8c6cf8de3047746442c28c7e831b017402f811d0e221c5c394873f25da08ec6a1800f232206320c5c06701220b3407e804f007a456c07a82cb020a15e482d805d00be34ec6d68d5b1b3238041628d190352062c08e87110df608c41e78ae0831734642bc905b1b320c8c6fa411f800600ec2ba821f0af61b940c58c7e820b10dc2a840fd80ce0244027803d22b615e482d80f508b203f203ec07d026d03f603382cb00ba017c6cb8dab1aae087c0e282cd1bfa0d3c05fc74b026901f6391879d07f9019e06d80dd0e6a36ec22c8dc08007000c05f806700fa08f439a407d817e047c0ad800300fa209491880fd07b24f0410b800300fa209405f91ab094e047c1ec8cd307e6355c02181051a6e014467681d519e104160e880be82030984139826f020103f605f800300fa2094918873301fa4f0422a85651c3d03f6001807d2356129c08f80bf0e264c1c41280fd002a0414128858b1a6d0946001807d104a355a082c00300fa209466940fd8dfe1c4c8b880aa80cf0f64001807d104a46ac25380bf023e334c06a84271c2e019c07e8d5680cf02fc001807d104a0f6466980d5086217642f4846b0aa238b408f815b006e041420c85a719e2019c38086ff25ce094413a8dab261e375a2d3c00300fa209421885d90bd20f6423585511c5a334c08f91ab094e02fc021804f059633b46d593b71a6d0fce06a80fda60e49c407e43d9817e1594001807d08aa209470f423d88aa01f44128771017d047e001807d2462209468b4105800601f441292311a2e000c03e8825017e06dc6f841018bd617642bc92911b0d03f60d59462811b03e411e407d817e000c03e84531c3501f605f874900fa334c0dc8df080fb1d6403e80898aea03f203ec7590e9215d42bc808900fa03c412f808c811302fc336816300061d64217865f0c96047c26887490aea15e4082873507b2097c1308cd31b8202249ea8ff90e2a4f6c3d182370e09022605f87490eb2000c217866d0c960f6466985750f320fcc2bc825f04c20204082873502c6197c08f84d10086040416281470112031c055879b0df90f660828749011b334c6cd80bf0e921cd4336816300061d64217865f0c96047c26880430aea15e401a87d927aa3fe438a86f90de21ffc37f82a50156019c044808d07b2456c092810304924a021ecc04f19e1041633687490aea342c1ec805100aa104441d88391066351c08284e10b4e1fa466643d99a16000c3ac842f023e1d2402183d919a61fa668580bf0cda058c0018759085e197c325811f09a215d401a80d50fb24f547fc87150df21bc437f80ab00ce023467882371aad1f6605f80d5006a058c0018043058a022405586ff1c5a36ac21282508dfb1bf48d043d98cbe15e413083d913aa091a3d1c0350ffe1bd415282a90e021eaca318d408f3715d402680470f6a33aa382c0350dea1ffc38082a50552019c3d58cde8dfb000c2ba87b50e2919b60018759085e197c325811f09a21d2405f8cd101aa1e8c37e87070cda33bc06a89f3038607343cd466d8eb2000c21787050cbe192c08f84d10e92334405f80d50f461bfc399804f01ce08dc6aa87d90fd2054433687eb851245e23f4d13b017d1f660e181c50f37481c69a47058cbe192c0018759085e047c268874919a202fc06a87a30dfe109c01a8e2b0e0a1c5494a8da90f3609423d1c0ab00ce023467782371aa91e6e66885eb0bb215d43369407058237b46ca82ad12f91c163ac874919a2109c38a8e2b1c2a013405f80d5006a000c217865f0c96047c268804300a61e8c67780e7046e0b2c6aa8dbf011a09cc05587050e024e9c3cd89d48f47035401a85750af2019c380825f0f37098413d866d25cd109e21380028ee3037470f42c580a20b123acd3d1017d1d2600180bf08aa4f4239ac0db01aa3302382c7050de21bfc0558cd28e2b4d6c70a84251c311c160b181551a691be6026804b1b451a362d88e168cdb058c2a9c1611ba90fce01c803519790a1e06e8b98820b38ac87d8e18817f000c33686f9017e0414071804f008615e42bb83f32462154c14380c700650fce1f980e3043a194c2f4865f0aea149c0fb81f303de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1e45f89091296045c46b427f8cd6445213cc53f11f5095e29f854911bd09564778555125d0946452823d8a7e225a056c2f32749016e14986070f790166029804f0be21794174400b8016015e42e855910b1002e2ae855f11b9002606b82a90e1e1d0c39e87890e021b1c00880ac800f015c0058009000e001402c83230376016c9b14239831e0c5c96b41a38c4a108c8f2418d83be38f20b3d27f003e50e207dc5cf1411034e1908f5480bf14f44d5405d971a14e2009c06700ba34740098d3101be0f4c69240138026116402f40618bb203ea02fcd3700bb004c02f805d08b236cc030807c80bb0174069805f228208ec329865f09f903f61a6945c81a703f4069805f00ba004c00183e50cbe19842bc864b099a04740ba8e291c2e16c40b3905b020a0ce471693ef047a309a0b3c05d01fa000c1f2864b0cbe13340698013019601f42ec85eb057600f4330864b02ce0cec381416782de504410e93d3194d03f6009845900bd034e1e8805c80fb37040688cf080bf017c030c3d300b9017e02f805d002600f403e83f92565017e009805d00be018408180cb004e441c069817b0bb217a400183e508ca194c32f86610c96204429c40d381960184013910702de049410e83d302f6194c2f085eb0bb20aec03e93cf03ee18f436c86e080c305bc33085790c960184094807d20b60ce202fc05d0026017c03083cd00fb506467180d31b75017ea03805d0026032c2f58027079a442a02ec01300ce032c00183e50ca617a432f85eb0cc217642bc80fd00ba34f40c68d7701a6037c66e8d61009e024416580611b66416c6af811308ca0a946ae8d67071201f49d88d7b00be0a149e29131094e0fbc6c182cd085a35ac6b984f906e60d3c2708b5680bf359c9358a0115da0e5c4c3405d80ce004c02e81671aed0176009806700ba017c2bc81a281fb004c033805d00be15e407e818d1aee068e06980df19ba3584030823720b60b342b540fd81fa0636033801302cf11646bf40fd80ce34f400985eb0cc235dc06980df19ba35841658db31abe05ec6b38389059a35ac1a7837316b501f60338d5d0596357c10f86610c960c6c19c90790e72068c1e18d6a80c300f42bc85770819004e07e80d7031a08e408e8175002636e469280d71b7e138400183d7019a338c0338d610196194c2f08061046e05bc6a2821d01fe070c0fb816700f9018606b80cd19c6019c6b080cb00060f9432f864b09a634048e289cd035e35140f791a6802703f4066806704a2004c68583cd1a3a33746af834f059a35aa009c25101fa0334033801305960f3466e401384a208e4082818d023a05d4033805d00c2017c0018255079a35ec6af8ca11ae60f5c270840122721e8400993e084ab094403383cd1a39094611c8105031a04740ba80671a1609441e98d650aea35ec6c18ca10d462e52128cd0b07a6280208ec6530cbe047427c423d80064bfc25785071a324fc42bd8c66847308e407e418d81fa063411cc0d900ce35dc06b83d31b75063621a818d0476194c32f84fd25dd063621a80fd01ae019c06585cd1ac1047621493d481fb03f46668067197608ec08e418b82de087207eccb70006194c32f83f707ae03f465a80f709c613f40c5818d047232cc0f3847700f908e606591a6831b062c271800307ae194c32f86610c9632e440881dd00fa14f4530418b89c6000c1eb83f700ce32ec32985e1038601f434a8cb303ee059e36c8549024103f665b80fd00ce32ec0c5811d999e037c1e98cc081fb03f466780df1982019c1e98cba81fb03f465980d11982041466a8cb307ee194c32f857508ee13f45f98bf50b4218ec5fb40fd80ce32ec0b7800307ae32dc06586530bc208dc65c80ff01fa01f42a4821d024207dc36c40fd846e077465c406780c2000c06a80cf00ce03f49fe8cb3020a0b2c66a8cbf047633341eb8585023a32dc0b38cb901fe07140c5840126064f720c5c23b09c633320b3c003047633341eb8237196a074427187fd0fa9047606a80fd00ce4ff40828cd5019e32cc1658cbf047633342c28167009e33b408e4167800615d4020818b1265047607e80d500ce033c65982cb197e4ff40828cd5047633342c2804f0006194c32f85eb0cc215d465c811d007e059c662838914760dcc66481ff220613cc18281cb04fe29cc0c5c57b1979047606a80fd00ce033c65993fd197232d40d482cb197e041466a85eb0cc2192c6628389023a009c0c58cc903fe47b42568339187e072c4ab418b8aea0dcc51d85850476333208ec2cb197e041466a804f0aea0b346648373039220a451d895b22b616140a28175199903f603380dd00ba000c2ba8579007a416c07e82871b26013c04882cb1bce456c6d280f5031615ec711818d047a08e416282cd023a34446fc871906461dd43c08dd123d6386a11ec57920b6364c9d98d11068e0a942c7423981ba03f46988067050e0b2c6d28de70bd619846a88389035a0b3412b8df8831b037407e857900ce416c6c982870596369410f804f007a02448ad80f500ba017c39c873f0e2e0474698931503460d346fc83c31ba104766f3803d0239062e06e857900ce416c07e8d93050e0b2c6d2821f009e00f4048915b01ea379c02e818b1bf2063439c873f0e2e068c698811d8b160b149ff8d11064604720d1c05f069e4c520c6c21f00be) (ReplayFast.packedGroup 6 0xdc01a8e3e82cf05cc25f816686531a24282936c864b099c1a6836705634a8c09d42af85e6497c16191450aad023662382350cee17f4185828f071a02342b887630f921f4c87c875106f60ac40d789d6811b0d6462385fd054a315c1b8890b241e0e34147830b046a19dc2fe8809100e20048d4874f0ec243e42c082af220a0ac4192832906f6107c13881af02ba02321acc6df18e501e6184835d00f10d0e015802f03490ce600f8338850f02648cf81a484f3007c189833e84af12e431f84b284ab181c15c82bf0446091a128c3c7242108f61a58784830700ec20d91f881a7060c8a640ad8be211a203cc67724b501de08d85071ebd010e02185cc80eb0c7c79a407386460c84743405b8a4a0692021c31d01a5010624b852e807f007c878403d8bbe11a200dc0490c710066143825700320ff4334801b07e600f44578253119249342d38892807b0a1c01e8549115500f600d801900ea01cc03b8079007a208401e924d0032006c1cf83fd050e094c414403d850e0ff4129803d249a1524462403d80320ff433482870d0a0fcc2b686af2082201c01f80410fda123c40491a928aa006c01e8253054a223c44e83d9053a186c1d782fb05c209341ac85d280830ff41ab83f300320a1c3578685003615b401e85ff0cd20c1c1a18593101e185c448403f87fa0fcc00c82872082201c3d786af0d0a006c2b6803d0cd21af412b91770d524c4c01f87ed060e01042c98681113622542d9823c808301d403b836f003e526201fc03f008612ac2548f4c807b43ac1cd835d06124d6200dc257003602b4440401b80320ff400d924d015a21e440e923d100e1d84a6e887c80370ff414380ad0081006601e801900b6006c2d888828083147c43f403d803200f40208c991111006600c89470b6a228412b8907050e01d401e804100ee0944469829d06de0f0c13c861b05f649742e9825484f322ec49e87bf127109461b884188037181401e8043088214d423640198032095c49b88ff050e01d4039807700f2109c14e83af16be14fc495401984ae0a1c3678019003609e422a824f04a1115633582870d0a17f401f803d008201dc03c86df066e11542e283570c1e16b498f9283054e0aa474b44558dbe493422a42799126541c13c401b8032095c01f8041003652f408d86e5115d006e12b882f046a0c6c00c825700ea01dc1b78075007e010403c851b0a0e3cc4827831f208d006600c889f046a006444f825700360e6441f401b920a00fc02086c71e510066143803f00360064020924d2a0e20fc19b88d1034a24b41c988b9078e0e9c0c38fca8dcb23fc05688810f7e1b7c48146c7823620fa34ac2e5228e0b0a2dac5b5050d19b602491b48b6b22ec129924d11a516c629f82868a3f094c43e43fd850e152447543f3850e15244704257850e1b3c039803d008601e42d886e105f6186c8db860107fa0fcc2cf863d04ae16d4494853108824a4a12bc2870b46095c2a488e284af186c2ba851f04ae0a1a2dac695050d0ff6039803d008601e44758555125a14c4220929308cd0fce2d883fd07e619a4342866d0d4a13fc2da46958aaa2382336c669240916d601f8043099e14c412b43fd8a9223ba143c28707fa16d437085b180ea00fc02180790cf614dc2d845cd9e920c8c84b45b5850e0ff430d81210a3e23cc29e89308b63133c9a484d48b4f0c241ae89188a3f14c460b85d287fb147c24a85b107fa236c29d88de87fb147c32a85b128e20ff22b5c5050d121aa228fc51f0b6215ac03a803f008601e4269851928f20ff442a451f8db6169c2b5864728e221b442a88630bf6483440487b70a3e1b7443445b1807e010c2d88531099d16c603a807915c614622d3c56b10e223bca3c8543124115ae00c801b038615ac2ccd16f033915ae1db949721ba00fc03a80790a3201cc0e1821d007a15ac1078541125a243c282858b9e3e39cc0d78fb48ad7150441a455d83ba3aba2a8cfe706464002296c66309a9145e323865509a9140e33184d289c33ec493b8f7c87fb14f42a5885e859b3c84a2b8fb6850f0b341fe8286881b391c78b81ab1e110ff616683fd081a234445c88eb0dba29f403a807300f211ec28d8489076e13841d2886d28f2150c48e44e1807e010c85d90bf095e3d5a206c6dd059a0ff42068455919e045c45b440d859a0ff42068807145a1b6c20cc8bb022e234a206c3fd0f5e10642d6840c884f109c459440d8f5e10341db8427103222d2213c117119910668808683242d103634385a922010ff603a8079120a232436d86dd0a36241c481840d100e200487c88c9120e22bc18684190cd201d400d80ad11020a3c91d837510b6533ca3c8901029623dc34c850507fa0d2c7d04419807a01041ca8c99110110362fb9341105d0ff6186868b0c421da43d794350d4e1aa4480859f0a0a166447b824d28f20d441d2885a859b45bc16643f38bf617fc44243ef8cd24dfa1ecc8b1112e0d7449643c3917622841ae8946859b252c4848075007e01dc03c88bf249a0dbc452835d059a249428b85030ff23d1a166c8bf1296242492688a506ba01dc03a836f075e0a741e182cd007e00f442287f91c8a0e1c7a081ed03723c521e1c8bf1296242492688a506ba01dc03a836f075e00fc00d814710ea1fe47a181e91df90b3603a80792412195c331851b09ed)) (q (ReplayFast.packedGroup 6 0x20fa422c30f06222114a3c8871937221b62a489aa8623195c4229471062121a63a0846881a717dc06948638a76217e2a189be87df17dc1f747fd933a26842a789a286230c4442f83a7061e282c08b89d70cc62b7c5068a050ffa4da429985dd0a4d0c4642f83a7108e0c44431898486230c4418986610cba1d0494f486390be0e9c505811713ae1b7c5068669061e0c1c14792c90bfe15f40be830f21ba28143fe485f935221562a4899c908b211442a885f07520e961d289a890bf25b41d3895890b71b744b348558746212632b8c4e908b0c3c32b895b13360eac41fd217137119fe0d2867f006520ae415839510851b9e87c90e1061a0e9c37345738c3e15ca41cc4950a1a134a182c04f060920d601b93bc906703dca16482f945e0d7453e48299d7e3eb40e68f66902f00a440b42298452097a413c131237607140e68ec4904b1cc45214821904214fc2a28ac690432b3c29d8acc903b165c0d24817804e0c623d2cc3715821e945b9481580a609f4043480f877206823f9c70f0fe5201629f854516491eb659b853b165d172e2e58e6d200e06ec78c45cb8f5a06dc2e547ff96060e9c57a47fd93de26c41d389a28ff70ab43fcc57b0eb91fde23d898a8fe741341548e908e2b0aa4749432b8e2a3b6c1548e38811b2c8c562808d17750b9e195854d05cd0cae19585450a7e29823f7c5df0bae2e7a3f6c54b0a8e2ff23f1c7e314aa150c53547e38a9a44fa3edd19d23311f5e80e857b20291f4e2a4853f0a9a29223e8d43b287e06923dec2d723a217ca3d8d04b211e0c847a547ad92863d2a3b2c31104891d763ae8ad90a922aea3aec75d142a152c55d475d8dba1b6c56b8ad50cd2529c40487b70fb62b4c4c68abb12262b42385c49d0df91ac622287bc8b0f199426683e50005136e34487d70f5e498c2c384db0d491aa61cc8ab6846b493412786db046a274459b4681862e063c1c24677852e43ca2e6d091214a0d2483445cb9e3206e472445b39e963d041a48f368aff0d7434586a88adb06ec73442358db608d41278815190508d611a86db049e3fd211ac2350db615b42bf86df173515fe385822f0db626a433b85f50b5a15fc3e887b10b661fc45bb45b38db6093c5c48677091e046c3b2456d8cee15b411a831b0db616cc35885cb045e1a043f8875d18a6438c24785cd0f5a1d9628384b48ebb457c1758607052e0b0436d81210d6a1d7432786cd0fc6182c995475da2be0f2490845cb8d160d742e582350b661b6c36f8ac28b671a2c1ae870b045e093c36d86df0b651c2e179915e846b093c36d8765046a320c64589ef07321c2c36f8c868b67172c64342358eca1b6c3e98309046a326c1ae868b0db627e41cc87f113f20c6c623811b0eba34149e28dc6846b1fc433b856d0fa61ac411a848f0b66141c1ae868b270116ce36d8f60846b1d9411a87d30db631541ae868b0dbe16ca3e9c6db03351d9636d8ae90db62aa436d8ad90db61d9436f8ae48ecb4a5c3fd87b70e122afa385c5ad0ae21f4c3b28079171116ce2e58c52850b0a0c144833c8347541426840bf850a0a0415c40bb872216ca007c273034500361328ac90e1602ec006800f017d190e0b984c928d108c63218376802f012c00b82308fd3086c10c80868fbb10fc1f147d9806a00e401d80371e66390422f8f2c8cf319d45e046458b6219e424686448567024407082b3220d1bee049819c858b076c0ab834b0df64a8c88d401980320b12182c01906091f3600c8b408f93006497a43f980320fe23dfc0190f991ef600c88868423006410847a380324b623d0c01912991e7600c89d48b3b00642ce479b803253523cac019193d1e3e00c90fc8f1300648b2477980324c423b8c01927191da600c916687db00641f644c78032131a289c0190a251d8e00c93ba8eb300649a1475180324a3a3a7c01923b11d3600c91d685ef006417b474b8032475217fc01905fd1d2600c918c860700641814747803220123a1c01921b51d0600c91628e7f00648b5473d8032456a39cc0190fed1cd600c911e8e5300648874033803200ca043c019010d1c6635d86b903411c5615582a71c691c3e15582a71cf51c165558abd072e25d2381c65f1532000a380c3530b9a1fca37ec6b729411bee0ab813481cb03945b246f38d362f52000c1b7000110660bb84188dcb0c3c63b45898cc62502093c66b024d059e32d816688ab19a42c4426381f21152003c2ad000d08c6131823085230efc1484667876e199a363c0cd13e502ae1db80aa8d5f007c90f4365803e0d9219fc01f067d0cee00f833a8d030c0495b467b8d0e23f231fc5e525b518e600f92cc88ff141c23f46178cf249d22fec66b26c1173633793548b9719ac98f41838076312a055c2932311004637987010156001400881828b8b2d3c7138ae9141652f464d45b5873e0e6c4cc45b38dd61de4185933d0b960dd22d8c67924f9169e0e38eb88b271a74a28458180da015402880710c8e193433d94d8896712cc28fc8770a9623d225fc8d5117a094c4a444b984a6213a259c5490a9a2162255c253118d12a632384f888ab06c444c433d803e0cf2201c4030a0e1404533440394ae141452e409ba3a20324244809b0c36100a213c5490a7a29c220cd0ef0a310ff60e2813687e700d406686e887b319a43398c388787106c21190c886b3) (ReplayFast.packedGroup 6 0x1fe400a87328e03192c38144919142226423d8b0f17e62ffc6058c0909221c0244cc89921323e9c1a6906c91432e445c587a9171d226644c8f9b06923e4a44cc34b069e418a44bca7714ea1ea453941c5838e0712449c5ad14f514b6327852c8f9f12ec261881902f21adc1b780850a321a6ca0b87cf0815005638980148e7b044c39e47cf8aee1f3a447c1d51d8d22260428518910b51c495941238396221200ac0150245221e0ea8eac910b07447b6401b8092006a270c8190c42479a0e2c4e1038a3af40f28f6483a7072c7b3412383a6048a3cfc15b0f3d20ce04c83fe905309cc135827109064122240c483090120162bc866481fb03fc07e448386822222240c26d04ea40fa1b4c2a70eb9033e136832106d101a601c857b083e4f0a00dc04d00963e42008c48108f2449c03480cf02a6120c00d80111efd0576024815c8faf1f5c7f541d383a63e241918f988aa3154418f83211fd11fe63fc8f4904de3c9a3fcc26d04ea3cd20e9c31f06423e2a0aec0471d5d02a613a80a882a705740ad81531ef1073e4438884819f3c748938f151df638fc7918f1b02ae033a0e3c1c5038e074c0e78eac819f09d400840cd819e3b240668e668f3f05840aa8efc87830f041044787809e038404340d590f220a2067c0d5019e38da314c5f70cd218a2142c01f050a44342e1459182b616421b4c15d264e0da204ec29f013a0b8a162cf45058a3c023b9c5c317b6021a3b7ce5905563e7a38bc2290f320cfa388c69d0f311bfe154875c8c930aa43fc463781a2035c719459182be054c7c144eb82aa058c78144839caa39bc20f801a860700ec1b4876f0ee61e1c2c886f6858b3c2c07c8f568153109465740058dfe0014054417f82da052a07cc0ff058901a6791801b1f0d007635a86b900d200746bc888f1b0214e425384c5098233ec6b8841b01f2347c0bf84830a8214f4181448382fe01a400e8d791b02223c35c86b50a72131467d80f91a3e13046b8841b094e13ac2a6854906071f54a0487231aea1e7c02a842b23361adc35a850f0dc2188c181848301be358a275c6b90d6e1aec35a89ef179e32341cb8d6881f303e40bfc4d9233503e6034801d1af2360444786b90d6a14e42608d71094e05fc29e80f882ff01a400e8d79111e1ae435b817f18c213ac6ba8471180d05fe034801d1af2360444786b90d6a14e42608d71094e152407cd4091aea13ac8cd401d8d721adc35a880502b6158c2b286371c3a14e425384c11c0e00746a981a901f24c1c97887111c261c7406588331a6613ac4ec853f13c9032e2a2853b13dd00762b286370ac6387435c86b50a72130470385ed0bb611a425388050d76068404981c3034a00b407a81091a6619246e9817f003a06dc6f4401d8092056c01b92f1002a0074709871701960d3437b8da7083e422471246498d6e178c2ed86b5079e05e4370863d1bd210e40db8648900b1ae435a85630aca18dc70e81891a251eb640287ac8c93146428d84d9094e1f5493c80148c6f1594710417f8d6e1ad413882751b7a389431b86e080d3466c0bf806909b2224c35c86b51be64a646f784eb1bca11c429c84a7098250246f0417f8d6e1ad4370865d1132196c3288a83112e0f4c32483d106761adc2f785e30bb61aec35a863d1142503c14182bb02fe1ae435d889e9143197419d86b90d6e17bc2ed86bb0d6a0afc0bf889f8a7e152444ed1171805226603483d3240e192444b865b0ca22a0c1e886b70cba178c2ed86b504364e9c043833905062262324c6b70bc6176c35a8649113318f437043cd879a0ce482d82b5005251fa324c65b0ca210e421684f280d301a4328865b09fa13dc21588970d721adc2f785ed0bc6176c35a83d3113214e410884c108d21b8431e85b9128a102c015910a80d3194432d84fd09ee10ac44b84d911260f4c1e583d10c9201a4264851a80d334e46ec8dff1b863834024815704e207a41a580df00d23132324c65b0ca213dc1e984fd0856225c54186b70bda178c2ed86490d6a1b8428d863d09aa1ed42dc9393010d226e18f823c91331ae42f685db0d6a14e4260922c912f196c328816902ee13da44ac541167d224e35c86b70d761ad444a853d0a922f3c646889313dd225635c86bb112a14fc5b18ba5074e0f2c6fd48958d6e1aec5d886b51846272c449c3971bd122462ec85e908d1223e2b08d7c911b39cc0d98fb491132224446827304ca4192446c88920b209a4839488984ce09d4138905e910f09a413a8ff0910b3fdc133900491070c7c191904281f703ec4db42c9842210e490140cb869a0d2c06780dd01b61164065906d21060b2c77740cb88b20d3406780dd01b6220c0658ee305923b7a441cdbd0592369a065c0cb08a211648838609069a037406d8067058e0b6482e436381c236cc14a910a847b054c1a5823d25460d8a440d241006521fe18b85888eef07240dc877690fb4e6c1d892b08e0315bc2d4870090f714fc11a440d8db654344f741cd836206cc71f41c9a37210320e3cf6b1f62073476141c5838a077c0e481db1d5d071627081c7038a3ad243cc1cb0abb21e40f0855c90f33af40f38f64864b055c1924877822e26ea43ac53f13b121c650289ee909326dc36d8870907f0c3c41f8870908b0fc4019483f861e21244d583b90a96256a188c311061e21144d786570a8a))) (q (q (ReplayFast.packedGroup 6 0xb4449825f003612443cf87fd07de033c26087cf0022005445b40cf88ce4c341f282e10bfa0f3c0674491a396206431182df22a213fc2ea80750f9e22cc24885a118de32142a78c12869f40b42a887f680eb23cc464403d8c460b7c8a887c10db6129c00b84ff02ee4bbc20c83d107960f4ca3b821100e210c48fe8467049614c401e80750ffa22043cf88b711121fda03ac62305be454420c87c102ee08449778071086200f4440862305be4544977843123fa119c29887c1049605dc10684ff0fae07bc03a88970d8a22cc455834f0b6501d644d8075039e1fcc846407580ea11ec2d5489b91360e74477403d88ce14c443e8681007a064c38148979fa63d540d78e96910307cc2704845835206d473048298bb217a4232446d8bb217a4236480f8eca0cea3f9c7f311751c0e3a08845116912f638184bc900b4e6c3408880807b0e143a4803d070d1d963b283368eef03e483f473d8cc2197c39e471b83623eda36bc4c706751b4e9cf82048c3b1e6411483388aaf2284191831f207100361a6800c890315d46b28d731a3a357c65084e3069a2de2204c1732595035606a8126856b209c7b74017802e144206ac0d50ab9074e0e881d284df1204414903904de41ca0a0d1bd1e1a06ac72740178812131426184bb0eee0b7c3e08017012605042f08653100a085e1e386d8828310243bb80170a62114430484c3042e0f1c0a086d311c5050604984c50d6e448c0a081a504f204243e7421788121ddc00b853108a2182404984c10976130c35b88fb0bce1b4c36b861d11ee199420781a5033e0f8c43e82b5116a155c1e992fc802f10243e082df0c46130c26284bb0eee116427f80b10c1214dc00b85750bd620141e883cf042e0aec9ff822f13f61c6a402c6530bd6198435b833b100a0bcc88540178c12102425d84c30d6e23ec2f386d30cca005c1e782250575005e204877708a212ec26088fb0c3a103c1f1862323d21b4c44286b70986199436b853701621f04262845909fe0ad42ab83d3040e48bc10381c5114a225c11480170aca203a15ac7c1056a20141ea84c700e24bba47dc4090eee114435b92f291ef1adc05c86d30be5238e35b86212246506a3bbc8e31032102416f84c10c4618241e488cd22a211a20e6cf1d037639c20e4c77703920734a408f0691df226c37188ee91c70bcc47148f39ca23a5c0da8f5491df0e5c58248eb836e06e472648e385721e6433347c1810a4be2362c89b0bee1f0436248e183fe48ba467c8cf043e083c2ae48df8372399246ad0111cea06cc7db40cf91aa033a46dce5b036a3c1246aca09136a0e444ca471b87de1c6c4548a0891a73cf40d88fc0858317642f582c091a339c40d98fb2901f0cdc0e7889914391c6e33586890d0e27721f7c9f713b60fbc4fa4409881205cc26482f305be0f1428c91fd0156145c04880630cce1e649724517878a119a235c3b90409113e8198ea3037242e2204c62305be454422791fd23f6480420483df80560f7c031444f85e6188c16f915123d2145c0bc817702da1c6c227846a8e37235c8cf880f07a911ae466846a8a2f188c16f91510a3210c428b844f08cd145e28c84310a2e14b431182f305be454446888d311aa10641e883cb0676082c36c871b0aad235631182df0a3210c428b88d323d2235446bc203118a1fe606a821f0ff1235691783b9040d234e0498063233e179436c880f8766203a468c62322a2119a227c7010d6e22143698517089e4bca093c96512c6257c4ae812712d1233e81990b9036e3d8a466c5dd2465232e2eb94b08bab232c2ea8f2091974dd40dc81b71c9d17562ea8e74877f0efc10448c9a0263c8c0dd8e768f3f188c46441538f3e054a464d3ed13f9103e215840e897b12f423348c7835e39c2462c55d043e40ca460c8190c42531a45fc8a50ff240ca235c60908d522f6a29820885170a2c1708223049119ae2fa866b26ca4db245dca911526153c54648b985860b9402985f105360a7c45a48b791764302450d03b20e20c8479d488991120d3c0218f8d20920d2c82b434f913618941a78391073622dc55948899142222402188b920a122ee850834b1f5516ce23d8b6a869f4af47ca40cfa06a16cc06782b79f32423c1a7906082830adc0a046e38c461b8c2d68b389173010c79a9049286e40fa45bc89b0b520e4451d48b580661cfc1f148b38b5a16a4631853b18fd1c6e0b68519010a1c6c12348af8aca15462a88f0f1e2a0c7478b41cf915e073c7a78321209922c67698477204522be0e7831f063a3cba03ac075113611ec1c8839b155522ae23d8b0f0b5a2c5203ac04300ea41223c6c5f726e61e3244dcc0d194632423c6c6750f19073e8228f4506464242008c1cf0022400c80b900d1e3a226c7c048a7806e00ec01a8e4a900b091c96a880482a7054c77d81571e29229610181c5043d228e2d68adc890320a424042178c4615d42dd8b3081bb012c0248f74802b037410b8014912700dc01c80351c81223e0159396911316842d68b948ff3159486b47d7a42e138434d88888247072c0e88f7081ab21e406a888f0c4a048a399d1f725361d7220ac003057233046d88dc50ff6361a1e1c28106dd087e4498a750b5229ca00bcfb91fee3b643eb8fef1f0e408481380ff011e087c1a7803907ae005a10bc415078500563cf8737042e) (ReplayFast.packedGroup 6 0x2f8a121c2810485076e33092a5067d01ce72380731cf107660ed8ef31f5207647ea41db90ea3b140ed8eb8863f3d7484f831f2161223e357888f0dad1bfe14993be83bf37ac82586ff1d19023e04781df1dc124062ee85e50c79005614f801491ff4804894924491fb10cc40a48fb82b2057c0b28efc91ef116400e932a91e7177c2f3863c91df07740f18f7c91c701340238ed091bf38a42b18d7e91b70a5c5df47698ed20cea05fc3d5017e0dba45dc0ed11b51c5645d904f0e2a41f246dc09508b50c6618c8d8091af0c0430187cb057e02fc14a824691ab26dc4cb838d1305232604188c887570eac1d4899a919f25fc55883991605046608c8a7c8a1314244f048c980f61222463c38f175d23165f08b09072e2d4245dc8bb1d060ab481e48bfa12641ac1a68fa091770aac1538e7c916f3a6485e90c50ff64152459cbc718622e0408b8c7a8153059405448af8a9226f212ec25d05c522ae1cf8a8a914b0e541cd89888b9f26dc2e78a0891430ed49544743832e1d0a2d7c5af186214142808c5491370a6c3bd48978f320b0a44ac8950ac615948694895a05e15848154485890e121404347e3852a00ca38ec71d0fc50cce08194b8847f08fc19943f38e0e0fca319c62f0c65046608c8c5290f32a145218a33022e297a3e4c87914151c9e2f586610f92452219ec7270679224e22487b28bb7176c237941a9113236c7c2488781621c0a440cf591faa06bc74d45cf8b9e2832132c27304d6099481b487993ae26e408b89a88137039c04d46338c6617ca43ac1df03ca3dba2bec5ff0af9211621c84350c7915f6147857c904f322464a8c8c8ffb0b0c30d825d04b2479a3fcc003083e104c70c47f78bd21d8c87247f38fe615042a58c008fe729bc29e8a4e8fdb00a4a6846178612185a3f2cbcb074e2e0a3ebc47508e23b4231fc63f269d1f3e0f08ece8bdb072c6ad45db8bb617b423447bf9396271c4d5825313391cfe37784008abb1cfc2ae81d1110d1e7e9b385388f3736cc05e820a87fb1304a4340ff81fe0ff2362c6c51a7e078c6b6478592c215042a689ee884f109c3e98a5484ff1a1c13f47659d964daa18ac18f06291cfe0be88788e3b15343f6405b8142016a1fec15507f90fce02383f28b7f05bc2df44eb82b613aa0b3c65502cd1c6e62487be801f037c007459d8d3a167236ac01f0f351b160e581d71a9518fe0e881d51d7118de0e581d51d8917f63e988948baf511405e45b384124bf408480328b5726044b9825312e1048e091847508d5169e07784888b43191ca424583a7ea13f2241c48304dd155e27682088a2f145c4e5853f137d145e29e854913dd135602a80330e7e0f7426a44bd8b06211a248c5d70bbe0b82176c2ed1e79032e24880cb13c91246065887488e711cc2488f21035a3c32248c473036e1c6a239cf53202206a47e843199be606b46ac422ba87a0c6411582ba8497203c125446b9d5638ec0d78ec488cf43d404a838688c7118c0e581d11edd118e7db81dd1f09113e72e81dd1ca90d9e1b390d0888703bc8a8440f85fe4e721f7c04302363cd206ac0d52769088e3d48a4c819b088c06643bf877e4d2c9b543bf9d9606e40db81d51c5d0d9e23b8ef8869f0d3c78588451f650d3e1a78845035639321a7c8c71e39074e0e98f76850b0a14450431583260b3618a8032856b3f8476384731fb90a162ab8f39063a3c92111c0db0c6d071e0dd8e60834706bc0d88e9482ff1d9405384c68293182415f413582ae0d9c3b6871d0f0a04d407f8f0a828305041664127856a209c2d391ba82473d7474f81af1fbd02b609180ad1c8606e479d41239ff6399c0dd8f1281ab07540e88eba819f4b1c8b0400d82ae0032056c1b5036e3a02051c5df0159005e17293a90159005622180a28023144400b80111b6600540b9944d019e030c0498103233e067c1df81a4819f00540b980cf23fa1462067c01502e6513400b80111b66033c2628623257216ec10188c5117e0f243fc40cf88320ee410540158022005c16f9107002a118c35b8621242e194c89a40158c46004400b82df2572441c0159459004e02f43e08db309fe49a41af80150832052446b88c5119e0f240e38126802b00541dc81770296082a00ac17f040500463f28011002a188c95c80cf098248bc23787c105be13148cf8419002e13fc8f4880f078e0f3c36c8657067e091401492870192072406a40cf8c460d3c11186570caa004400f81a3050a1a6436a8015245e467c20c84ff261a1754067913702450d3e26485168447004400b86230445048e3cf81a10245088e00f86b705be1f0431f91510db212f41e387648247048c819421f91aa087c74a81ab1fa1087e0d688de819f049c10f844e807b473c2974015802a004400b87c10772203c1e794710cae0cfc12282231181004600880158992131428b4011802e00f400880cf245e0052067c7c12929005631180cf233e45bc00a81a10391033e3e09268802b467c311916f03420b7c8a887c109fe092c3f281270f3e048c1a74011807a188c16f91510f82005c1dc801102da02bca3b851906be10c412584670a62052ca29802d06de072412f879f0ffa0054860906f0692428200ac8af0fed00461dc81c3007a188c16f91510f821b6c253801709fe467c40c846b0c42165c36c91e9081e45bc34181a50496)) (q (ReplayFast.packedGroup 6 0x24f480749d596421d440a281a493a3439c6b349af935e2c224e5c5670aca158473981bb1e3d26ee02480471d6526de54f853f152526be29f8afe8acf14d42b392a080cb082c0a28065006506be4a485611f9e3a4c0d78f509313262478b815f201d268602580471db926260b1815b1ea1260ea4d8fce8fff0f54a22822501791b8e46492eb08a60dbc1ea93af00e210a4019874d0fb916c665487ff0dc62bda162c2c512fd071e0e38948858b11ec2d841c791a60b140d881c692ff2c6429f8b0c928f243c4888949128e0d2c77f8f69035e395a4bcc8f90dc123ae0739110839b1c7c47581cc801b42447cf907b001a3ba22b6c56d1e290c762a881b70372391418e8e40844b0894908496780de01b41b74963a5d60dba4b0ceff036a395a191cf1d06463fb24acc39907d70e3c1f5853f155906ae0d58e92929b0e3c1cc894c926f29f423d8bac8f430bcc6d94043850a243c7dd89370f42010a4abc399071e0abc4a6488391063cac18e8f4292a30e641c7813d129b233c23d8aaa92971fc41c383850146195c33183fd106213e24a4cfcd1e9e06bc748493780e60aa47dd471f9e9e24dc80647139e3a3e0480f87d520521c4c38f494795de11ec57a47138e264692468c94711a206b40dc8e60928f3a447e681ab201901a67fd8fe520123fa40349012927f1b0c8494225844a4ad2489c2c312260a4c9f5925e92270b0c074947f012a244a2edc343081610a43da85db0476224249ecf51036a3a4a006c00d20d124de0da8e9091f351e403b45b18b622c4a45dc09307060692455d3a7276213da43ac143015e0ff445a41a99d5206a476045c9a3ba04b493f85c88f8b158c2b0900c8f430c843ae857b1e991e369cd8b208f17136c58b46c39ea20c8482746b389fa48d410844d1835e3d4a226c4d1089a134a322cf3b1d0206bc7df457f970614f45b44535a01a1584807450192a2424a17ac61b05260bd449e43538a7a316a194cc5d0a7a2fe203bc32900ee1b6c3ed407786521b6c03b835318f601dc1a98b7480ef0d4c194864500ee2c6c5858549046a22aa03bc3290db619142888353065214d42bf850100ee2ecc3c58c308c8b16f41944641963a2bfc08b8af28b6314f45994501832e1f0a1a9c54306521b6c1a984b5a33e1f6a1a9c3530a0212d43ed450196322c5445d8afa896b0ca429a857f096a144449f85008aff280c09684a521d914062a28bee896b140443a43538652151411a4329896a0ca41a98b0b165a26345938b2b126e034c36e8b2881a716a4069435386520d4c2a18b1686a7150c19484b506a61b745894353931a2c444a38b14865312d419483530afe16c429e8c5e8b630a448cf83e88aff12d419483530a7a15fa2d7c6dd14f915fe1dc857f07721b7440c8c6d16f648f440387af14fa0d748bb8c648aff0e74308847b0f1a15fc62e85a9103231622bfc8190afe0e74308847b0f1a16a431183db18cd15fe6378b79052228ec08b919f18510d4e5fd83b906a61b745fb435397f20e7493988070f5e20645fa85a906a62d82194c543096a0ca42bf853b180915fe1dc829110322ebc60a8c1f0d660c2c2b786870c8a467c5f64329896a19d491e88070f5e0ca436e857e865348f440387af065248f440387970b620ee440c919f17d621d43d48be6865314ec601832917fd12d625a85af1616152459745af896a150c2a28b18896b23e425a8bfb0a9231f225ac8f90d8612d42a487a1174512d691e880121f20e740908bc717fa0c2c29e8c610dc212d486e817d06f60a343bd44b598f648f440387af0ec21e5c1ce86750b5e30c408d867d096a095c32087c50af631aa47cc54511f215144a4457f94fa14142bf8b689293150c33a923d100e1ebc61085050afe2dba4a3c5050f51250e337857e91572bf408b8af08d530e5c45543eb87d61aa23e6c9410f9a2c1a4a0c399071e0e7455a4933926616d41ce8a9e927b182447b82be8f273a1c3c99000927308149d381c8926f19a433a8b2a92672d441cc8aea92630e7c1ce8a92925f187c172492d822e2da2113c227191524ae61c825316e522ee1298aee87d331e41f48c2e84bb0a6c12e47cd871e0e4c54e47c58cd21a923d0ca3717f10666610819917dd1e2e5b88c2c8ee30e9c348830d072e1b9e373878b0f89136e1ce839715f50de61ce839715fd08c60c3823106f10d16a1a834509b5044e092811289330a7430d82fb239a1e821ddc499244508e63e6823907761ecc9cd80590e811b0e3ed8629876218a22b8c5ad0ae119ce223844500b200ca314c197271e1dc22c3c6530b0d12362d4862888cb1ab4339848d24721b0a230c05d21d9025e88388bb26561184300809708c924a6334937b24e5249622486329243478c39247c387621f0a48ec3b1248524669ff8d66922700a48a382e4901b195c99b477f8efe20349a647638cbe194c3b148bd917a081a3b1c6610ec62042006c0d10019010e02190aa83bf077c83a49119f963d2c0d78e8c80873f4c84b90811f4a414402180f881fb3f2c8478f9d215603f4833490f9d0e3d040d78fc4921723cc26b49099f5e07747bd490791de3ec40f48f648e2f3b340f08fae89d709ec38b836e84c713ac2c88f1e806f00dc90a8262920b192c32f92550005224600183e51121240e01b80351c8d161e32586610cbe161a43acbeb0a0a) (q (ReplayFast.packedGroup 6 0x4b61f7832b03f20aba08fc8c92239037607381f9045500be000802f01ba087c23993a707921e8410040dd800223e406e85d507d6280a078c663094222ea06ec11f005f000401785d5043e018e88c80f4805f000447c806308e61b843f8812d23ba00bc01680270106020403d9107168e091c07840638126000447c86e1026e071c1a18b2101ba12c45a38c51246a0fd4031914325c9071e1d883d502f203aa09bc00111f21b8403b81370c0e2d1c1c786470b02275209bc00111f21b8403b80bd0c0a01ac1c786cd0c8e275206fc0df06cd03c6972922681d70f0c19240df88e211d477b40658fae22c2000c8f90dc21fc40009155000201dc09b80f1045601dc00088f90dc2116403281c7026e0f2450185cb079e03ac97e8b210d961ad40a28143034a144c04f807525122c843c18a03066a037c2858563127a187c18e85b0838f01dc0e493a72762080c47584f4826f23e422e806500020ed403b83d5288a04dc88884f5031b48d4a4a413787aa01dc0a1896281d701dc000845900ca0ec443e86811272064c371400180ca01dc09b83c925fa03ac000850f0a1a0bda000c00101d6019409b83c9031a4ec42e581cd11f2071c23d826384fe14fc44e418d92f2019400080eb026e0f24365807710fa489434092fd0d6a06343a083fd02860b1c10440eb80ca000409b83c91272098c07593a702062072131c065000204dc1e4893925fa01dc43e81930e9a03ac4558657206104de0008065026e072446893b10427159c2b28561111904de000897900ca04dc88c81cd0426272a10ac423280103ae4e581cc8003019403b8001079203ac3d083ee81d703ac08f8466800325e40008137042705e43f8923506dd04de03280f5876a0f5206fc5510231037604991070fe23142000c3b500ee01944bc86cb071e13640e183d507de36cc152845f0fe211442b993c5052a081459094290b764e8407a830527721f64000813701ba085429a80df06461c4a06fc0df02b315847ff41378426164413181591df5000613291210aca000479e40dd81ba159409b804b00923e4a09bc6f50dee1d5c39182ed026e06dc7cf40dd81ba14d437b86f10e461cec19081371df60d1c7b942959b66050c0fc829487df0824103814528510e3e1d887ff07aa5114233432b87624bf410485971b66484443e86570ea10c1618289f321aa107c8654325a88a119c05e829728850c867ba87d51e210c1621089f4852b0f1ca22836f040e0a04048912c84ab497c8a282c2839f260c80741ab998e35a40da8d08826b1f344a086a8825f1a7420540fda01e06ac7e7408d92c23dea032c06508b201941e5821b011a119c0f782af01850236032807711f20f2c37086cb0d921fc435a83d307a203f40f9808d0aea1a74157812f28fe00a440b86650492139c08c8959014f073c2b086c30a01023615780a70b7651fc0148249025e244c91a808d023103f603283cb04361e6c07e81ef055d04664bf81350a7a190207ec8f907961b84032821b0f3611442b983cb041623e437086cb00ca1fc410d83d10f3605ec22886b507a6095427f811901f904d65a7853f166904669908293057608bc14a838f14760c141ed81350d0e19ac8f88118826b24dc44c8b5881fb23e41e586e100ca1fc41e883d30b76120c105821b0f3605ec228812f0d6a070c2dd932101fa3f347cf85cd214a41ec8488f4f216604d407c857f023624ea07ec0fd04fe0b162a4853f222d09fe08c847b033306645d840fd94fa03f449b847b192e066212ac3cb041623e403b86e100ca1fc410d83d10f3605ec22886b509ea0fdc12a932125e6182c13f829592fe0b142a4889915f109fe2dd838f14760a5418283db04fe24dc86a4305979214f45d34295852a22645aa850716b10a5649b8507177211ec5d042558b760f2c10588f900ee1b84032821b07a21e6c0bd84510d6a0f4c26c81c326420c942b090b7117e41f4312857e831b028c23483830e92195c3318a8280cb01940f688f90dc2086c03b818d0fe208ac21a94888457444427a408d927e023429f822b0a0e1e945da422b9872321464083db07dd02362e285070119071e3f28118831b01940f681ef07960f4c10c80771292005c1fe813d906213d2032d1731292071c0f983cb07a60864032948907fa10d400b406580ee071c47c894903e64e9c37086c90d960f2c1e983d1027a112422980650586088403980a792b2029c1c989ae814f2a2c5478a9b022e2a22039c8a7121e24443228fbb04e201cc4db832b0e2a0aa402380d102ca397c747818d083a48da039c2710d8601cc190816501ae3c247a68ea9031a10741f94065a71e05143a586b521e6029c14a822b00ca1d3427787dc827b071c47c81f3274e0f2c1e983d1035e04f416188cf044209544a889fc802f11bc00b425591a6073c38789b6838f0f2c9c788f90dc2086c10c8077038e20141c2894b093e195c88884fc838f086410d83d1079625249f7820b11f21b841e989f7246a0c141fe94a504aa092c0e38947129a0b124a3c043128d27de03b84f5222206bc4fb88cf038e25344fec47b12fd27de87988310145252647c83eb8fe21b820e3c949038e0fac4a48399038d0c967cf9069215e424485986a306491f9629f87e493ab024c4ea49f58836108c86749f3883a109486649db8126069401189d493af) (ReplayFast.packedGroup 6 0x1ec2ea408b80ee018c04580bf076203c41ea80eb038e050c19540f18762086410d81ed0186484414b86570cc61acc07840bf8116018c0008077164250a40a284a1017e0f1c9fb869d274204b2045c06300ee002404580f30762024c1e889670bae071c3a3921081e701ec0c783b1092a024c43e83d503da030c908864f0cae135427e408b80ee0004004806300f650a40a2808b0a1e02fc1b783c704f604b205fc3b500c600041ea821b03de01ca045c11f245101ee9d38a03272a125427a811f09ee53f42664063a2e601ec03183cb07a200240008623038602f405f93a703e6220479f846b04e2023c770808b1cc902fe004806307a201ec05e83cb0002188c03b84d90386101c09a907f1f463a5485482710696055c06b8921027502f684a8fc903663a2a021c8c50a7e010a03dc0630796086c000807b03e601ca03dc0630796086c00092a90f35018e004806308e501ce8c1809509ad01a61e5821e80870de441340158f264c7400a401b893a13d427b869d0fcd005e24a85c8802b15b4800400981e601a400483cb04360864000801b03e6005431a88fd002d005603b8009003607b49b380010dbe1e7c0f993a700d203cc300805307960f4447c83410f962f4424c87fd002a114c224813500f601ca00dc0010012086410d80f30c0201dc00d862d04fa2054394884509e9006e004800101e60f4410c8069008607bc4f8817d0c02014c1e5820d0dbe188c03b84d9038602f423c845308921214453826104ee1f2ca6b8135025226ec05f872f0f8e15a400d88fb23ca035c0688e38817f06f40df80d705de1d5c3a987210e0e1f543638eb2817b180431e80bf0c3202f2021c07700021b7c3cf80f30012086c10c804304fa2054394850d09e9010e03b80010dbe1e7c24a93670c0203cc029806900120f2c1e888f903860d043e5826f0c362f4424c8453089204d410580c705aa04f402181291f761cf44db85f30552331a09ed3b111560cd432885f281e701a400483cb0432000403b80f30c5a18d4318812f05860b840f985f1017a11a2097c69d29de51442dc87e881e701a400483cb07a20864000861b080e0b0c248804f17a20a2c24240bd87fa281a034c0090796086c000806903de460c05e406980021164034863100120f2c07981f3025a09f448940f388be01dc00086df08b201a43cf849500120f2c10d821901e604b4029827d102a1ca42ca84a9107104b616194ff1b6503ce000800904364e6401380f281bf3f4c06f9080825304b483a40f39142441a06fc08f1dd9006e212841d2159002600480630035036e3e292a080c74e9ca76401b80120724000801b001201dc36f80630f3e019421c850f016620541da94fe80cb36cc01740638002006c31a800900c60d3c2b285610b15018e00d800900c643fc000863500c9018e00086350dbe36cc10383b1026a018a03dc14510e9019636f88f900ca018e3e281ce803700240e48213000100260318008801b39fc79b81b51fe500260068001001218d44488601003614942348077233e0ed4079889b07aa4bf43f5878f031a050c1ee84f48013003400484070001002600086010036003403a800908a62f42004c07700021b7c31480ad026a467c0ca8191093a1df41da83d525fa06343fb89d71136158c121867f0ef24e84004400d8036467c094801b08b2065431480010dbe4fe4034862d0ba60bd40e18db3017a04d403f806b00f6511406f81fb05a60032034c13d0001003695085610019006e00086df00ee14e424a801b274e4ec488e911901060f541d8834309ea04bc27b401b876a006a032c8c50a92046200dc06507aa43a400086df0a720194260822b114e0f5405680770a1a143c2618601092a188c47c8075017e235c139862f090e4e1c39a938b047a01a432984e91126006c09a877d083e002406d91e502aa056c77f40099fe63fa40048e6a80d3180403b82470fba01a409a81ab13a2506a034c96700d1091e300823b1126176a11ec07700a20514057872b0fba080403481ab13a2142a115c3d500020194874821388b204f63008bd0817f1804480846880d30c543a7406580ee000436f8539092a53e400086df0a72129c31188f900ee050c0fc81fb07aa0dbc98c826105120a049c5813d017e08044c489d700d2158c22987b500ca4032100c933238214fc4984069819a26244d089d70ac601a209ec0eb07dd019647180cd06b2409403287a6826f084c468412d9f2a0a1479d823d20e104a60c680f48233136c463878a81bf103c1ea4001800201dc47c94c50dc100be1da8206800300bc47c86e100021fc49f7400191f21b843f880df005e04a400088f90dc2086403b851b0856168409640df805e04a4221800111f21b841e881ed03e602bc3e187f102320c7c06f8262825301dc00088f90dc2145409b8077025204f209bc077000223e437084cf0252047c096c6050d9904a603b800111f21b84017821b025a0f2c1e881ed03e61f0c08c8129063d04b68888605154e1b32094c9570ac242d2078c1f103da03c427b411f8c8e193427b40dd9d2a13447e8402f800223e403b802f01ba047c10f812907d649fa094c0ed274e44444648129004e1284883813709f1047e000847301bb00bc08f807711f2000401785d5261604dc07691512616037409683b113b504de3238b470dc1))))) (q (q (q (ReplayFast.packedGroup 6 0x4a941378067000600ec1e480d703ae1cdc2b181b881af000c7008cc91b1a1fec6ee4007806e194c2f081010c76001a060c2fd006f001401b817b020a05bc094917b01821eac65340c1806e041400281290db604840b7917b0e4e0f440bd82bd01ae03043298661082a0ce408e827e8253041401b817b000a0af4448411d80120ac2082c0370dbe00dc0bd810108b203f406b80050af21b6c0828245010a020406085372596047413180ca820b000c1f28733082a09f41828d1482034fe407ec0050ca6197c0da942108562c7c27e40d7a81a00da060c0050bd2197c29982f6806f001432985e10c9603040b78037027245ec3b183cb0db203f201bc0371121030601b80050ca6197c2f586610cb217642ba85790c96040415f8105280e09143d583d5010a508406083b90dba481c27b83e109024bac70d40c1800a0414a0381010af2176400180370bd60afc12280852842058c124831b04c21eac06b85e10dc218f40608539094e04a2060c5eb0bc217a432f80c0825308ec0c181291c31041601b85eb0bb20afc08080050ca617843308285082a09fc145875d02b61b641e38339276204120adc0370bd6176415f841504fe0a2c3ae80050bc21b8431e8139020b000c68a856325ed040601b810481fb0cd43ed40c18a5e08dc17140378ca617842ec8459006e0404002803701d205bc2df865f27660174330864b0ca620442bc83d107960adc35593cf128a049407e4037800a1984325865f0ca64ecc408818908b24fe2002c00507a6001401b817b0182056c13d841504fe0a2c330817b04f60cfc136800107a21b6c61f81210a9a283a0add40d006d03062ec817b0bc219842bc845901860f4419d8249187e503431e80c11b8a37d46cc8d191ab60a9c0d8826c806f00142f585d9006e0afc0ad827b082a09fc145866104f60cfc2f5826d026a0f2c1c1415b806e04160448890806f001432985e10bb2116401b81018c7a02fe38686e0806f001407486530cbe17ac330864b07a20cec9e79443102202fa002c005006e04040c7810502f64a940ed83cf187e15d44c78991132a25bc15285a30629041601b818f000a04043308575020a12b419d8c3f0582263c4c8899512de265c15285a3055a22a2082c3cf00090406962810527f100de002857920b60bf4330833f00060f942ba81010b1e116413283fb079e30fc4c78991132a208c2d18036820300140bd83010ca61784003d21b0dc10016001803b0bd617641198217057e063c06b827b050a105413f828b0eba001c20f8101060615ec3118cbd19fa0bc40ad8755000a4f62003c28b0006366468c8cd5250a09ac003815b106a0f9c2c6426d8eba15d44b7898112fa168c9424217846609b413d817b08b217642f0863d0cc2085c19d83410cce1b82136c233042e198419d8285187e17642f084590c7a03042b28e22842f08cc32985e10bb209b413d817b08b218f410b86e084db08cc2f086610bb20a1419f845900ce18f4136826513f637d468c8d5b0bda4a145db426d81260b4a119c089112202242ba82330506170421c93f8846749942ba85bb0ca6197c2f586610c96510c40886df017f17ac2ec82bb1b66178432c80bf087208cc3c840379bea360c6ed8d991a32356c033828904da00da18acd99055b0ab466a42bd82de03a43f882bc860b0a2c181c5750eba0f6c4518ada8253000c0c181291b9e1a8c70a42858bd6176415d800307ca0a1213dc6610af209ec12442f7a59614ba176c57518860bb213dc27b06750bbe0f9920685a717ac9f282d285db15d462042d3a88a442a15bc5eb0cc2176419c82bb274e1e6a158c7ad10420e345de42a58006362c2bd8df484cf099c13a82691b39099e6ed82671b590a562f585d90576000c1f28df11b8238b46cb918706d10a2e15382ab19790a260ad81611a0504a6001818302520c0c6e7404d809a0b2c37c42859aba47dc94e875c84df0b04137800284ff000c6628d8b0c9237d213ec5631bd9035e0338d6101ae32ea13dc579255d04a6094800282c7058c2a98d7a809b01340238cea84e3387c2b28d7e84df35746b38cbb0ff6360a0dcc1b91af505962a2854911b9058e0b281631ac906e666881b91bd9099648c93ff1a7a06c467c42638742105a123c1090df5090e19783d48257008c036812a839f29440e78a2a847b3a9c0dd8e328457161448b421387260e7c520420180e201bc3c8411da82a146c08e41fb8c36479a069c66901a5073e51a825314a9071e00f880c837f179c2f785df066506d62628510835b0ac488d41ab88364fa20d4c399144d064e0c9868b0d222a120c9ca310d0a28ca0c7d0e71976359c0dd8cf8831b0e741cf8a0e8287431c86186a3213904f60d48ecc825f20bc51141298826107470a411f82061bea07ec8870a7103ce07e888d037206b473140f1a24a102a05fc539120a4caa045c805032600ca03dc495282e084427b4077844e2f3a021c043056e3e741a6906680c7152429f8c02802f186409792468013005c455400180120bec0004043856e0d2c1a48f8e8013000436f8077001252ac03180090002188c47c8077038601ec04580bf008603c40f788db040203aa078c00900ee018c03d808b0ba902fe1e885d4808723e4000808b0012018c31181c3017e07bc02180eba12a41fc7758e9504e219c205fc0770012) (ReplayFast.packedGroup 6 0x14e16086dd05b60ac4036806b009e0144037807100a6015c1d1855d2892213c43786d10cd2094c40986bf10a21bac2ff923d10964ccc42640578582013c02881c5109e01b4037806b00e21b74a24805510de094c428805710fe0b8c1c585f100821f4a029c2db05821b74036806b00aa014c027805100de01c417481c52892219c427859b0c32164c348886f0b3e219442e85fb03510ba616d82c10dba01b4035805500a6013c028806f00e20e8c2ae81932892219c437859b0c32164c334859f10ba496421e42c180a2013c10142bf8386147415f82c085c701b402a805100e2146c27a42db8dbe1b7415882db12a60b8c00088e723810b8e4a988730abe23c216dc6df0dba12fc4a942d38bea1742166c685298501661de80588353141407b405980b21fbc0d442c98592245c06988dc859314142a187a911c90b1e029804f2965069e028804f10b21574011802106e2069c62482c18a8e237215fc54b10c231242a1885c85630ac442182bf0db612f215fc2bf103645cc0cb8837056221ec42142bf8562210c160823485630afc40d82b1108e0b062af882c857f0ac4423853f106e18a425e42b787964e3a158c2b10dba20f2158c84117b620ec30686bd00a6013c1db86670c420b0c174881f05d60a74415848c855b18441be42a5821e0b340ce41598aca05620aac01f098e0552147c28f072a1dfc1ba4299907e05ea14ac995000228942a58b148517078c0ee8f9c8317038c0c5428981321d92142d21924f61a6c0bc427384e613b491742838d9e30ca140c44b031a23aa13fc2b911961bfa084c10903da486213ec1631b6509ee2d58984813710bc04d42758bfa109a09ac44d02c5041609a810484e705e48ca427180a24722137c179029d09b6306848c84d749340004129a1223f3483d80f91f3d03fe09480fe84d30a643f14105820a235207bc66926f9013639889b901ee2f3a014c04d0051099e0c691d1230509969cf833a84c724ac5da425d933a21dc4d54217892a51ca0dfc2dd042d047608e85ca8007000c0df41c78006071a128c0031249092600182f4812f000c04b423f800623da11ec003113508ee001877a846f000c11f4233800618ca115c00329710276001809c842f000c3de420180061c2a0edc0030a1506e600187b28137000c04d41b180061bf20b3c00302cd06a6001947c831f000ca19418d80064a7a0c1c00305b50606001836482ff000c16340b9800602e20bdc00324d905e6001933482eb000c992417380064c820b1c00325e50586001932a82bf000c22d40b5800602d20adc0030be50556001866482a317dc2e340f181e2274a09ec98521d6266209cca2b06122882095cb6117f22fd433494ce82530e5c1cf8ab2824304840d48a18824300040c64031805600c42228738823b07a4046406180c2172a080c39f020104164528973072225ba045d39b011504061cb8a1281ff2f741c98ae681fb19a48a788070f5e1ab430685a9068a115207bc181104903c64cf8253135903be064855c81db3b540ea81d11d6d035e0ea813c81830394064403f861e00fc19d8281078e09449cd8244817f16b4454408984e61d6a03ec909039607447b440298052241c0e88f6a80cf2064a798a7e80c3075c0f5823d1d9901360eb8906808b01140f181d703d63af2022c0450f9e3ec2022c1cb03aa3b0a01dc3a5137100dea7286388053072c47740078106001a00cc61f04b9004e0bf833a801316cc1034007810a0b22002c02906c5000e002800900e201b4003851b0e02307426c820100aa1fe4028801300a60114001803b07ca15d469b8dab1c2e38b413483d70b0a24d420091870dde501c37481571bad0026004800702ee00142f085d900320f4c01b88450c7a03bc8bd8087052a09dc6534037806e001403040378012194c2f080be800f001471486590b0e0024001803b07ca198423680191c5a001c9f794150636004c69b804901520f3414a94071bad001e0028e2d00060f9423688291c5219642c380090bd217642ba85771a2e001c257815f01e2385c31d808900fa0fe404894828033000c1f28005006d00260028d7f0032196400280090256161c60e84d9040201543fc80510026014c0228005000600ec69b8dab1c2e38b40aa826907ae161439f86e8801300640368071000a1c0428d800880330134002800300760f946bf80670182129c380817301ae38b420f882908da10d41e280ed276613640438d5704c2006469b804902aa46bc07f401989b20014001847d0032385c048940908ee33c206bc0051afe019c001803b0aea4b142dd92650872499c6e08623285e20541308dd71b56058402591e5000a000c209841b1c2e08ec70f40c1800a35fc033804d0a22314491a84d90182021c21a800504e10306001800524ce38b420f803b0aea15e40a8817302f205b468b8dd71a6e03dc13a866d069a1692044c00500060bb40c1863b04e63702026c00511bd00de044882880131044100805500a6014400285751c5a36ac70b868d0455001e2ba85bb0cb200142c380031c5238b468b84af05d9001600380050bc217ac1e991cc800f0014100805500a60144329865f0aea2a0c60e86a1123e245448b85a31a2a3282002c03707a6030407e8037000a194c330800702f64a9408083cf08b2058c19c800902ea342c02687f904ce)) (q (ReplayFast.packedGroup 6 0x1efa0a6c1090299025e04a80968347193c281414d870a0c5c90c413b91061ec207cc01f0d7205d416440dd8426286206cd2c9156e0e5c57540bd85163f2c0f48f68814b07a40f58eb28123051c0a684a1021606c2037cd5901ba370a024c0f900920294000813b035614ac6d9860903ee081410c92e10122038406c806f0fb6068c03880bd09ea529421a81ff97a21b820fbc8190cce1e6425b41ab9b661824a11847305e6090c25b41a39b66182404880e10502068c0d5869d0f6a0bcc14984b72636531a0d5c15902aa05ec11b807083470f741ef413b81f200040248db3014a43d430480e10d6e1ae46ac8dff063237cc1b981f3043204ec5e781978a7a2ec209dc6b90cb619442f78bbd09fa13dc10883d323e503e6959804881bb34e407c8dd881b3482c165822c817b02142868196814b012495981f703fe53b2024c21f066a02f405281f705de3f547b780490696068a024c341066a0004052816f01c602f417781f703463dbc024831b1cca00d40ab813b09c6137c7ed8fe301ba08443218fdf04c23f6406c81aa82773dbc7ea81c302750d0619a8001014a02f41778f6f03ee3f540e184d903460d2c09dc31b02ae04ec392877522361e047e182cb1f790cd6052818b043d068e1e88fc881bb10a447f88ea817b087c1e5821f07a202940d1821f05de0c6c1e980bd01ba0cd40d987772151068e10f80a50002062a08acea1036642d206ece5b03663e8a052c0a501ba068c0d98e4e814b3c347328115014a06ec06e43359cb63a147328e9b01f23a2a199ca210236291209ec13d14190cae31192ea864b3e740f38ee686470c8c0f081dd1d690c8e76181e71ed50aee1e8833a8483125427b84fd0a1a102a037c06f052618240a482bb0166090403543219032152c1dc82da863f31c4505431d8d6e007c38d81ed05090c1628489e5060a1b744ef4305860a278428489e5063a0c0c4de431d93c617dc1dc89bd08f614f44ec881913ba19ec8cf89cc862b129401943058db60c12045c68101150c1628489e48607152c16d430187e209a217fd23526090bde29e8abe85eb08d417a853f05ed0bf600089e885ef152498b8001137d0bd636d827485e3124c5e540878162021a176c0b90df50b468609053217e426401c80a884c72dcc1318c3d05ea30ec1768bb50dba30e41ec8c370bee0bc452c934505a22b0217ac6db04c630f2178d47905e9098e13182ed85da0bdc1788a5885db0bb492b8c3c85ef09ac4e742ed85da273a17ac98d186a1b6c23f86dd187619a46128c370d262f92178c54718490bb6135854d14b10ba663489ea84b718642dc825b248d095e08d825685c70ebc92682f3055e4acc13f42db92ba0b6c2a4896c85b70b6c36d896b22de256c1ca82d112a90b6e90b82d112aa1b6c4b5869b0d3225a44af89650cd2478440387af087a16a442d42d185260bcc05582a5a5660522005c00b05490556005815484d3002c1344031801600c2045c00b01150b260058768858f002c3f442c18016223a15fc00b0e850ade0058886856b002c24242b180164b72147c00b0dad004e005801284e3002c45a420380161c0a0e2c00b0fd506a600586b0834f002c3d1419780161e720c3c00b0da90596005879482bf002c3c441598016131a09fc00b281d04ae005851281ef002c372408780161d62038c00b0e9901be00582fe80db002c39c4033801600ca035c00b010d016611f815f112901562b2908a80a7158c27d40518016132c0928868809f007c35b869b040205ec29c403f8db62634000947128f21a0c01f8c1517ea304c2fb850501ee16b4604403fa49a00fc5b68c1f17f62ebc08b8bed233e139201fc56f249a00fc5b58bf9175a0c342328beb0a76467c601403f8bee19a422a87a9229a093428288070cce04ac5d18b6115720c34147402382b23ff2005c00b0db6013a005c023001600fc02889230a8623c2028cbdb00160b2448f800b17b60b242a188ec809f002c0b289270a8623d201fc0530dc1008e00580531236150c474402188f62262005c03f032e002c02982b100da01ac02a80230042013c028806f00e204fc5ed8c490ee601640d2820310d621bc433886110a216a40c382b5034d016602c813f801601b4035806f00e204fc4379449035221441d7800b027e21bc036806f00d601c4a2481a910a201540118589206106a600584b8827f014c370803f00460084027805125fa0ec409f81a5040504fe2de82e2807f014c01f813f18921b8209fc03f056201b4035821d0002007c029806f00e204fc0f887d1226e1eec370413f80da01ac15b821c807f09c4036806b043a01c428d85bd056e01b4158806b043a0004011806f00e207c43e8813f257600fa0cfd37305a1065e029806b00e21222005c05500a2065c27a81c300da01ac027821d0aba200c15f81c30015065e0e1806d009e014403881970aba200c28c8c49038612ca0cbc06b00da0872005c00b11ea156c493405380a60f2c16340538042008c0298197033e01ac036806f0389065e16081a900a6152442c88ed115a065c25542c18a9a06a20e2c071058106a6029806d00d601bc03881a9038a0b063e883b125f9071636e8441035223d40e286dd21ee249c15882db00a6065c46c839725fa45f41d1890d0d2e230a0e2c53105c6150c49341a98dba147a02bc1d11d9d) (ReplayFast.packedGroup 6 0x7a444440df832a0552068c01f2861031e2fb819e816b07740f08eb8814f01bc370408f8c0201fc216862d08660a8c1f1846904d2025a03dc06f027a14e2037c0a700de000403d406f80de023c36780b50a92073a05ac54d00dd029e926950700720b14037407b80f6023e14e83af0485021614c897680f701bc3f880f1007214fc1278c6880ef07447294071845e12da037c6db0fe201bc11a8071049e2f3a038c235032d01be127806f046a14f40cc406f844e098a01cc6db063e00e414a950705ea227c36d8039052a541c7fa40398636000436d803920ee2a1201cc54d17a5005ea3c801700020d4c1e580390dc208e43df85cf255209ec08290eb0a920d1201cc3cb002e0004a3c8039049e1fc43df87c901e214f4174403982be0bd200bd479002e541c01c801700de227c0cc853d00ed01be47382f480731fc400bc3d1000e086400b8039167a0cec32b86630b0613da01cc3cb002e07bc1e883d3010a00e400b849503020d0c0038219043601ec370825b0481005e01c86e107a20f2c00383d30432086c03783370676195c33184fd04ca005c047807080df0f2c003820b007202d40378495024a13dc95d80a680df007c18d83d107960f4c29c806f02e902d61e58007041600e437083d107a6086410d92d30d3a1e6404780c7025a101c8ba829b00e213d41b19235048901c63cc8491025a101c92189450f6a2f4421492930f3e04f4038819a814f012428b408f8be245d201cd3670dc200e416383d303de0f2c05a4039800e0f4424e919f00710216969869d112d01c606c804280732cf491a8327067500661a581570359001e0f981f507a60b0c01c81f503e607b41e982190436070c99682af000e01ac40a873504c2096413b8019028a51e4038851700020cdca0a808501a2227c031833707a61fc4370862301d64aec053871501be1a8c7728fc5011e41c2068c19b0fe20362053c2f7159d021603982bd0dc101c633990e4803307d40f982af03da4cb410c939f038e0d4c00c86dd0db614642d38105014d00660008366800f07d40f983d303da4cb410c808509c20f4400c800106ce0214270800723ce53a428b4007925e17bc0034019810a13840e380b50dc21ad430e8007a752187c00c869d080a0274003807109e502d604294ef03f500e61e881f303ea0f4c01c82c2808f00c40208447006500e609d8001029600e438892d28073052c09d80010072505419d83370cc6099201cc14b03ea04ec00081f303da086c24a82650672197401c8047163e0cda023c00106ca51c415780b5063100e610c821b029604ec000849504ca0ce4114881500d60f4c0f681f303ea088448e831b02620834279803928e20abc1e9840b0f6a018c015947f03be050c45b403980020c6c1308339060e093440c819b00c61a2c1aa876b0dda050c84d90a7210a3bc482a90c506c2011c0688039054e08542b4414382861a8c7e3908f03664274744856108b242620a1cef51fae42ac843804701a206cc0a18e9d0ac21164168406380c63fd20cdc89f03362e22114c495010a1434a78822884cb09dc3cc82c7000e53c20a5c13b000208640e3413b83ea07cc0f683d307a20da40a58221273e0b2409d4221a1ca17c42f282e482970dbc0a5413b855e04ea0a5c1f50432218c0a541c7838e099209dc353274e088409d436fa8f2145a1b4c1f503e60f4c1614367860a15144a7414b82961a0418243659faa3a6c0d990a8869b15942b08f1e854718b4318815a85430db41b5806a836f0d340db81bb267d09c62f882a3054209c21b1c125099209c201dc3ab00750d660c0802502a90d4e0008212869f020404186350b86206437041838c46232204ec29f013a060c1724323864607a40f581e31d590d2676281e71edd0a5e95982c28237046c33c4255869203a414b825528860d3a12ac29704aa0d3e1e5838684ab0d24a4f83cb04a90d2614b94ad069219dc370434991960ecc1a4434da68e07540e88ea48693524c9084347a8de403a1a0c60108d101de03b8262831306d49b38188866b1b7413a405380a6306480c431991161b8218bc317180214ec5fb43178a860d4a037c06f1bfd045608a8fe285330c5c8cf829905df10344f64299aa1a27bc35b89eb05de27a44bd866910be276424a869b0532202440091a921f20c6419a82130ae2279a19ac495030205ec4d8830706224d4a18cc395073626c40c08212853343ac8f08213072a0a62177c6dd0a2d04f629882ef027a27bc36e8531027a25ec29b89ed13d619a492788090f6e27a44df870913cd04f618c924d05de0d0419a8213130a16d429b813d068b282c403876113f201e44d44341866a084c18b90eb101246a41a0853d138e15c44e043418b5e43ac403876107360d0436e89a4868301e43ef43358a6e14f44e443198a62145c18c853b06090c662a0947905b50c5e29e897485df14c4956428b874e0c3434886e68427262c10985491331084e36d86dd132e0a544c9898b0a96034c16d898d132103fe07f821284571c641154285809211aa090c00102410a0635b828484872d7c17a4237887e4d42116c1f917b1071e32e81c6800f01fc00341df8572077a091c0490245084e4cd89a7072a25c2108c99b130e0e444d340ff81fe0e5c34740ff95420e7c5ad40d981b203fc1298549175e0e7c55541ab8a92))) (q (q (ReplayFast.packedGroup 6 0x3a015d2b3014e00ac35788db001d00ae04c93a3051e0634007c2830a9a0482006c2fb07aa07f49598903015a026416c83af05ae003417c82a30466012c0a98075001e1c7a00ac6dd00aa4acc057801513ae036c01588eb20160edc26e83d501be067a057c09902061662046c2c1020e0d62015c0cb002a158c4eb4015802a1b74057851100560232065d4411066036a02ac6dd03f200040fe881907aa0b2c17582f328e2010c32b805506761494a20817f08ae036a057c011076e172c1a58a2e805700ac057941d09821314470812b1b66072402f807b29b6032a0a2c1c900bd04aea0e88e121ea05b491781c70225037e0a282d10255015602a80df02ce070413081e50a9e09920e0c5f90cd24784136880926462d9a0b3c16716f5037e5c2853d16d5022e24e86b925d2155c0b6851b237e037a015c09d00be4bbc2888419076210ac0458681273600ac101409d813a0f4c1e8841900024bbc28887c1086210ac0e084bb046e0cec4078313010d0706296833a837b08440f941978be2538a0a8c3950af904e63348038811302248cf821104e902261218a450402084452a8545148e183c516880b0e5a201c3b0879710121edc2fb885710a628ac0cb8a21027209d49b382db02fa0e7419986170cfa06f40e090df06b615942b181510c56095c20f82a9011108061008335149d0806100919f1489080610a83710946294428382011442250c51542018fea1bac1004215946a090c515821114aa1dc416d4211876e18840c0420184864834525419785b6090c51587710945063e0b481c681f303e4a2581970081044e000805f80be0c1207dc0fb1d8a078c77940fb83d607847ea40b5816a0d22069c6371f6e078476b40878c12482c0438032817f089c120405f817e017c2a28a0a817f017c042894f04a6215202fc1130dba02fc2a189c5077217dc4e386690d12141402f86c1100e1ebc35285a91032270a05fc543042902164da89ab060621b44dc86dd10da26e442489b3131a01c60698a3a80bf03ec109801f00be01c441f89ab1362080405f4071872a021402f8071031e084205fc543060901c602f8071233e19a42fb89e726e21c22038c9bf233e097202fc53d04ba017c29e8395053218244e08071017d021602a811701090846634826281f703ec1c889ab01f60e441088a3b044215241344221864226aa07dc22101f60edc13442218422088440c82c484230c6c108831b0452089c13481050cde47d41268666845319bc2fb8229240a50d2114c31b04230d741084227844e0b6c2af8214844f08a442483b10472089c0af82ef0aaa085211cc559042908a61298228844706942a1803e83cf150c0d241b5803e09ca0d2c9e1033f06d40d2819f036a0a44194419f836a2f0c11c83b5072e2df40f3881917f231bc0cf88090f6e1b7453e847b05a6319a0f3c239051631ea0daca670a962fe20d2c23918f609ac5e1839705162df20cfc239241a319a0c0c6dd02df206490e803902de096c2a18242807300e453e416f82de298c53280d3148d05be28285430446293a0a5c14b14f9059e29d8b828227151c16d41018626044a04ec2df0139032e1388386813b027406580110dba04044ef40cba28202740b383d302de06d4a3b80a71202149c065406fa88201ba080c543138902761e983cb0c2a1444262819f0c86000404e851102ce1314293844528b204942f288b8813b1444262809d03de012204ed141000e082c00081670f1a02741e8818104aa4b4c3e08244813b0004003820b024a069400e93a9013a1f6a02bc1e700ad037608080dc83134e0c10641558d720c540aa406f80de0622168c06f069d07fe03781fe824301bc09042c780de4b3a07fc06f01fd0846037821081b301bc06c40dd80de0372027c06f009d0b1603785ce820b01bc08242bd80de468a153c06f104d03ee03780fa823301bc08c429580de1e7a144c06f07d10a0e037893284ff01bc230427b80de1c1202ec06f00b909a60378be084cb01bc5c3426180de2dfa12dc06f14d109660378bae849f01bc5fd424380de294a120c06f141108e60378c78846b01bc5e2422980de269a113c06f13c5088603789fe842b01bc4e4420d80de14e20fdc06f179907d60378c5e83e701bc54341ed80de28320f2c06f16d9077e0378a8083bb01bc63a41cf80de306a0e5c06f184506b60378caa821701bc60240e780de2b2a072c06f156903260378bec80ef113c0e58076817311cc17685d481073e7c85281e51dd1011635c80b905120672013c0830052070c0228027292e00da041c08303ae078c7d74083a00e072c7e54045808a070c959806f22e60414179827e804f01140e192b30052481c0e480c923024cb4013803b028e4654041861300a5032602281c3256600a490381c90d8a0f548f68027021603241c280e501ce00ec00f827300a503b60378c3281533ac405480ec835328a41cd8a1a833f043402441278092049a02ac055155215245514055954601540e1854315490156551854b1421008e011856300a90276310809c832f14840d4417597f22f8c5d1811716c1052e0a18a2e828b0d1c800406d805a009c05c806c828728f408b8a5a827b2f2c08b826282771af4619403980722a1490b869b14ce150c528403980720a0a098c3d304a904b64968baa807b038c086803c81e3) (ReplayFast.packedGroup 6 0x6c9c280a5005a097c0cb40c7888e520c93d804d07960c8a05ec447017a4d9c02682df083203ba05ec6b902ca06d400640a5a6ce053a02bc0bd00ae3ad40ea8f7c81130b8c8b783b1026201cc1ea80ed01ba089201dc01128f200ea01cc3b9007100ee008916f00760344006403b809a45bc35b800d034206d4231402b8c1a16a4063402980520814026400d801a0f2c0b1800d00560224026810d00760294192403b80560424006c00d011200ac01d804d027601560268055169a08b495981030239003600683b701d90036044802b0e32003417c82470142027c0908115020a4ba406d400d811200ac01d800d01960af42a48118801b1c640268765169a0f1c0658103001902e60d087190c9a195429180b8817b015c0eb81eb1d5d00ae0158089009a058c03e93a7017a00ec07992b301ad02f601d802b0392022401593a702c601f4026402b82c60224026802b03c207ac1e58fca8057058c044804d017a05a401540bd82c602f476080e30112087205ec1630076022402681e3079602f477393a7284624420b1c03b023202240a8c54b009904ee2a5811881e700ec044804d00fa1c5c9d380bba5660722042c541009900ee044804d010a084c185803b017603cc33a83910a8227ac09d89ee81e70b1405dc0f3019500ee07980cb01e6084c044804d02a215340b38a0b0cea1ae4042830b009a00ec4d480bb030a1a2c1ae87670fea26141a886a701ee09342cf8447032e0ffc09c415181960b1209dc3a9059903ce02f80f302762b8c0f6413b8112046e2a6804c81e7084c044804d010a03cc08783910bee19d402f830b26ce05f401d91fe821f2b8c02f40f380be0224026854d0a822b8c4f740898002017ca3c808900021efc2a4919f0f9102260008516809b0844026808901e628cc0c080891452286c87588070ec206a453c8079150903ce0798609096d03ce0268089146609d41178a29061206048cf82db0236297a026c089042201349268a42809b0604044821102762a14334837110f2064c519830d02ce0b6c1cb927310021ee487c818d021e29c4026823106f605441d1828d14360a94079410f83020b6c0448a85072e49cc40090f90cd20dc435c810f03fe058c0be90dc82c706041bb81510746058c50d410f8d72037c0c08089150a49cc40387af0cd2167c49486a7087a13fc1ab8a6b21ba08ac087812522264e1419e418d83022a14519866906e221e418685dd01ba286c0a8817d0082013209dc211027606060de80898a9202220b7c491052e4982053c623014d02564858094811f023c04a416d854602520b5c3410129059e17d809482c7099c04a415384a202520a5c24901290516a5680948287188c475413f8c46169a09ecbd10129025e04b80948273240404a412f91e60252096c23d012904ae11d80948247491404a41218466025208acbbf0129044e15a8094820f211404a41018372025207dc407012903de0c6809481e7460c04a40eb8b720252074c5b701290386316809481bf186c04a40dd8c060252067c6010129032e36e8094814f45bc053405783d2015a036c6b900d902b624d8100812b025405394790159025604a851d0fe502b604a851d062d0256056919f012902d6179829311820ae2056c0ad18b6150c6004095812a02b4615854317d102b657180a6812b02d404a80cb16f5025605680b5014e025453e84a7022e124c62d813d0de60bf2056c095014e0ee440c8a7d0a0e02b4356848f0a7a30442b78687019e2c4c5b48b3b0fea250a067c0a7012a147418b869b0a7a0ee453e80f70259032e04a9479014d02d653e80b5022e13642498316816b150c5b44095814e29f404a80b50a82122c178409586e2025205aca7d145e129c056850702860ecc0b785e7226e288c097894305b61fd41ce875f0c2d02b605681df0a96073a056c0ad28f206b42a481ce815b073c2a181dc812b124c3f9405580aa401c0f58ecc80eb0d347ad85631e3900e601c94790072081c8ac8075028a221432b80e1040a2064089833b067e05ac1e784eb1182199c04a40758da600e636e80270302456401c80270bca052c02087f28073009c36781bd015a01d41ab80270112206401c86cf037a17dc40487b70c4e201c3d786690ad616a45318a7f0a7a29b2056c6cf004e06f42fb83d505d6022415687e10dd601d609c86cf229e06f2039c2fb014d01560eb94b4801f43bc915805502d20fb410e813f01c60f2c007941501f60b6c091808880ab0f2c0078055042214a40ec854115c601242a389d880ab003c0398055227a1e12039c00f00920f441e98c45014e188c03a80e900e501d602480b5022a03ac201928d070a0abc06e405580be069c173400f80ba0a54007402b879602f2007c655242e1c72005d2b300fa0724903818b0056002c014800f00ea048492180dc801f00a499682f301b9002e1e4800b005601d400780550159003e08283b3001d02b60c592b30056002c03780f3240e01d406e820f00ee06cc2b08fb308ae06fa03ad2b3119a232c0b14055a5660594187820d0712132c2ef81bf014500ae0c5802b235a0264081819d07aa48fc88c404b9ce21584739402b8132040c0ce837f2411002e0c592b3043e033c04c8103001648240ce400da5661754053802b001a149413a402ba566175404c80a705f600ac46685250582)) (q (ReplayFast.packedGroup 6 0x45bc1cb803b16a60104005881928f228ec07e8ba28083004c076810d015500ee01d80ec807303b48b78023007200ee40c803a807303b48b7801300a2008c061810901fe014c072803908f60f4c8b7805b002e010202dd16f009a43bc09f805b026608d434d80672295016e3b78f9680a703b48b783930046150ca4b80e680a303b48b780130016206400b8023007601041c9854301cd01062a18234807703b48b7839700e100e629e81fa805b14f40e540218082042a009c0a7007203b4009800d242e0edc34d8021009a45b402b4021a42e1a6c32b83b7078222f49cf836d06750056076804508f600fc0d04013805a00ec076822d0d6e003490b83b70cae1a6c34c805100260cec1ea80150206008402d845702fd004e076802d242e0edc34c80510c4200341b583cf05c20a6c122865700260032028c657001a1e64009c33f0026040c143402d807603b402880990d6e0034029802d27461fb405782f30a460554147806b0d324e840b74053877202d2028c6b71b66199c2288172807700e40298051007607f46d9860903ee03b201dc06d007603b2036c0530072225407683b9292e08240c1945280a300e42ea810301da45bc01d806d050e0142036c05301da00ec1dc85d50002007c01c820910322254028939f07760cc410b40538072013402985d50206481c076916f169a18fa029c03925660134076916f048e18fa01cc00b007203b2028cb3d2596060c44a404780ba0494023402181fe0084011403580a20ac2019c04903b1009e006831b009a03b40b3820f07aa002c029871927461fb408f8103169a481c019802702ba033431f80a1006a4aec0b680a901a9012e02f800b05920002011c05f04f60e7c1c982588007011401184790096000a012c04d00be02340498099077d000e220804d009e0094006800b0a4614c435c80ed019e04ac0ff8003053e0be40358057256650ac0b5406b878e0232027c3af00d5008e025805f0a62110402286b908f200040119367032a064403980ed009e05b407083b5025a01b4a6482090116061a036c1f905aa09f42ce816b0f6a0bfc27a404f808a03b406784790279008e025804508f2013c0368073004501b623c804500960bac02f800108820ed41ea80ed06da033c0a588bd027a03146d981c502d5013e298851080970114298804b009e017c00088e700da150c2a488b280db06642a281748037006c13f404f879614c40058b3d009a01e49d1800d07a6013c030c3d1051d013e00587ed013e0182025c017009a01e400685310096002c59e8109251a0aea025c01702ee14c4877851a808b11e4065916f00f61a6c8cf94ab093a0034027847b008a0c7427e928d08565222022c69b0882032c8b7800d003e01b402f90e5233e012c204803f001a007c02f804d169a1bec97481b70089012e34d8441019645bc006801f00da017c872919f254e505401f8075009a1bec107804b0376036a03dc0cb22de467c23d817500fa00fc02f4079879601ae8b78073249a003c0e1806b01320302035c06b001e070c1ea91ef00ad01de02b804c80d745cc035829d273601da030c04d01260264030922b0d2901de915810d0d2901ae926800100bd01860e1805f00ae481c030405f80be01dc035405f80f201ec457805e80f7151402f407980f214fc02f407980f602141d8815f13464934109808913d625ec875839b100e1d8403c89e6810b017c36781aa80f7046c02fc07b019621c402f8531088201ec08087c880bf52ac02f89e5057e01f62a3804c80f703b403bd16f021d01ae05f81ec80a70e040014041808251e404240418a76093a01bc0c9022e0792018d16f005a00c4601947903cd00c6a3c853b034900b60d0800a805303ac074806a804f4cfc0e881d51c61006e32a80f90019004e32b92d326720cfa007c1c30017006c020820d005a009c01b800f001a00c40058029240e02ec00f817923da09bc0a391c301020fc40094041805a002c0189207009a050495980d2805b003c006801f0052002c0138179006e00c4903801b009a00b444a80d323a24acc02f800d003e05e4903809b0246050c89991ed067500b602f800d003e083403d849509a605ec3048189089a114c188802d00a60b3c4654027806e003c006801f0062002c903801b009a195c32a802701a60624020805f00f606c407680fa8083195401b800f001a007c018800b240e006c0c481c8804f002c0138037001e00c4014920700364acc0e486550cae003400f805f03620b5c16e8041112a474407681208083083409a807a804f00c4013804c806f003c006801f001600a4139400fa2de003a018c00b00620f2c0a640318036002c0b4800d04ea007c04840298d6e003e00d82748017002c1e9922b001e45cc00680ad009a0f2c1e8832301c6062c30a833b066e068c1f880870495002e0079173001a02b401483c9006201342ae92b303a600a40058609119a232c0df802c806300c4026855d0036194432d86b7003a050c27e82e68063006c0658274801701342ae92b300ee01f400582ab053100b6234830102b5003e00d804d001e0834231401b805a059400d8041001e01342ae852f093a1ae4005805e8037006c35c804d02ca4d9c02f802d00161572016d36702ca00dc006401b817a111c01886b924560f4c00790ef290605940068159018e) (q (ReplayFast.packedGroup 5 0x2a009c00f0022032c1da80048023003c00080130e320684008809f0255004e000800f002e032c00984b51679004e007800d000207c40f782190436059c1e883370586003c13b8113001e037c04a802929910046000800d033a044408183d10119002e06c80fe800b001c002800b078e009a005c007000200140818b4d240e01da002c007000a002c00680010e3202e41e38024800b000400381a1009a002c38c805725660014292800f01ee01542a682c68017000400382f9013e44ac040824723de00340078115101d001e027804c800b03c480d40018016001c00780010022001407b9173022a0034058843f00c1002e35d800d0cba001c00282ba800f002c2f1800700020044009823f0291002e00780df000a11cc0008011000e05840a44007801e059a000c0110002492400780cb000a00540058017013a006c00383cb07a2082c19d80b70cba0a140a98021035d006e005801f002b005400540018002002a008c011000a003c00580cb002e0f4402587da8023002c0088015800a01940e440118bde17c400780f6800b002c00a83d1000a000400a832d02e2003c1b583c7040a50549cf817b02260072002c001002a0cb41978171002201bc00786510caa017409284cb02ce0dac00d83c7040a081c9cf84f1270a008ca1780e100fe04dc0078097000a0ada011c00f027210ec3c3816a8037000400a800f06d605c40894015802a003c00b80cb0fb600541e58017001e00440658001123a059c00d80f9092e011c998869e803f086c003801e80430b1c2a48022803f0f2c3cd4019854e227c0164015801e059c07a4011802600442df80070796012410540138016012401740118022481c0268127079600ca008c049002201a41034011802e01249cf80690415003e00783cb0025003e076800f00620054009801104450056007801301da00c4008807d034900468b7800d0d36127418e92a709fa005c622850d00cd003e076916f001a007c00980210022005c02690ef0502003a008c01300420f4c1e880ed22de003418d86cf0022063c01b80150a0a424c7d090a720fa0d2c0ab911b0eda1d141d64015802603b401083d122de00340c78037009a0f4c18d8015003200ac23d803e805704a48524019831e11e409f8429086e0cac1af80190c3a010a00cc26100562de200ac01301da00841e8916f001a063c01b801107a60c6c086801500320cac27040198a02429483d80191f3d00de8b781c321de003e09f800f021a06840228082804300e4076916f007600840a8854328f20a2407694790a7a467c0fa402181da45bc0108259006e125c00980ab007e00f201dc03901da) (ReplayFast.packedGroup 3 0x2f800104d6001a000c00f002200340b38001019e004c1ea92e306da032c0898005003a000c3c68343002a179c04f81db0012040c13c82b301464c3400581cd0982272a00ac00100060d0c009878d001e0044006816725c60f541b68113003a032c00280cf002a024c004878701be041c02c4015801e0044006816700264b8c1ea836d02260004001878d0196033c0a2800b002a040c01a4015839a066c03180190ac2036434589290b3e07fa005c001041a4ce42ea4003801e04ac00781670022004c1ea8001001a467c99c8441019600140c892e306da044c00e812f294a225406d85230006023c0e682a10166)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32858 : (runProg 6 (evenMask 217) (s32858,get4 s32858 0) p32858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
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
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h46 h47 h48 h64 h78 h87 h91 h94 h96 h102 h103 h112 h114 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32858 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R Z7434 u94 94),(R u1 Z4 1)⟩,⟨Z752,(R Z4897 u78 78),Z752,Z752⟩,⟨Z1789,(R Z5728 u103 103),Z1789,Z1789⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6594,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u68 Z171 68),Z4150,(R Z7650 u94 94),(R u68 Z171 68)⟩,⟨(R u68 Z1010 68),Z5052,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u48 Z2050 48),(R (R Z5825 u114 114) u124 124),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2998 u114 114) u124 124),(R Z6819 u94 94),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z415 65),Z4570,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1223 96),(R Z5334 u114 114),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u48 Z2243 48),Z6122,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3375,Z7047,Z3375,Z3375⟩⟩,⟨⟨Z603,(R (R Z4765 u78 78) u124 124),Z603,Z603⟩,⟨Z1487,(R Z5480 u91 91),Z1487,Z1487⟩,⟨Z2585,(R Z6336 u46 46),Z2585,Z2585⟩,⟨Z3601,Z7196,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3986 u78 78),Z7466,(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R Z4941 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1836 4),(R (R Z5751 u103 103) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6660 u46 46),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4306,Z7721,(R u65 Z219 65)⟩,⟨(R u117 Z1067 117),(R Z5088 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2125 121),Z5865,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3067,(R Z6874 u46 46),Z3067,Z3067⟩⟩,⟨⟨Z464,Z4614,Z464,Z464⟩,⟨Z1302,Z5380,Z1302,Z1302⟩,⟨Z2326,Z6178,Z2326,Z2326⟩,⟨Z3425,(R Z7078 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4804 u78 78) u91 91),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R Z1526 u32 32),(R Z5532 u103 103),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2667,Z6418,Z2667,Z2667⟩,⟨Z3649,(R Z7252 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4040 u78 78) u124 124),(R Z7512 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨Z901,Z4977,Z901,Z901⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5775 u114 114),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u57 Z2921 57),Z6734,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z306 u23 23),(R Z4367 u91 91),Z7785,(R Z306 u23 23)⟩,⟨(R Z1127 u94 94),Z5149,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2173,Z5982,Z2173,Z2173⟩,⟨(R Z3180 u64 64),(R Z6922 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z523,Z4718,Z523,Z523⟩,⟨(R Z1340 u94 94),(R Z5407 u114 114),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u48 (R u47 Z2405 47) 48),Z6238,(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,⟨Z3495,(R Z7118 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4853 u78 78) u103 103) u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u87 Z1599 87),Z5555,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z6478 u46 46),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3759,Z7337,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4092,(R Z7578 u94 94),(R u4 Z154 4)⟩,⟨Z970,Z5021,Z970,Z970⟩,⟨(R u102 Z1969 102),Z5795,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2943 121),Z6773,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4530 u103 103) u114 114),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u87 Z1177 87),Z5186,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2198,Z6050,Z2198,Z2198⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),(R Z6972 u94 94),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4743 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1404,(R (R Z5455 u91 91) u103 103),Z1404,Z1404⟩,⟨(R u48 (R u47 Z2459 47) 48),Z6302,(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,⟨Z3566,Z7165,Z3566,Z3566⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4873 u78 78) u124 124),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u65 Z1700 65),Z5586,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2742 117),(R Z6540 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3827,Z7386,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3877,(R Z7445 u94 94),(R u1 Z10 1)⟩,⟨(R Z756 u111 111),(R (R Z4901 u78 78) u124 124),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1813 u103 103),(R (R Z5738 u103 103) u114 114),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6610,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨Z175,Z4182,Z7662,Z175⟩,⟨(R u68 Z1016 68),(R Z5073 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5835 u124 124),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z3002 57),Z6830,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4586,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z5339,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,(R Z6132 u94 94),Z2256,Z2256⟩,⟨Z3384,(R Z7058 u94 94),Z3384,Z3384⟩⟩,⟨⟨Z615,(R Z4785 u78 78),Z615,Z615⟩,⟨(R Z1498 u94 94),(R Z5487 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2635,Z6358,Z2635,Z2635⟩,⟨Z3613,Z7204,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3994 u78 78),Z7474,(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z4951,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1851 68),Z5756,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2881 u64 64),(R Z6674 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z249,Z4312,(R (R Z7737 u46 46) u94 94),Z249⟩,⟨Z1088,(R Z5101 u91 91),Z1088,Z1088⟩,⟨Z2138,(R Z5870 u124 124),Z2138,Z2138⟩,⟨(R Z3075 u64 64),(R Z6891 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4626 u114 114),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1313,Z5386,Z1313,Z1313⟩,⟨(R Z2344 u111 111),(R Z6194 u94 94),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3441,(R Z7085 u94 94),Z3441,Z3441⟩⟩,⟨⟨Z653,(R (R Z4812 u78 78) u91 91),Z653,Z653⟩,⟨Z1569,(R Z5537 u103 103),Z1569,Z1569⟩,⟨Z2671,Z6430,Z2671,Z2671⟩,⟨Z3692,(R Z7261 u46 46),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4051,Z7520,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z915 u114 114),(R Z5004 u103 103),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u102 Z1952 102),Z5779,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u121 Z2931 121),Z6739,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z329 u103 103),Z4382,Z7801,(R Z329 u103 103)⟩,⟨(R u87 Z1160 87),Z5161,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2177,Z5994,Z2177,Z2177⟩,⟨(R u128 Z3196 128),Z6934,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z541,(R Z4724 u124 124),Z541,Z541⟩,⟨Z1346,Z5411,Z1346,Z1346⟩,⟨(R u48 (R u47 Z2409 47) 48),(R Z6254 u94 94),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,⟨Z3501,Z7126,Z3501,Z3501⟩⟩,⟨⟨Z708,(R (R Z4857 u78 78) u103 103),Z708,Z708⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5560 u114 114),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u53 Z2722 53),(R Z6494 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3775,(R Z7349 u46 46),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4106,(R Z7591 u94 94),(R u4 Z158 4)⟩,⟨(R u4 Z980 4),Z5027,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u102 Z1973 102),(R Z5805 u114 114),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u57 Z2947 57),Z6782,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4540 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u87 Z1181 87),(R Z5191 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2223,Z6070,Z2223,Z2223⟩,⟨Z3325,(R Z6995 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4748 u78 78) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1420 u32 32),(R (R Z5460 u91 91) u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z6312 u94 94),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3575,(R Z7178 u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u47 Z724 47),(R Z4879 u78 78),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R Z1734 u38 38),(R Z5713 u103 103),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u117 Z2747 117),(R Z6548 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3833,(R Z7401 u94 94),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R (R Z7449 u46 46) u94 94),(R u1 Z14 1)⟩,⟨(R u48 Z767 48),(R Z4906 u91 91),(R u48 Z767 48),(R u48 Z767 48)⟩,⟨Z1818,(R Z5743 u103 103),Z1818,Z1818⟩,⟨(R u53 Z2809 53),Z6630,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4270 u103 103),(R Z7691 u94 94),(R u65 Z202 65)⟩,⟨(R u53 Z1041 53),Z5079,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 Z2095 57),(R Z5855 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3012 57),(R Z6842 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4592,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R Z5368 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2289 u112 112) u124 124),Z6146,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3412,Z7069,Z3412,Z3412⟩⟩,⟨⟨Z638,(R Z4794 u78 78),Z638,Z638⟩,⟨Z1507,(R (R Z5497 u91 91) u114 114),Z1507,Z1507⟩,⟨Z2649,Z6374,Z2649,Z2649⟩,⟨Z3635,Z7220,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4011 u78 78),Z7481,(R u65 Z33 65)⟩,⟨Z869,(R (R Z4963 u91 91) u124 124),Z869,Z869⟩,⟨(R u68 Z1859 68),Z5760,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u128 Z2896 128),Z6714,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u102 Z264 102),(R Z4338 u91 91),(R (R Z7755 u46 46) u94 94),(R u102 Z264 102)⟩,⟨Z1101,Z5111,Z1101,Z1101⟩,⟨(R Z2157 u46 46),Z5923,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6906,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z493,Z4646,Z493,Z493⟩,⟨Z1329,(R Z5391 u114 114),Z1329,Z1329⟩,⟨(R u102 Z2379 102),Z6210,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3469,Z7090,Z3469,Z3469⟩⟩,⟨⟨Z658,(R Z4818 u78 78),Z658,Z658⟩,⟨(R u96 Z1582 96),(R Z5541 u103 103),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2681,(R Z6454 u94 94),Z2681,Z2681⟩,⟨Z3713,Z7298,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4068,(R Z7529 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z938 u23 23),(R (R Z5009 u103 103) u124 124),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u102 Z1959 102),Z5784,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2935 121),Z6746,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4410 u124 124),(R Z7819 u46 46),(R u4 Z340 4)⟩,⟨(R u87 Z1165 87),(R Z5178 u114 114),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2185,Z6010,Z2185,Z2185⟩,⟨(R Z3233 u64 64),Z6939,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z546,Z4731,Z546,Z546⟩,⟨Z1363,Z5417,Z1363,Z1363⟩,⟨(R u47 Z2413 47),Z6270,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3534,(R Z7132 u94 94),Z3534,Z3534⟩⟩,⟨⟨(R u47 Z712 47),(R (R Z4862 u78 78) u114 114),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5573 u114 114),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u53 Z2731 53),Z6510,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3782,(R (R Z7358 u46 46) u94 94),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4114,(R Z7633 u94 94),(R u68 Z163 68)⟩,⟨(R u4 Z987 4),Z5035,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u47 Z1982 47),Z5809,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2951 57),Z6787,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4548 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1208 u32 32),(R Z5318 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2235,(R Z6086 u46 46),Z2235,Z2235⟩,⟨Z3351,Z7004,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4753 u78 78) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,(R Z5464 u91 91),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6320,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3583,Z7186,Z3583,Z3583⟩⟩,⟨⟨Z734,(R (R Z4889 u78 78) u114 114),Z734,Z734⟩,⟨(R u102 Z1743 102),(R Z5717 u103 103),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u117 Z2751 117),(R (R Z6554 u46 46) u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3854,Z7412,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,Z7456,(R u65 Z20 65)⟩,⟨(R u96 Z790 96),Z4919,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u4 Z1828 4),(R (R Z5747 u103 103) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2833 117),Z6646,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4291 u114 114),Z7699,(R u65 Z212 65)⟩,⟨(R u117 Z1059 117),Z5084,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2117 121),(R (R Z5860 u114 114) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3036 121),Z6851,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z453,Z4606,Z453,Z453⟩,⟨(R Z1282 u91 91),(R Z5372 u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6162,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3418,Z7073,Z3418,Z3418⟩⟩,⟨⟨Z644,(R Z4798 u78 78),Z644,Z644⟩,⟨Z1517,(R (R Z5503 u91 91) u124 124),Z1517,Z1517⟩,⟨Z2661,Z6394,Z2661,Z2661⟩,⟨Z3642,(R Z7238 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4028 u78 78) u114 114),Z7501,(R u4 (R u1 Z38 1) 4)⟩,⟨Z887,(R Z4973 u114 114),Z887,Z887⟩,⟨(R u68 Z1864 68),(R Z5765 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2904,(R Z6721 u94 94),Z2904,Z2904⟩⟩,⟨⟨Z290,(R (R Z4358 u91 91) u124 124),(R (R Z7764 u46 46) u94 94),Z290⟩,⟨(R Z1123 u94 94),(R Z5139 u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2162 u46 46),Z5966,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6913 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z517,(R Z4686 u114 114),Z517,Z517⟩,⟨(R Z1336 u94 94),(R Z5403 u114 114),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2397 u78 78) u112 112),(R Z6220 u46 46),(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3488,Z7107,Z3488,Z3488⟩⟩,⟨⟨Z666,(R Z4825 u78 78),Z666,Z666⟩,⟨(R u96 Z1589 96),Z5547,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2699,Z6466,Z2699,Z2699⟩,⟨Z3733,Z7305,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4080 u103 103),Z7567,(R u4 Z144 4)⟩,⟨(R u87 Z944 87),Z5013,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u102 Z1965 102),Z5791,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u121 Z2939 121),Z6758,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4420,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u87 Z1172 87),(R Z5182 u114 114),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2189,Z6034,Z2189,Z2189⟩,⟨(R Z3263 u111 111),Z6944,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4736 u78 78) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1396,(R (R Z5428 u91 91) u124 124),Z1396,Z1396⟩,⟨(R u47 Z2418 47),(R Z6280 u46 46),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3548,(R Z7141 u46 46),Z3548,Z3548⟩⟩,⟨⟨Z716,(R Z4868 u78 78),Z716,Z716⟩,⟨(R u1 Z1666 1),Z5580,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2738 117),(R Z6520 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3789,(R Z7373 u46 46),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4126,(R Z7645 u94 94),(R u68 Z167 68)⟩,⟨(R u68 Z1002 68),(R Z5046 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,(R Z5814 u124 124),Z2030,Z2030⟩,⟨(R u57 Z2956 57),(R Z6796 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4557,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R Z5326 u91 91),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2239,Z6110,Z2239,Z2239⟩,⟨Z3357,(R Z7023 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z592 68),(R Z4759 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1471,(R Z5476 u91 91),Z1471,Z1471⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6328,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3591,Z7191,Z3591,Z3591⟩⟩,⟨⟨Z742,(R (R Z4893 u78 78) u114 114),Z742,Z742⟩,⟨Z1770,(R (R Z5722 u103 103) u124 124),Z1770,Z1770⟩,⟨(R u53 Z2757 53),Z6578,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3861,Z7423,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,Z7438,(R u1 Z6 1)⟩,⟨(R Z753 u111 111),(R (R Z4898 u78 78) u124 124),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1790,(R (R Z5729 u103 103) u124 124),Z1790,Z1790⟩,⟨(R u117 Z2783 117),Z6602,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4158,Z7654,(R u68 Z172 68)⟩,⟨(R u68 Z1012 68),Z5053,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2053 u38 38),(R Z5827 u114 114),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2999,Z6824,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z418 65),Z4574,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1226 96),Z5336,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2245,Z6126,Z2245,Z2245⟩,⟨Z3376,Z7048,Z3376,Z3376⟩⟩,⟨⟨Z605,(R Z4766 u78 78),Z605,Z605⟩,⟨(R Z1495 u94 94),(R Z5484 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2613,Z6342,Z2613,Z2613⟩,⟨Z3602,Z7197,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3987 u78 78),Z7468,(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4948,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1837 4),(R Z5752 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2859,Z6666,Z2859,Z2859⟩⟩,⟨⟨Z225,Z4309,(R Z7733 u94 94),Z225⟩,⟨(R u117 Z1069 117),(R (R Z5091 u91 91) u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2126 121),(R Z5866 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3072,(R Z6879 u46 46),Z3072,Z3072⟩⟩,⟨⟨Z466,Z4616,Z466,Z466⟩,⟨Z1305,Z5381,Z1305,Z1305⟩,⟨Z2328,Z6182,Z2328,Z2328⟩,⟨Z3427,Z7080,Z3427,Z3427⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4805 u78 78) u91 91),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1553,(R Z5533 u103 103),Z1553,Z1553⟩,⟨Z2668,Z6422,Z2668,Z2668⟩,⟨Z3651,(R (R Z7253 u46 46) u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4044 u78 78),Z7513,(R u68 (R u65 Z65 65) 68)⟩,⟨Z911,Z4978,Z911,Z911⟩,⟨(R u117 (R u102 Z1907 102) 117),(R (R Z5776 u114 114) u124 124),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u57 Z2928 57),Z6736,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z307 u23 23),(R Z4368 u91 91),(R Z7787 u46 46),(R Z307 u23 23)⟩,⟨(R Z1128 u94 94),Z5155,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2174,Z5986,Z2174,Z2174⟩,⟨(R (R Z3181 u46 46) u64 64),Z6923,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z526,Z4719,Z526,Z526⟩,⟨Z1342,Z5408,Z1342,Z1342⟩,⟨(R u48 (R u47 Z2406 47) 48),Z6242,(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,⟨Z3496,Z7119,Z3496,Z3496⟩⟩,⟨⟨Z705,(R (R Z4854 u78 78) u103 103),Z705,Z705⟩,⟨(R u96 Z1637 96),(R Z5556 u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2717 u124 124),(R Z6480 u46 46),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3762,(R Z7339 u46 46),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4098 u114 114),Z7582,(R u4 Z155 4)⟩,⟨(R u4 Z973 4),Z5024,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z1970 102),(R Z5802 u114 114),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u121 Z2944 121),Z6774,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4534 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u87 Z1178 87),Z5188,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u47 Z2207 47),Z6054,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3317,Z6976,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4745 u78 78) u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1415 u32 32),(R (R Z5456 u91 91) u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u48 (R u47 Z2461 47) 48),Z6304,(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,⟨Z3568,(R Z7168 u46 46),Z3568,Z3568⟩⟩,⟨⟨(R u47 Z721 47),(R Z4874 u78 78),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1706,(R Z5708 u103 103),Z1706,Z1706⟩,⟨(R u117 Z2743 117),(R Z6542 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3828,(R Z7388 u46 46),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3878,(R Z7446 u94 94),(R u1 Z11 1)⟩,⟨(R Z757 u111 111),(R (R Z4902 u78 78) u124 124),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1814 u103 103),(R (R (R Z5740 u103 103) u114 114) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2806,(R Z6614 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z176 1),Z4186,Z7673,(R u1 Z176 1)⟩,⟨Z1018,Z5074,Z1018,Z1018⟩,⟨Z2083,(R Z5836 u124 124),Z2083,Z2083⟩,⟨(R u57 Z3003 57),(R Z6835 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4587,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R Z5364 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2266,Z6134,Z2266,Z2266⟩,⟨Z3385,Z7062,Z3385,Z3385⟩⟩,⟨⟨Z619,(R (R Z4788 u78 78) u103 103),Z619,Z619⟩,⟨Z1499,(R (R Z5494 u91 91) u114 114),Z1499,Z1499⟩,⟨Z2639,(R Z6362 u94 94),Z2639,Z2639⟩,⟨Z3620,(R Z7205 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3996 u78 78),(R Z7475 u46 46),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R (R Z4955 u91 91) u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1853 68),Z5757,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2883 u64 64),Z6682,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z250 u38 38),(R (R Z4326 u91 91) u103 103),(R Z7739 u94 94),(R Z250 u38 38)⟩,⟨Z1090,(R Z5104 u103 103),Z1090,Z1090⟩,⟨Z2140,Z5871,Z2140,Z2140⟩,⟨(R Z3078 u64 64),(R Z6897 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4628 u114 114),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1316,(R Z5387 u124 124),Z1316,Z1316⟩,⟨(R Z2345 u111 111),Z6198,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3445,Z7086,Z3445,Z3445⟩⟩,⟨⟨Z654,(R (R Z4815 u78 78) u103 103),Z654,Z654⟩,⟨Z1572,(R Z5538 u103 103),Z1572,Z1572⟩,⟨Z2674,(R Z6434 u46 46),Z2674,Z2674⟩,⟨Z3697,Z7281,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4052,(R Z7522 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z916 u114 114),(R (R Z5006 u103 103) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u102 Z1954 102),(R Z5780 u124 124),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2932 121),Z6740,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z334,Z4388,Z7803,Z334⟩,⟨(R u87 Z1161 87),Z5163,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2180,Z5998,Z2180,Z2180⟩,⟨(R u128 Z3198 128),Z6935,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4726 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1347,(R Z5412 u124 124),Z1347,Z1347⟩,⟨(R u48 (R u47 Z2410 47) 48),Z6260,(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,⟨Z3503,(R Z7128 u94 94),Z3503,Z3503⟩⟩,⟨⟨(R u47 Z709 47),(R (R Z4858 u78 78) u103 103),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5562,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u53 Z2725 53),Z6498,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3776,(R Z7353 u94 94),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4108,(R Z7592 u94 94),(R u68 Z160 68)⟩,⟨(R u4 Z982 4),Z5028,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u102 Z1974 102),(R Z5806 u114 114),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u57 Z2948 57),(R Z6783 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4542 u103 103) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1182,Z5192,Z1182,Z1182⟩,⟨Z2224,Z6074,Z2224,Z2224⟩,⟨Z3331,(R (R Z6997 u46 46) u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z580 68),(R Z4749 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1431 96),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2507,Z6314,Z2507,Z2507⟩,⟨Z3578,Z7179,Z3578,Z3578⟩⟩,⟨⟨(R u47 Z725 47),(R (R Z4880 u78 78) u124 124),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R Z1735 u38 38),(R (R Z5714 u103 103) u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u117 Z2748 117),(R Z6549 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3835,Z7402,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R Z7451 u94 94),(R u1 Z15 1)⟩,⟨(R u48 Z771 48),Z4907,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u4 Z1822 4),(R (R Z5744 u103 103) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2817 53),Z6632,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4274,(R Z7692 u94 94),(R u65 Z206 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5080,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2105,(R Z5856 u114 114),Z2105,Z2105⟩,⟨(R u57 Z3013 57),(R Z6843 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z436,(R Z4599 u114 114),Z436,Z436⟩,⟨(R u121 Z1271 121),(R Z5369 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2290 u112 112),Z6148,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3413,Z7070,Z3413,Z3413⟩⟩,⟨⟨Z639,(R Z4795 u78 78),Z639,Z639⟩,⟨Z1508,(R (R Z5498 u91 91) u114 114),Z1508,Z1508⟩,⟨Z2658,Z6378,Z2658,Z2658⟩,⟨Z3637,Z7221,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4016 u78 78),(R Z7484 u46 46),(R u65 Z34 65)⟩,⟨Z879,(R Z4965 u91 91),Z879,Z879⟩,⟨(R u68 Z1860 68),(R Z5762 u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u128 Z2899 128),Z6716,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u102 Z270 102),(R (R Z4346 u91 91) u114 114),(R Z7757 u94 94),(R u102 Z270 102)⟩,⟨Z1108,(R Z5112 u124 124),Z1108,Z1108⟩,⟨(R Z2158 u46 46),Z5954,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6907 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z512,(R Z4674 u114 114),Z512,Z512⟩,⟨Z1330,Z5393,Z1330,Z1330⟩,⟨Z2380,Z6212,Z2380,Z2380⟩,⟨Z3470,(R Z7091 u46 46),Z3470,Z3470⟩⟩,⟨⟨Z660,(R Z4822 u78 78),Z660,Z660⟩,⟨(R u96 Z1583 96),Z5542,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2689,(R Z6456 u94 94),Z2689,Z2689⟩,⟨Z3719,Z7301,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4077 u103 103),Z7533,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z940 u23 23),(R Z5010 u103 103),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u102 Z1961 102),Z5785,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u121 Z2936 121),Z6748,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4414,(R Z7833 u46 46),(R u4 Z341 4)⟩,⟨(R u87 Z1166 87),(R Z5179 u114 114),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2186,(R Z6014 u46 46),Z2186,Z2186⟩,⟨(R u128 Z3242 128),Z6940,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4732,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1364,(R (R Z5420 u91 91) u103 103),Z1364,Z1364⟩,⟨(R u47 Z2414 47),Z6272,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3545,(R (R Z7133 u46 46) u94 94),Z3545,Z3545⟩⟩,⟨⟨Z713,(R (R Z4865 u78 78) u124 124),Z713,Z713⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5574 u114 114) u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u53 Z2732 53),Z6512,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3783,(R Z7360 u94 94),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4116,Z7641,(R u68 Z164 68)⟩,⟨(R u4 Z989 4),(R Z5042 u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1984,(R Z5811 u124 124),Z1984,Z1984⟩,⟨(R u57 Z2952 57),Z6788,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z384,(R Z4550 u103 103),Z384,Z384⟩,⟨(R u96 (R u87 Z1210 87) 96),(R Z5319 u91 91),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R Z2236 u111 111),Z6094,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3352,(R Z7005 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z587 68),(R Z4754 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1450,(R Z5465 u91 91),Z1450,Z1450⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6322,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3585,Z7188,Z3585,Z3585⟩⟩,⟨⟨Z736,(R (R Z4890 u78 78) u114 114),Z736,Z736⟩,⟨(R u102 Z1749 102),(R (R Z5719 u103 103) u114 114),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u117 Z2752 117),(R (R Z6556 u46 46) u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3858,(R Z7413 u94 94),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3976 u78 78),(R Z7457 u46 46),(R u65 Z21 65)⟩,⟨(R u96 Z792 96),Z4920,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u4 Z1831 4),(R Z5748 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6654,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4294,Z7700,(R u65 Z213 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5085 u124 124),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u121 Z2119 121),(R (R Z5861 u114 114) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3037 121),(R Z6852 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z459,Z4608,Z459,Z459⟩,⟨Z1288,Z5373,Z1288,Z1288⟩,⟨(R (R Z2294 u112 112) u124 124),Z6170,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3420,Z7074,Z3420,Z3420⟩⟩,⟨⟨Z645,(R (R Z4799 u78 78) u91 91),Z645,Z645⟩,⟨Z1518,(R Z5505 u91 91),Z1518,Z1518⟩,⟨Z2662,Z6402,Z2662,Z2662⟩,⟨Z3644,Z7242,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4032 u78 78),(R Z7502 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨Z888,Z4974,Z888,Z888⟩,⟨Z1865,Z5766,Z1865,Z1865⟩,⟨(R u128 Z2905 128),(R Z6727 u46 46),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z302 u23 23),(R Z4362 u91 91),Z7770,(R Z302 u23 23)⟩,⟨(R Z1124 u94 94),(R (R Z5142 u103 103) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2163,Z5970,Z2163,Z2163⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6915,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z518,Z4693,Z518,Z518⟩,⟨(R Z1337 u94 94),(R Z5404 u114 114),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u48 (R u47 Z2402 47) 48),Z6226,(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,⟨Z3489,(R Z7108 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z669,(R (R Z4849 u78 78) u103 103),Z669,Z669⟩,⟨(R u87 Z1593 87),Z5550,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R (R Z2713 u114 114) u124 124),Z6470,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3735,(R Z7310 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4082,(R Z7568 u94 94),(R u4 Z145 4)⟩,⟨(R u87 Z950 87),Z5017,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u102 Z1966 102),Z5792,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2940 121),(R Z6760 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4518 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u87 Z1174 87),Z5183,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2191,Z6038,Z2191,Z2191⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z6949 u94 94),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4737 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1397,(R Z5429 u91 91),Z1397,Z1397⟩,⟨(R u47 Z2419 47),Z6286,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3550,Z7158,Z3550,Z3550⟩⟩,⟨⟨Z717,(R (R Z4870 u78 78) u114 114),Z717,Z717⟩,⟨(R u1 Z1668 1),Z5583,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2739 117),Z6526,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3799,(R Z7379 u46 46),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4127,(R Z7646 u94 94),(R u68 Z168 68)⟩,⟨(R u68 Z1004 68),(R Z5048 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u48 Z2038 48),(R Z5815 u124 124),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2978 121),Z6800,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4558,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 (R u87 Z1217 87) 96),(R Z5329 u103 103),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨(R Z2240 u111 111),Z6112,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3359,Z7038,Z3359,Z3359⟩⟩,⟨⟨Z595,(R Z4760 u78 78),Z595,Z595⟩,⟨Z1472,(R Z5477 u91 91),Z1472,Z1472⟩,⟨Z2576,Z6330,Z2576,Z2576⟩,⟨Z3593,(R Z7192 u94 94),Z3593,Z3593⟩⟩,⟨⟨Z743,(R Z4894 u78 78),Z743,Z743⟩,⟨Z1782,(R Z5723 u103 103),Z1782,Z1782⟩,⟨(R u53 Z2758 53),Z6580,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3862,(R Z7424 u94 94),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,Z7442,(R u1 Z8 1)⟩,⟨(R Z754 u111 111),(R Z4899 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1799,(R Z5730 u103 103),Z1799,Z1799⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6606,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4166 u114 114),Z7655,(R u68 Z173 68)⟩,⟨(R u68 Z1013 68),(R Z5055 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z2068 102),(R Z5829 u124 124),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u57 Z3000 57),(R Z6825 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4578 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1228 96),(R Z5337 u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u48 Z2248 48),(R Z6129 u94 94),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3378,(R Z7049 u46 46),Z3378,Z3378⟩⟩,⟨⟨Z607,(R Z4767 u78 78),Z607,Z607⟩,⟨(R Z1496 u94 94),(R (R Z5485 u91 91) u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2623,Z6350,Z2623,Z2623⟩,⟨Z3603,(R Z7198 u46 46),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3988 u78 78),Z7469,(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z4949 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1838 4),Z5753,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2878,Z6668,Z2878,Z2878⟩⟩,⟨⟨Z228,Z4310,(R Z7735 u94 94),Z228⟩,⟨Z1076,(R Z5093 u91 91),Z1076,Z1076⟩,⟨(R u121 Z2128 121),(R Z5867 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3073 u64 64),Z6884,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z476,Z4618,Z476,Z476⟩,⟨Z1310,Z5382,Z1310,Z1310⟩,⟨Z2330,Z6186,Z2330,Z2330⟩,⟨Z3428,Z7083,Z3428,Z3428⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4809 u78 78) u91 91),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1565,(R Z5534 u103 103),Z1565,Z1565⟩,⟨Z2669,Z6426,Z2669,Z2669⟩,⟨Z3690,(R Z7255 u94 94),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z88,(R Z4046 u78 78),Z7516,Z88⟩,⟨(R Z913 u114 114),(R Z5002 u103 103),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u117 Z1914 117),(R Z5777 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2929 57),Z6737,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u87 Z315 87),(R Z4378 u103 103),Z7789,(R u87 Z315 87)⟩,⟨(R u87 Z1156 87),Z5156,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2175,(R Z5990 u94 94),Z2175,Z2175⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6928 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z532,Z4720,Z532,Z532⟩,⟨Z1343,(R Z5409 u124 124),Z1343,Z1343⟩,⟨(R u48 (R u47 Z2407 47) 48),Z6246,(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,⟨Z3498,Z7122,Z3498,Z3498⟩⟩,⟨⟨Z706,(R (R Z4855 u78 78) u103 103),Z706,Z706⟩,⟨(R u96 Z1638 96),Z5557,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2718 u114 114) u124 124),Z6486,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3763,(R Z7343 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4100 u114 114),Z7586,(R u4 Z156 4)⟩,⟨(R u4 Z976 4),Z5025,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z1971 102),(R Z5803 u114 114),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u121 Z2945 121),(R Z6775 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4536 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u87 Z1179 87),Z5189,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2213,Z6058,Z2213,Z2213⟩,⟨Z3319,(R Z6982 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z566 4),(R Z4746 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1418,(R (R (R Z5458 u91 91) u103 103) u114 114),Z1418,Z1418⟩,⟨(R u48 (R u47 Z2463 47) 48),Z6306,(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,⟨Z3570,Z7173,Z3570,Z3570⟩⟩,⟨⟨Z722,(R Z4875 u78 78),Z722,Z722⟩,⟨Z1712,(R Z5709 u103 103),Z1712,Z1712⟩,⟨(R u117 Z2744 117),(R Z6544 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3829,Z7398,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R Z7447 u94 94),(R u1 Z12 1)⟩,⟨Z758,(R Z4903 u78 78),Z758,Z758⟩,⟨Z1815,(R (R Z5741 u103 103) u114 114),Z1815,Z1815⟩,⟨(R u53 Z2807 53),(R Z6616 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4188,Z7676,(R u1 Z180 1)⟩,⟨Z1023,(R Z5077 u103 103),Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z5837,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3010 57),(R Z6839 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4588,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z5365 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2270,Z6138,Z2270,Z2270⟩,⟨Z3386,(R Z7064 u46 46),Z3386,Z3386⟩⟩,⟨⟨Z621,(R Z4791 u78 78),Z621,Z621⟩,⟨Z1505,(R (R Z5495 u91 91) u114 114),Z1505,Z1505⟩,⟨Z2647,Z6366,Z2647,Z2647⟩,⟨Z3632,Z7213,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4008 u78 78) u103 103),Z7477,(R u65 Z31 65)⟩,⟨Z859,(R (R Z4960 u91 91) u114 114),Z859,Z859⟩,⟨(R u68 Z1854 68),(R Z5758 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u128 Z2890 128),(R Z6694 u46 46),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R Z251 u38 38),(R (R Z4328 u91 91) u103 103),(R Z7746 u94 94),(R Z251 u38 38)⟩,⟨Z1093,Z5107,Z1093,Z1093⟩,⟨Z2145,(R Z5872 u124 124),Z2145,Z2145⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6901,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4638 u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1317,Z5388,Z1317,Z1317⟩,⟨Z2346,Z6202,Z2346,Z2346⟩,⟨Z3456,Z7087,Z3456,Z3456⟩⟩,⟨⟨Z655,(R Z4816 u78 78),Z655,Z655⟩,⟨(R (R Z1578 u23 23) u32 32),(R (R Z5539 u103 103) u124 124),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2677,Z6442,Z2677,Z2677⟩,⟨Z3707,Z7295,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4060,(R Z7525 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨Z917,(R Z5007 u103 103),Z917,Z917⟩,⟨(R u102 Z1955 102),Z5782,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2933 121),Z6742,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4398 u114 114),Z7806,(R u4 Z335 4)⟩,⟨(R u87 Z1163 87),Z5164,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2183,Z6002,Z2183,Z2183⟩,⟨(R Z3209 u94 94),(R Z6936 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z544 u91 91),Z4729,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1349,Z5414,Z1349,Z1349⟩,⟨(R u48 (R u47 Z2411 47) 48),Z6262,(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,⟨Z3505,(R Z7129 u94 94),Z3505,Z3505⟩⟩,⟨⟨Z710,(R Z4859 u78 78),Z710,Z710⟩,⟨(R u96 Z1649 96),Z5564,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2726 53),Z6502,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3778,(R Z7356 u94 94),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4110 u124 124),Z7599,(R u68 Z161 68)⟩,⟨(R u4 Z984 4),Z5031,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u102 Z1975 102),Z5807,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u57 Z2949 57),Z6784,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4544 u103 103) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5313 u91 91),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2225,Z6078,Z2225,Z2225⟩,⟨Z3337,(R Z6999 u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z581 68),(R Z4750 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1432 96),(R (R Z5462 u91 91) u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6316,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3581,Z7182,Z3581,Z3581⟩⟩,⟨⟨Z732,(R Z4881 u78 78),Z732,Z732⟩,⟨Z1736,(R Z5715 u103 103),Z1736,Z1736⟩,⟨(R u117 Z2749 117),(R Z6550 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3837,Z7405,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,Z7453,(R u1 Z17 1)⟩,⟨(R u48 Z773 48),(R Z4915 u114 114),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u4 Z1825 4),(R Z5745 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2818 53),Z6634,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4278,(R (R Z7693 u46 46) u94 94),(R u65 Z207 65)⟩,⟨(R u117 Z1056 117),(R Z5082 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2112 121),(R Z5858 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3014 57),(R (R Z6844 u46 46) u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z440,(R Z4600 u114 114),Z440,Z440⟩,⟨(R u121 Z1279 121),(R (R Z5370 u103 103) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2291 u112 112) u124 124),Z6150,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3415,Z7071,Z3415,Z3415⟩⟩,⟨⟨Z640,(R (R Z4796 u78 78) u124 124),Z640,Z640⟩,⟨Z1509,(R (R Z5500 u91 91) u124 124),Z1509,Z1509⟩,⟨Z2659,Z6382,Z2659,Z2659⟩,⟨Z3639,(R Z7228 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4018 u78 78),(R Z7491 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨Z882,(R Z4968 u103 103),Z882,Z882⟩,⟨(R u68 Z1862 68),Z5763,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u128 Z2902 128),Z6717,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4350 u91 91),(R (R Z7759 u46 46) u94 94),(R Z275 u78 78)⟩,⟨Z1114,Z5113,Z1114,Z1114⟩,⟨(R Z2159 u46 46),Z5958,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6908,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z514,(R Z4676 u114 114),Z514,Z514⟩,⟨Z1334,(R Z5394 u124 124),Z1334,Z1334⟩,⟨(R u102 Z2382 102),Z6214,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3471,Z7093,Z3471,Z3471⟩⟩,⟨⟨Z663,(R (R Z4823 u78 78) u124 124),Z663,Z663⟩,⟨(R u96 (R u87 Z1587 87) 96),Z5543,(R u96 (R u87 Z1587 87) 96),(R u96 (R u87 Z1587 87) 96)⟩,⟨Z2690,Z6458,Z2690,Z2690⟩,⟨Z3726,Z7302,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4078 u103 103),Z7534,(R u68 (R u65 Z118 65) 68)⟩,⟨Z941,(R Z5011 u103 103),Z941,Z941⟩,⟨(R u102 Z1963 102),(R Z5787 u124 124),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2937 121),Z6749,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4416,Z7835,(R u4 Z345 4)⟩,⟨(R u87 Z1167 87),(R (R Z5180 u114 114) u124 124),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2187,Z6022,Z2187,Z2187⟩,⟨(R u128 Z3244 128),Z6941,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4733 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1367,(R Z5421 u91 91),Z1367,Z1367⟩,⟨(R u47 Z2415 47),Z6274,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3546,(R Z7135 u94 94),Z3546,Z3546⟩⟩,⟨⟨(R u47 Z714 47),(R Z4866 u78 78),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5575 u114 114),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u53 Z2735 53),Z6514,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3784,(R Z7366 u46 46),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4118,(R Z7643 u94 94),(R u68 Z165 68)⟩,⟨(R u4 Z990 4),(R (R Z5044 u114 114) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u47 Z1986 47),Z5812,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2953 57),(R Z6789 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z387,(R Z4552 u103 103),Z387,Z387⟩,⟨(R u87 Z1212 87),(R Z5323 u91 91),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2237 u111 111),Z6102,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3353,Z7007,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4757 u78 78) u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1469,(R (R Z5467 u91 91) u114 114),Z1469,Z1469⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6324,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3586,Z7189,Z3586,Z3586⟩⟩,⟨⟨Z737,(R (R (R Z4891 u78 78) u114 114) u124 124),Z737,Z737⟩,⟨(R Z1762 u114 114),(R Z5720 u103 103),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2754 53),(R Z6562 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3859,Z7418,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3978 u78 78),Z7459,(R u65 Z22 65)⟩,⟨(R (R Z806 u78 78) u112 112),(R Z4937 u91 91),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u4 Z1833 4),(R Z5749 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2843 117),Z6656,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4298,(R Z7701 u46 46),(R u65 Z214 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5086,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u121 Z2121 121),(R Z5862 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3039 121),Z6854,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z461,(R Z4610 u124 124),Z461,Z461⟩,⟨Z1299,Z5374,Z1299,Z1299⟩,⟨Z2295,Z6174,Z2295,Z2295⟩,⟨Z3422,Z7076,Z3422,Z3422⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4802 u78 78) u91 91) u103 103),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1519,(R (R Z5507 u91 91) u124 124),Z1519,Z1519⟩,⟨Z2665,Z6406,Z2665,Z2665⟩,⟨Z3645,(R Z7248 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4036 u78 78),Z7507,(R u68 (R u65 Z62 65) 68)⟩,⟨Z890,Z4975,Z890,Z890⟩,⟨Z1871,Z5767,Z1871,Z1871⟩,⟨Z2908,Z6732,Z2908,Z2908⟩⟩,⟨⟨Z303,(R Z4364 u91 91),Z7771,Z303⟩,⟨Z1125,(R Z5146 u103 103),Z1125,Z1125⟩,⟨Z2164,Z5974,Z2164,Z2164⟩,⟨Z3158,Z6917,Z3158,Z3158⟩⟩,⟨⟨Z519,Z4714,Z519,Z519⟩,⟨Z1338,(R (R Z5405 u114 114) u124 124),Z1338,Z1338⟩,⟨(R u48 (R u47 Z2403 47) 48),Z6234,(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,⟨Z3491,Z7112,Z3491,Z3491⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4850 u78 78) u103 103),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u87 Z1594 87),Z5551,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6472,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3737,(R Z7328 u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4088,Z7572,(R u4 Z152 4)⟩,⟨(R u87 Z956 87),(R Z5018 u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u102 Z1967 102),(R Z5793 u124 124),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u121 Z2941 121),Z6764,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4520 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u87 Z1175 87),(R Z5184 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u47 Z2194 47),Z6042,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6961 u94 94),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4740 u78 78) u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1398,(R Z5430 u91 91),Z1398,Z1398⟩,⟨(R u47 Z2420 47),Z6294,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3563,(R Z7159 u46 46),Z3563,Z3563⟩⟩,⟨⟨(R u47 Z718 47),(R Z4871 u78 78),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u65 Z1689 65),(R Z5584 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2740 117),(R Z6534 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3823,Z7381,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4130 u91 91),(R Z7647 u94 94),(R u68 Z169 68)⟩,⟨(R u68 Z1006 68),Z5050,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u48 Z2039 48),Z5816,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 Z2979 121),Z6801,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4559,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 Z1219 96),Z5331,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2241 u111 111),Z6114,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3372,Z7042,Z3372,Z3372⟩⟩,⟨⟨Z599,(R Z4763 u78 78),Z599,Z599⟩,⟨Z1473,(R (R Z5478 u91 91) u124 124),Z1473,Z1473⟩,⟨Z2581,Z6332,Z2581,Z2581⟩,⟨Z3595,Z7193,Z3595,Z3595⟩⟩,⟨⟨Z745,(R (R Z4895 u78 78) u124 124),Z745,Z745⟩,⟨Z1787,(R Z5724 u103 103),Z1787,Z1787⟩,⟨(R u53 Z2760 53),(R Z6586 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3866,Z7428,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3876,(R Z7444 u94 94),(R u1 Z9 1)⟩,⟨(R Z755 u111 111),(R Z4900 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1805,(R Z5731 u103 103),Z1805,Z1805⟩,⟨(R u117 Z2788 117),Z6608,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4181,Z7658,(R u68 Z174 68)⟩,⟨(R u68 Z1015 68),Z5056,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z2072 102),Z5834,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z3001 57),(R Z6829 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4582,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,Z5338,Z1235,Z1235⟩,⟨(R u48 Z2254 48),(R Z6130 u94 94),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3382,Z7053,Z3382,Z3382⟩⟩,⟨⟨Z609,(R (R Z4784 u78 78) u91 91),Z609,Z609⟩,⟨(R Z1497 u94 94),(R Z5486 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2634,Z6354,Z2634,Z2634⟩,⟨Z3606,Z7200,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3992 u78 78) u91 91),Z7472,(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z4950,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),(R Z5755 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2880 u64 64),(R Z6673 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z242,Z4311,(R Z7736 u94 94),Z242⟩,⟨Z1087,(R Z5100 u91 91),Z1087,Z1087⟩,⟨Z2136,Z5868,Z2136,Z2136⟩,⟨(R Z3074 u64 64),Z6886,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z482,Z4620,Z482,Z482⟩,⟨Z1311,Z5385,Z1311,Z1311⟩,⟨(R Z2342 u111 111),Z6190,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3430,Z7084,Z3430,Z3430⟩⟩,⟨⟨Z651,(R (R Z4811 u78 78) u91 91),Z651,Z651⟩,⟨Z1566,(R (R Z5536 u103 103) u114 114),Z1566,Z1566⟩,⟨Z2670,Z6428,Z2670,Z2670⟩,⟨Z3691,Z7259,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4048 u78 78),Z7517,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z914 u114 114),(R Z5003 u103 103),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u117 Z1917 117),(R Z5778 u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2930 121),(R Z6738 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u87 Z321 87),(R Z4380 u103 103),(R Z7792 u46 46),(R u87 Z321 87)⟩,⟨(R u87 Z1158 87),Z5157,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2176,(R Z5992 u94 94),Z2176,Z2176⟩,⟨(R Z3183 u46 46),Z6930,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4722 u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1344,Z5410,Z1344,Z1344⟩,⟨(R u48 (R u47 Z2408 47) 48),Z6250,(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,⟨Z3500,Z7123,Z3500,Z3500⟩⟩,⟨⟨Z707,(R (R (R Z4856 u78 78) u103 103) u124 124),Z707,Z707⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5558,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u53 Z2721 53),(R Z6493 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3764,Z7344,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4104,(R Z7588 u94 94),(R u4 Z157 4)⟩,⟨(R u4 Z978 4),(R Z5026 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u102 Z1972 102),(R (R Z5804 u114 114) u124 124),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2946,Z6781,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z367 68),(R Z4538 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u87 Z1180 87),(R Z5190 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2219,(R Z6062 u94 94),Z2219,Z2219⟩,⟨Z3321,(R Z6992 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z574 68),(R Z4747 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1419 u32 32),(R (R Z5459 u91 91) u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u48 Z2472 48),(R Z6310 u94 94),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3574,Z7176,Z3574,Z3574⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z4877 u78 78) u114 114),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1726,(R Z5712 u103 103),Z1726,Z1726⟩,⟨(R u117 Z2745 117),(R Z6546 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3830,Z7400,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R Z7448 u94 94),(R u1 Z13 1)⟩,⟨(R u48 Z762 48),Z4905,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R Z1816 u103 103),(R (R Z5742 u103 103) u114 114),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2808 53),Z6622,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4258,(R Z7688 u94 94),(R u1 Z186 1)⟩,⟨(R u53 Z1032 53),Z5078,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2089 57),(R (R Z5854 u114 114) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3011 57),(R Z6840 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4590,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R (R Z5367 u103 103) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2272,Z6142,Z2272,Z2272⟩,⟨Z3390,Z7068,Z3390,Z3390⟩⟩,⟨⟨Z637,(R (R Z4793 u78 78) u114 114),Z637,Z637⟩,⟨Z1506,(R (R (R Z5496 u91 91) u114 114) u124 124),Z1506,Z1506⟩,⟨Z2648,Z6370,Z2648,Z2648⟩,⟨Z3633,(R Z7217 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4010 u78 78),(R Z7479 u46 46),(R u65 Z32 65)⟩,⟨Z864,(R Z4962 u91 91),Z864,Z864⟩,⟨(R u68 Z1857 68),Z5759,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u128 Z2893 128),Z6713,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z254 u38 38),(R Z4330 u91 91),(R Z7754 u94 94),(R Z254 u38 38)⟩,⟨Z1098,(R Z5109 u114 114),Z1098,Z1098⟩,⟨Z2151,Z5895,Z2151,Z2151⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6902,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z492 u78 78),Z4642,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1328,Z5389,Z1328,Z1328⟩,⟨(R Z2347 u111 111),Z6206,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3458,Z7089,Z3458,Z3458⟩⟩,⟨⟨Z657,(R Z4817 u78 78),Z657,Z657⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5540 u103 103),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2680,Z6450,Z2680,Z2680⟩,⟨Z3710,(R Z7297 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4064 u91 91),(R Z7526 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨Z926,(R Z5008 u103 103),Z926,Z926⟩,⟨(R u102 Z1957 102),(R Z5783 u124 124),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2934 121),(R Z6744 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4406,Z7810,(R u4 Z339 4)⟩,⟨(R u87 Z1164 87),Z5171,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2184,Z6006,Z2184,Z2184⟩,⟨Z3211,Z6937,Z3211,Z3211⟩⟩,⟨⟨(R Z545 u91 91),Z4730,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1358,(R Z5416 u124 124),Z1358,Z1358⟩,⟨(R u47 Z2412 47),Z6266,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3531,(R Z7131 u94 94),Z3531,Z3531⟩⟩,⟨⟨Z711,(R Z4860 u78 78),Z711,Z711⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5565,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u53 Z2729 53),Z6506,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3780,(R Z7357 u94 94),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4112 u124 124),Z7621,(R u68 Z162 68)⟩,⟨(R u4 Z986 4),Z5032,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u102 Z1976 102),(R Z5808 u124 124),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u57 Z2950 57),Z6785,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4546 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z5316 u91 91) u103 103),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2230,Z6082,Z2230,Z2230⟩,⟨Z3341,Z7003,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z583 68),(R Z4752 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5463 u91 91) u103 103),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6318,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3582,(R Z7184 u46 46),Z3582,Z3582⟩⟩,⟨⟨Z733,(R Z4882 u78 78),Z733,Z733⟩,⟨(R Z1738 u38 38),(R Z5716 u103 103),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u117 Z2750 117),(R Z6552 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3840,Z7409,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,Z7455,(R u1 Z18 1)⟩,⟨(R Z779 u32 32),Z4916,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u4 Z1827 4),(R Z5746 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2820 53),(R Z6638 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4282,(R Z7695 u94 94),(R u65 Z208 65)⟩,⟨(R u117 Z1058 117),Z5083,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2115 121),(R Z5859 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3015 57),(R Z6846 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z447,Z4604,Z447,Z447⟩,⟨(R u121 Z1280 121),(R Z5371 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2292 u124 124),(R Z6154 u46 46),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3417,(R Z7072 u94 94),Z3417,Z3417⟩⟩,⟨⟨Z641,(R Z4797 u78 78),Z641,Z641⟩,⟨Z1510,(R Z5502 u91 91),Z1510,Z1510⟩,⟨Z2660,(R Z6386 u46 46),Z2660,Z2660⟩,⟨Z3641,Z7232,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4020 u78 78),Z7499,(R u4 (R u1 Z37 1) 4)⟩,⟨Z885,Z4969,Z885,Z885⟩,⟨(R u68 Z1863 68),Z5764,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u128 Z2903 128),Z6719,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z281,(R Z4354 u91 91),(R Z7761 u94 94),Z281⟩,⟨Z1121,Z5114,Z1121,Z1121⟩,⟨(R Z2161 u46 46),Z5962,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6912,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z515,(R (R Z4682 u114 114) u124 124),Z515,Z515⟩,⟨(R Z1335 u94 94),Z5396,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u102 Z2391 102),(R Z6218 u46 46),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3472,(R Z7097 u94 94),Z3472,Z3472⟩⟩,⟨⟨Z664,(R Z4824 u78 78),Z664,Z664⟩,⟨(R u96 (R u87 Z1588 87) 96),(R Z5545 u114 114),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2698,Z6462,Z2698,Z2698⟩,⟨Z3732,(R Z7303 u46 46),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4079 u103 103),Z7537,(R u4 Z143 4)⟩,⟨(R Z942 u23 23),Z5012,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u102 Z1964 102),Z5788,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u121 Z2938 121),(R Z6754 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4418,(R Z7838 u46 46),(R u4 Z346 4)⟩,⟨(R u87 Z1169 87),(R Z5181 u114 114),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2188,Z6030,Z2188,Z2188⟩,⟨(R u128 Z3246 128),(R Z6942 u46 46),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4735 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,(R Z5422 u91 91),Z1394,Z1394⟩,⟨(R u47 Z2416 47),(R Z6278 u46 46),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3547,Z7139,Z3547,Z3547⟩⟩,⟨⟨(R u47 Z715 47),(R Z4867 u78 78),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u1 Z1663 1),(R Z5576 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2737 117),(R Z6518 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3787,Z7368,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4120,(R Z7644 u94 94),(R u68 Z166 68)⟩,⟨(R u68 Z999 68),(R Z5045 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u47 Z1995 47),Z5813,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2955 57),Z6791,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4554,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R (R Z5324 u91 91) u124 124),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨(R Z2238 u111 111),Z6106,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3355,(R Z7018 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z590 68),(R Z4758 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1470,(R Z5472 u91 91),Z1470,Z1470⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6326,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3589,Z7190,Z3589,Z3589⟩⟩,⟨⟨Z739,(R (R Z4892 u78 78) u114 114),Z739,Z739⟩,⟨Z1765,(R Z5721 u103 103),Z1765,Z1765⟩,⟨(R u53 Z2755 53),Z6570,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3860,Z7421,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3980 u78 78),Z7462,(R u65 Z23 65)⟩,⟨(R u1 Z814 1),Z4938,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1834 4),(R (R Z5750 u103 103) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6658 u46 46),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4302 u124 124),(R Z7719 u46 46),(R u65 Z218 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5087,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u121 Z2123 121),Z5864,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6870 u46 46),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z462,(R Z4612 u124 124),Z462,Z462⟩,⟨Z1300,(R Z5376 u114 114),Z1300,Z1300⟩,⟨(R Z2320 u46 46),Z6176,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3424,Z7077,Z3424,Z3424⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4803 u78 78) u91 91),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1520,(R Z5508 u91 91),Z1520,Z1520⟩,⟨Z2666,(R Z6410 u94 94),Z2666,Z2666⟩,⟨Z3647,(R Z7251 u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4038 u78 78) u124 124),Z7510,(R u68 (R u65 Z63 65) 68)⟩,⟨Z895,(R Z4976 u124 124),Z895,Z895⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5774 u114 114),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u57 Z2917 57),Z6733,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z304 u23 23),(R Z4366 u91 91),Z7782,(R Z304 u23 23)⟩,⟨(R Z1126 u94 94),(R Z5147 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2166,Z5978,Z2166,Z2166⟩,⟨(R (R Z3179 u46 46) u64 64),Z6920,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z520,Z4717,Z520,Z520⟩,⟨(R Z1339 u94 94),(R Z5406 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u48 (R u47 Z2404 47) 48),Z6236,(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,⟨Z3493,(R Z7114 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4851 u78 78) u103 103),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1595,Z5554,Z1595,Z1595⟩,⟨(R Z2715 u114 114),Z6474,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3756,(R Z7333 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4090,Z7576,(R u4 Z153 4)⟩,⟨(R Z967 u91 91),Z5020,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u102 Z1968 102),Z5794,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2942 121),(R Z6769 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4522 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u87 Z1176 87),Z5185,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u47 Z2196 47),Z6046,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6965,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4742 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1403,(R (R Z5454 u91 91) u103 103),Z1403,Z1403⟩,⟨(R u47 Z2421 47),Z6298,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3564,(R Z7163 u46 46),Z3564,Z3564⟩⟩,⟨⟨Z719,(R Z4872 u78 78),Z719,Z719⟩,⟨(R u65 Z1698 65),(R Z5585 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2741 117),(R Z6538 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3826,(R Z7384 u46 46),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4134,(R (R Z7648 u46 46) u94 94),(R u68 Z170 68)⟩,⟨(R u68 Z1008 68),(R Z5051 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u48 Z2047 48),(R Z5823 u114 114),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2982 121),(R Z6808 u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4566 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1222 96),Z5332,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2242,Z6118,Z2242,Z2242⟩,⟨Z3373,(R Z7043 u94 94),Z3373,Z3373⟩⟩,⟨⟨Z602,(R Z4764 u78 78),Z602,Z602⟩,⟨Z1485,(R Z5479 u91 91),Z1485,Z1485⟩,⟨Z2582,(R Z6334 u46 46),Z2582,Z2582⟩,⟨Z3596,Z7194,Z3596,Z3596⟩⟩,⟨⟨Z748,(R Z4896 u78 78),Z748,Z748⟩,⟨Z1788,(R (R Z5726 u103 103) u114 114),Z1788,Z1788⟩,⟨(R u53 Z2762 53),(R Z6588 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3868,Z7429,Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32858 ok32858)
