import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s24765 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117656804573212) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 1035914782559535134) (lf 7046766631) (lf 7046766631)) (node (lf 131405666967751) (lf 6493893502061884063756) (lf 131405666967751) (lf 131405666967751)) (node (lf 1085498367919587504) (lf 103365099634724) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11476770955) (lf 13825064965) (lf 11476770955) (lf 11476770955)) (node (lf 131404458762415) (lf 11677564974) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232775721031) (lf 118756651761676) (lf 52232775721031) (lf 52232775721031)) (node (lf 135255501242552) (lf 118759873036376) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1466515) (lf 1144031962157006934) (lf 1466515) (lf 1466515)) (node (lf 3825639465) (lf 125358553464916) (lf 3825639465) (lf 3825639465)) (node (lf 14497218720) (lf 675621314274443284) (lf 14497218720) (lf 14497218720)) (lf 3178785)) (node (node (lf 1302559) (lf 1026933971449659420) (lf 1302559) (lf 1302559)) (node (lf 127008023044291) (lf 9371981930616901648462) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133264657432618) (lf 104463671738390) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3318163))) (node (node (node (lf 1204363) (lf 1144001175697211422) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 9371900839435329765406) (lf 15637881001) (lf 15637881001)) (node (lf 14027448521) (lf 855766401967898636) (lf 14027448521) (lf 14027448521)) (node (lf 2007267) (lf 114360350015526) (lf 2007267) (lf 2007267))) (node (node (lf 94567664820356) (lf 17046683653) (lf 94567664820356) (lf 94567664820356)) (node (lf 3288703017) (lf 8486430111093989425198) (lf 3288703017) (lf 3288703017)) (node (lf 972895731106496662) (lf 675618015739559950) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1139544861982818492) (lf 14497071192) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10256524826167014998022) (lf 927828389891653660) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550824107) (lf 138554572243056) (lf 12550824107) (lf 12550824107)) (node (lf 128108474179749) (lf 855780696156143636) (lf 128108474179749) (lf 128108474179749)) (lf 3408175)) (node (node (lf 2214846493) (lf 1035953265466703900) (lf 2214846493) (lf 2214846493)) (node (lf 7047094345) (lf 9371981942711529554020) (lf 7047094345) (lf 7047094345)) (node (lf 7584194605) (lf 7674584212968361459744) (lf 7584194605) (lf 7584194605)) (lf 3342697))) (node (node (node (lf 122887) (lf 1035922481221517356) (lf 122887) (lf 122887)) (node (lf 11068532859376786292772) (lf 9371729710346070769708) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14430134467) (lf 7969732107153134878732) (lf 14430134467) (lf 14430134467)) (node (lf 7852433461) (lf 108863462883376) (lf 7852433461) (lf 7852433461))) (node (node (lf 7600842271574581174406) (lf 125351037075461) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1080961229026328720) (lf 954862082686812212) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384969) (lf 747675609777618958) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 8560226107782356140102) (lf 3547567) (lf 3547567))) (node (node (lf 2214797333) (lf 1144008871808172060) (lf 2214797333) (lf 2214797333)) (node (lf 139650796044446) (lf 8855392020763685584954) (lf 139650796044446) (lf 139650796044446)) (node (lf 9076870068535266394310) (lf 8117450179329202356244) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522881)) (node (node (lf 55528894275619) (lf 783713201681711134) (lf 55528894275619) (lf 55528894275619)) (node (lf 13893197963) (lf 124807187529760) (lf 13893197963) (lf 13893197963)) (node (lf 8523751535) (lf 972880884343177248) (lf 8523751535) (lf 8523751535)) (lf 3187075))) (node (node (node (lf 1646727) (lf 1080959577006932014) (lf 1646727) (lf 1646727)) (node (lf 8707709974640019669132) (lf 963864884029259820) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307530437) (lf 990895281510514700) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023655) (lf 114361557975096) (lf 2023655) (lf 2023655))) (node (node (lf 14026940559) (lf 1135020364855738446) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740197) (lf 13825065036) (lf 101716973740197) (lf 101716973740197)) (node (lf 2072797) (lf 882783598598979598) (lf 2072797) (lf 2072797)) (node (lf 3260687) (lf 15570108510) (lf 3260687) (lf 3260687))) (node (node (lf 7969822190145161576596) (lf 16107044892) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 55531042086981) (lf 1135024762163740748) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257833) (lf 7305631311597431685142) (lf 15638257833) (lf 15638257833)) (lf 3178833)) (node (node (lf 1368103) (lf 113260301500446) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114897932) (lf 1540195) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718415) (lf 936836689732173856) (lf 17114718415) (lf 17114718415)) (lf 95666437472263)))) (node (node (node (node (lf 548875) (lf 131948911755269) (lf 548875) (lf 548875)) (node (lf 3825606697) (lf 7822347315643144585246) (lf 3825606697) (lf 3825606697)) (node (lf 936862535504150670) (lf 639588119208902668) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1085497268139327664) (lf 12752027684) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 13624270987) (lf 15301640197) (lf 13624270987) (lf 13624270987)) (node (lf 131404458745999) (lf 126455514972206) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232641470535) (lf 127552744914956) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007675) (lf 1540190) (lf 1007675) (lf 1007675))) (node (node (lf 46732801187861) (lf 1144039658738401380) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716906541208) (lf 125358687682646) (lf 101716906541208) (lf 101716906541208)) (node (lf 1876195) (lf 855771900062990356) (lf 1876195) (lf 1876195)) (lf 3195173)) (node (node (lf 52228882882575) (lf 1144027563506122780) (lf 52228882882575) (lf 52228882882575)) (node (lf 8486466154191170060422) (lf 8855464092651374805076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 8117459187627968741398) (lf 1941675) (lf 1941675)) (lf 3391845))) (node (node (node (lf 1597587) (lf 11543085061) (lf 1597587) (lf 1597587)) (node (lf 3959775243) (lf 9371909846634584522782) (lf 3959775243) (lf 3959775243)) (node (lf 16174948553) (lf 6493974566855176880140) (lf 16174948553) (lf 16174948553)) (node (lf 2023635) (lf 103365904941104) (lf 2023635) (lf 2023635))) (node (node (lf 81604190059559036492267526) (lf 102263507484730) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7583703057) (lf 9371900848231422787630) (lf 7583703057) (lf 7583703057)) (node (lf 1108003719927611542) (lf 6789122473134578204686) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1720444884832141406) (lf 15570813032) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 118207768879251) (lf 1035914782559158300) (lf 118207768879251) (lf 118207768879251)) (node (lf 139100906021037) (lf 954865381221695546) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003056068993060733092) (lf 7305739396888977145876) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211577)) (node (node (lf 10625473221738958618640) (lf 1135033558256893980) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14564270279) (lf 124803965763596) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 8560036935707285307424) (lf 8389501005) (lf 8389501005)) (lf 3506539))) (node (node (node (lf 1171591) (lf 1135001673158066220) (lf 1171591) (lf 1171591)) (node (lf 97318390292645) (lf 116559775957036) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 846773496364531724) (lf 1744981) (lf 1744981)) (node (lf 2007221) (lf 114361021104176) (lf 2007221) (lf 2007221))) (node (node (lf 2214731791) (lf 131950455947340) (lf 2214731791) (lf 2214731791)) (node (lf 3959857203) (lf 7896134304032744914996) (lf 3959857203) (lf 3959857203)) (node (lf 14564368537) (lf 96766553096206) (lf 14564368537) (lf 14564368537)) (node (lf 3227913) (lf 120959567364166) (lf 3227913) (lf 3227913))) (node (node (lf 5972959257) (lf 927840484519739420) (lf 5972959257) (lf 5972959257)) (node (lf 21475295264) (lf 8855464078357723643962) (lf 21475295264) (lf 21475295264)) (node (lf 1908841) (lf 108861583835156) (lf 1908841) (lf 1908841)) (lf 3260741)) (node (node (lf 95119098552483) (lf 8412499010814847860766) (lf 95119098552483) (lf 95119098552483)) (node (lf 51132458688581) (lf 936838889090973732) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449927759) (lf 936853186835775520) (lf 7449927759) (lf 7449927759)) (lf 3416479))) (node (node (node (lf 1646725) (lf 1144009971924451374) (lf 1646725) (lf 1646725)) (node (lf 26941189349391) (lf 8855364991469339918380) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510599237781) (lf 990896381022142476) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781975) (lf 12752224350) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879587985) (lf 1026937269984591877) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447573) (lf 15435874380) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641437727) (lf 114358739402766) (lf 52232641437727) (lf 52232641437727)) (lf 3293461)) (node (node (lf 1532063) (lf 954865381221548060) (lf 1532063) (lf 1532063)) (node (lf 1026930679425286276) (lf 1144046255204073548) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175145161) (lf 8560009908611962896406) (lf 16175145161) (lf 16175145161)) (lf 3391829)) (node (node (lf 127004935774371) (lf 126454441230366) (lf 127004935774371) (lf 127004935774371)) (node (lf 52232238784583) (lf 15235317828) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129454063665) (lf 118757993938976) (lf 62129454063665) (lf 62129454063665)) (lf 98964972404764)))) (node (node (node (node (lf 1138821) (lf 10603446279) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 8855364983772758523934) (lf 11879653543) (lf 11879653543)) (node (lf 1071970524325265550) (lf 855765302456254476) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958515) (lf 8117459195324550135844) (lf 958515) (lf 958515))) (node (node (lf 42333143932939) (lf 15436128358) (lf 42333143932939) (lf 42333143932939)) (node (lf 8781505959783715651726) (lf 7822257252446690033710) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038389123694614) (lf 8117234003248553295886) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436586065756252) (lf 990899682912469060) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 117110136283283) (lf 1135039056419192944) (lf 117110136283283) (lf 117110136283283)) (node (lf 172631513325610) (lf 139652339056726) (lf 172631513325610) (lf 172631513325610)) (node (lf 1876069) (lf 720657310548230164) (lf 1876069) (lf 1876069)) (lf 3309863)) (node (node (lf 12819112095) (lf 1080980466318344220) (lf 12819112095) (lf 12819112095)) (node (lf 4899528773) (lf 9372081013107238862932) (lf 4899528773) (lf 4899528773)) (node (lf 1859787) (lf 8117540252421261557782) (lf 1859787) (lf 1859787)) (lf 3539301))) (node (node (node (lf 106501) (lf 94566926090284) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 9298194927933650157598) (lf 11611234443) (lf 11611234443)) (node (lf 5839167571) (lf 7305631306099873546252) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 990896383438061616) (lf 1728691) (lf 1728691))) (node (node (lf 96217938927759) (lf 1080966174076698682) (lf 96217938927759) (lf 96217938927759)) (node (lf 132503030849709) (lf 9372026949020989390894) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691760790363645214744) (lf 7674566188674247294990) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140204243271870) (lf 936856480941473860) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 7895918115861830975622) (lf 11543085084) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 138551150198956) (lf 1144016568389828666) (lf 138551150198956) (lf 138551150198956)) (node (lf 108203214782563847118798918) (lf 990895282047385620) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391803)) (node (node (lf 2617548835) (lf 1144052852273938460) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 124807187431444) (lf 15638012101) (lf 15638012101)) (node (lf 16980517101) (lf 7674638256163890004000) (lf 16980517101) (lf 16980517101)) (lf 3457393))) (node (node (node (lf 598033) (lf 11678031918) (lf 598033) (lf 598033)) (node (lf 130304007577765) (lf 131952938975276) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933972254741) (lf 8117360102938608271372) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547861) (lf 127555160834096) (lf 16443547861) (lf 16443547861))) (node (node (lf 3288473613) (lf 139647037456460) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 12482871354) (lf 12550824099) (lf 12550824099)) (node (lf 1810635) (lf 103363623239694) (lf 1810635) (lf 1810635)) (node (lf 3195149) (lf 120960238452816) (lf 3195149) (lf 3195149))) (node (node (lf 12416393367) (lf 1144013269854748700) (lf 12416393367) (lf 12416393367)) (node (lf 4765294659) (lf 1080977167783411788) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227529) (lf 990873288190951444) (lf 62129454227529) (lf 62129454227529)) (lf 3391821)) (node (node (lf 99517413531813) (lf 810734799445983262) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388872717) (lf 15235072038) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 12751994912) (lf 7449731119) (lf 7449731119)) (lf 3539325))) (node (node (node (lf 1384601) (lf 954862085975212084) (lf 1384601) (lf 1384601)) (node (lf 11142328842871013457934) (lf 9298113870836938735660) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 134704470204565) (lf 8117450174931155845132) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443580633) (lf 107764756758596) (lf 16443580633) (lf 16443580633))) (node (node (lf 1543675923) (lf 1080980467862077524) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 116562057658446) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832836817) (lf 127552879132686) (lf 14832836817) (lf 14832836817)) (lf 3227927)) (node (node (lf 18143888187405) (lf 117653516156956) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 9371900865823608832078) (lf 1630279) (lf 1630279)) (node (lf 893027) (lf 855785094336938006) (lf 893027) (lf 893027)) (lf 3473751)) (node (node (lf 8486285992611741450374) (lf 837756397210255390) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 52232104501263) (lf 1022435876628267088) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510795824) (lf 10738188320) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 5100503045)))) (node (node (node (node (lf 1138823) (lf 963857190736281630) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 8412670147600688250910) (lf 12416524453) (lf 12416524453)) (node (lf 62127843418185) (lf 81373255860236) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 12617826342) (lf 811091) (lf 811091))) (node (node (lf 81000833945388945089052676) (lf 16107233392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719405) (lf 954858784151928878) (lf 3288719405) (lf 3288719405)) (node (lf 135804250415255) (lf 855766402102116366) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104127525053) (lf 108864402604102) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 954862087049461892) (lf 783713199668314140) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685107379) (lf 139653278580836) (lf 12685107379) (lf 12685107379)) (node (lf 107598382910851810972958756) (lf 90169885884436) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3457325)) (node (node (lf 12819095703) (lf 1035945568885194780) (lf 12819095703) (lf 12819095703)) (node (lf 5436416069) (lf 9298194958719975735382) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 127553416003606) (lf 1941613) (lf 1941613)) (lf 3178857))) (node (node (node (lf 1155205) (lf 963864884028997637) (lf 1155205) (lf 1155205)) (node (lf 12550758539) (lf 783720898263105580) (lf 12550758539) (lf 12550758539)) (node (lf 1745107) (lf 6789140486433576091660) (lf 1745107) (lf 1745107)) (node (lf 8389566549) (lf 8117450194722365145136) (lf 8389566549) (lf 8389566549))) (node (node (lf 113811198828687) (lf 116553870311429) (lf 113811198828687) (lf 113811198828687)) (node (lf 132503030833297) (lf 138550545711156) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564384981) (lf 8560009904213916385294) (lf 14564384981) (lf 14564384981)) (node (lf 3162371) (lf 120959433146436) (lf 3162371) (lf 3162371))) (node (node (lf 1677910037) (lf 963864884028997660) (lf 1677910037) (lf 1677910037)) (node (lf 140200551866527) (lf 8855364999165921312826) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407277777063) (lf 990896381559013396) (lf 131407277777063) (lf 131407277777063)) (lf 3522875)) (node (node (lf 11476983971) (lf 7895981169550786134046) (lf 11476983971) (lf 11476983971)) (node (lf 8560262142083443769540) (lf 1022425977131155478) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980484269) (lf 7305739403486046912544) (lf 16980484269) (lf 16980484269)) (lf 3424627))) (node (node (node (lf 1106053) (lf 954858787440328750) (lf 1106053) (lf 1106053)) (node (lf 6936768500368374268044) (lf 7822257251347178405932) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974726248130400632852) (lf 7674674273965792755724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800679) (lf 104465953439800) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436219409) (lf 963883579015348302) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 126456320278586) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995575837) (lf 104463134867470) (lf 51132995575837) (lf 51132995575837)) (node (lf 3326221) (lf 120960775323736) (lf 3326221) (lf 3326221))) (node (node (lf 14563877013) (lf 14227767324) (lf 14563877013) (lf 14563877013)) (node (lf 13624729795) (lf 1026937269984591948) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404901) (lf 6789122477532624715798) (lf 132506789404901) (lf 132506789404901)) (lf 3408207)) (node (node (lf 8412490009117514285188) (lf 9297969747952281223198) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344237589254090412032012) (lf 15235153968) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194287) (lf 107762877497376) (lf 16175194287) (lf 16175194287)) (lf 3441023))) (node (node (node (lf 1138699) (lf 1080962875541815348) (lf 1138699) (lf 1138699)) (node (lf 105015240155303) (lf 9371972904725949218860) (lf 105015240155303) (lf 105015240155303)) (node (lf 9002984002601856041108) (lf 8117459182130410602508) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135256306680024) (lf 108864268386374) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 14161191059) (lf 1035945571099918422) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 131955220676686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14765719760) (lf 855766402504769556) (lf 14765719760) (lf 14765719760)) (lf 3375389)) (node (node (lf 1279039888305586188) (lf 138546787221532) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 98530627489893313900199942) (lf 9298122896727891165262) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909387) (lf 103364160110614) (lf 909387) (lf 909387)) (lf 3277145)) (node (node (lf 1384489) (lf 8412553054010376405022) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 1859678) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057856689) (lf 855780697229885476) (lf 132507057856689) (lf 132507057856689)) (lf 113258757996572))))) (node (node (node (node (node (lf 155653) (lf 125351036682245) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 1080950779504328734) (lf 3288670245) (lf 3288670245)) (node (lf 114912858267791) (lf 855762003921321996) (lf 114912858267791) (lf 114912858267791)) (node (lf 8892402629997261095088) (lf 12617809956) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13624254603) (lf 13825515598) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221903) (lf 113261375242286) (lf 131403519221903) (lf 131403519221903)) (node (lf 65427317923927) (lf 990868890144440332) (lf 65427317923927) (lf 65427317923927)) (node (lf 134155989614776) (lf 14497054808) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1728659) (lf 1080989262411497477) (lf 1728659) (lf 1728659)) (node (lf 1405154423310975000) (lf 131955623329876) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 120960776274080) (lf 6493974571253223391252) (lf 120960776274080) (lf 120960776274080)) (lf 3211553)) (node (node (lf 18144022421519) (lf 1035941170838618140) (lf 18144022421519) (lf 18144022421519)) (node (lf 127008023109831) (lf 9372081009808703979598) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958125) (lf 1044939577221775382) (lf 1958125) (lf 1958125)) (lf 3342687))) (node (node (node (lf 1335435) (lf 1144001175831429150) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 8412679154799943008286) (lf 3154485291) (lf 3154485291)) (node (lf 16174948559) (lf 7674521151578461880332) (lf 16174948559) (lf 16174948559)) (node (lf 2007251) (lf 101166881374256) (lf 2007251) (lf 2007251))) (node (node (lf 1171471) (lf 17046741118) (lf 1171471) (lf 1171471)) (node (lf 3288702993) (lf 9298086850338686091310) (lf 3288702993) (lf 3288702993)) (node (lf 1108004270019068054) (lf 82472901722126) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2089087) (lf 1044956072580546652) (lf 2089087) (lf 2089087))) (node (node (lf 84023517438318590189256710) (lf 954849988058529820) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855787295844221098) (lf 139654083887216) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 9003074085041039229124) (lf 7674638249566820237332) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457327)) (node (node (lf 2214846489) (lf 1080989262411497500) (lf 2214846489) (lf 2214846489)) (node (lf 7047159881) (lf 9372026978707803340900) (lf 7047159881) (lf 7047159881)) (node (lf 8389501029) (lf 90170691190816) (lf 8389501029) (lf 8389501029)) (lf 3359083))) (node (node (node (lf 188423) (lf 1080958476085460997) (lf 188423) (lf 188423)) (node (lf 11068532859376786292748) (lf 810742496027377708) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14430134419) (lf 90169349013516) (lf 14430134419) (lf 14430134419)) (node (lf 2072821) (lf 7969930285327948841008) (lf 2072821) (lf 2072821))) (node (node (lf 7600842271574514024582) (lf 125353251864652) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1080961229026295952) (lf 1080962874132234292) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14564384921) (lf 855780695753490446) (lf 14564384921) (lf 14564384921)) (node (lf 3383707) (lf 114362497499206) (lf 3383707) (lf 3383707))) (node (node (lf 3825410069) (lf 11677319196) (lf 3825410069) (lf 3825410069)) (node (lf 139650795946142) (lf 9371900854828492554298) (lf 139650795946142) (lf 139650795946142)) (node (lf 9076870068535266394278) (lf 107762072190996) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3547567)) (node (node (lf 55528894341157) (lf 7600842271570151194654) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663171) (lf 124805307940896) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 990895282852692000) (lf 7584211023) (lf 7584211023)) (lf 3219847))) (node (node (node (lf 1187973) (lf 1135002772535476270) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488437388) (lf 1080958476085723180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311307530389) (lf 103363489021964) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023639) (lf 12348801080) (lf 2023639) (lf 2023639))) (node (node (lf 10805715085) (lf 1144027564110495822) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 14227767372) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980353237) (lf 107761669537806) (lf 16980353237) (lf 16980353237)) (lf 3178773)) (node (node (lf 1302675) (lf 16912449564) (lf 1302675) (lf 1302675)) (node (lf 97926090784102505085681668) (lf 1144031961552699468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175145189) (lf 7674566193072293806102) (lf 16175145189) (lf 16175145189)) (lf 3211601)) (node (node (lf 56628003282983) (lf 116558836432926) (lf 56628003282983) (lf 56628003282983)) (node (lf 1695823) (lf 1859772) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 8560226086891635212320) (lf 17114718383) (lf 17114718383)) (lf 86870344319004)))) (node (node (node (node (lf 286739) (lf 139646432673797) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 7896134291938117009438) (lf 7046832169) (lf 7046832169)) (node (lf 8781587041621250719886) (lf 5903624713299868942348) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974965) (lf 7674728330355460833316) (lf 974965) (lf 974965))) (node (node (lf 1400971) (lf 15301910628) (lf 1400971) (lf 1400971)) (node (lf 7010555477762724118670) (lf 131953073193006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232641372183) (lf 5534689832924518449166) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072701) (lf 15570796648) (lf 2072701) (lf 2072701))) (node (node (lf 83417800140907063963435012) (lf 1080990363332509798) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 126458199326806) (lf 1531963) (lf 1531963)) (node (lf 1892579) (lf 7305631310497920057364) (lf 1892579) (lf 1892579)) (lf 3309861)) (node (node (lf 1288081172622204942) (lf 963886874261880860) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 8486466157489772093574) (lf 9371972926716181774420) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958115) (lf 891795195900248086) (lf 1958115) (lf 1958115)) (lf 3424613))) (node (node (node (lf 1597603) (lf 11543814188) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 8855464062964560855070) (lf 11745468587) (lf 11745468587)) (node (lf 16174948497) (lf 6789122472035066576908) (lf 16174948497) (lf 16174948497)) (node (lf 2023603) (lf 12617908272) (lf 2023603) (lf 2023603))) (node (node (lf 81605370651179753903570950) (lf 927843783054671877) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91882494582086001678942224) (lf 9371972905825460846638) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777753) (lf 846764700405596174) (lf 1777753) (lf 1777753)) (node (lf 1720444884832075870) (lf 7674737355146901635140) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 118208171548823) (lf 1080950779503951900) (lf 118208171548823) (lf 118208171548823)) (node (lf 139100905971885) (lf 963872580610654266) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074083391570215076) (lf 7674674278363839266836) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277113)) (node (node (lf 10805829785) (lf 1144040757645852700) (lf 10805829785) (lf 10805829785)) (node (lf 15638012103) (lf 15234859020) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 91270202834976) (lf 8389500973) (lf 8389500973)) (lf 3285391))) (node (node (node (lf 1237127) (lf 1144008871808172037) (lf 1237127) (lf 1237127)) (node (lf 103915728511147) (lf 117659287601196) (lf 103915728511147) (lf 103915728511147)) (node (lf 51133264076869) (lf 855780695619272716) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980549861) (lf 118759067680816) (lf 16980549861) (lf 16980549861))) (node (node (lf 3288473615) (lf 138547391594572) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 8855364995867386429492) (lf 12550840499) (lf 12550840499)) (node (lf 1777865) (lf 855785093800067086) (lf 1777865) (lf 1777865)) (node (lf 3260681) (lf 13288325190) (lf 3260681) (lf 3260681))) (node (node (lf 5973155865) (lf 954862082686615580) (lf 5973155865) (lf 5973155865)) (node (lf 21475229728) (lf 9371972912422530613306) (lf 21475229728) (lf 21475229728)) (node (lf 62129454243941) (lf 936830092662407188) (lf 62129454243941) (lf 62129454243941)) (lf 3342661)) (node (node (lf 99517413499043) (lf 9297942726354516951070) (lf 99517413499043) (lf 99517413499043)) (node (lf 42336231399437) (lf 15235055652) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927727) (lf 990896382364319776) (lf 7449927727) (lf 7449927727)) (lf 3441021))) (node (node (node (lf 1253521) (lf 12080685108) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 9371873825534146887724) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311307415701) (lf 104463000649740) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577798361) (lf 127556101046376) (lf 16577798361) (lf 16577798361))) (node (node (lf 14027071633) (lf 1035944471454072916) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 16107044940) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364418591) (lf 972855591146553358) (lf 69825364418591) (lf 69825364418591)) (lf 3326229)) (node (node (lf 1532051) (lf 963872580610506780) (lf 1532051) (lf 1532051)) (node (lf 8412670170696942895236) (lf 1144052852273938508) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175145129) (lf 87970996813846) (lf 16175145129) (lf 16175145129)) (lf 3424597)) (node (node (lf 127005338443943) (lf 131951999451166) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535523106831) (lf 1022435875957178438) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992464) (lf 990879885260718112) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 98965106622492)))) (node (node (node (node (lf 1204357) (lf 10604306462) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 9298086841542593069086) (lf 12416524455) (lf 12416524455)) (node (lf 1712209) (lf 7305577262904345001996) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 108862657576996) (lf 974947) (lf 974947))) (node (node (lf 42333143965709) (lf 16107044869) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959783715618958) (lf 7896044228741662457902) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441748167) (lf 666610816484802574) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436586065690716) (lf 107764890976324) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 810731505810817156) (lf 1144046255673950320) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1414197357163462698) (lf 126459138850916) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 57731139018789) (lf 87970862596116) (lf 57731139018789) (lf 57731139018789)) (lf 3375405)) (node (node (lf 105014166282391) (lf 1135023662652096540) (lf 105014166282391) (lf 105014166282391)) (node (lf 5436416071) (lf 8855464093750886432854) (lf 5436416071) (lf 5436416071)) (node (lf 1859755) (lf 972859989193064470) (lf 1859755) (lf 1859755)) (lf 3359079))) (node (node (node (lf 172037) (lf 927836090164428844) (lf 172037) (lf 172037)) (node (lf 11745452195) (lf 9372026940224896368670) (lf 11745452195) (lf 11745452195)) (node (lf 5704933443) (lf 7674566187574735667212) (lf 5704933443) (lf 5704933443)) (node (lf 1108019663920054450) (lf 12752126000) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 113810124972175) (lf 1135009369605242938) (lf 113810124972175) (lf 113810124972175)) (node (lf 132503030849705) (lf 12080218164) (lf 132503030849705) (lf 132503030849705)) (node (lf 1549287205854838808) (lf 7969714093854136991758) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17114775742) (lf 8560226106682844512324) (lf 17114775742) (lf 17114775742))) (node (node (lf 963853893275631750) (lf 94563100622876) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1135011022429913260) (lf 7822347331036307374138) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108203214782563847118798886) (lf 103364025892884) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440955)) (node (node (lf 11208532131) (lf 6420241643651337650206) (lf 11208532131) (lf 11208532131)) (node (lf 14564335817) (lf 1022424877485293588) (lf 14564335817) (lf 14564335817)) (node (lf 16175177901) (lf 8117360113933724549152) (lf 16175177901) (lf 16175177901)) (lf 3482023))) (node (node (node (lf 598041) (lf 837765197128482862) (lf 598041) (lf 598041)) (node (lf 103915728511117) (lf 138550008840236) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132995510293) (lf 96766418878476) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443547829) (lf 103366441812024) (lf 16443547829) (lf 16443547829))) (node (node (lf 5435957261) (lf 954876376337989637) (lf 5435957261) (lf 5435957261)) (node (lf 837768498751226002) (lf 113262180548666) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14765670602) (lf 12617629710) (lf 14765670602) (lf 14765670602)) (node (lf 3244301) (lf 13959413840) (lf 3244301) (lf 3244301))) (node (node (lf 14563877015) (lf 12482723868) (lf 14563877015) (lf 14563877015)) (node (lf 13356277955) (lf 1135020364117164108) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227497) (lf 120956211920916) (lf 62129454227497) (lf 62129454227497)) (lf 3440973)) (node (node (lf 125906229469349) (lf 7822230222052832739358) (lf 125906229469349) (lf 125906229469349)) (node (lf 51132727140365) (lf 103365904982064) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194343) (lf 7674728328156437577760) (lf 16175194343) (lf 16175194343)) (lf 3359103))) (node (node (node (lf 1646745) (lf 1026919680013271092) (lf 1646745) (lf 1646745)) (node (lf 97318524510375) (lf 9371900847131911159852) (lf 97318524510375) (lf 97318524510375)) (node (lf 9003002018649834406084) (lf 882782499087351820) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443580601) (lf 13154877508) (lf 16443580601) (lf 16443580601))) (node (node (lf 10134659219) (lf 1144030862511161428) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 117661569302606) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832836769) (lf 5903633724897170210836) (lf 14832836769) (lf 14832836769)) (lf 3277079)) (node (node (lf 51129505521685) (lf 125351037075484) (lf 51129505521685) (lf 51129505521685)) (node (lf 47834058006599) (lf 8412679181188222074958) (lf 47834058006599) (lf 47834058006599)) (node (lf 893003) (lf 101165136543766) (lf 893003) (lf 893003)) (lf 3178841)) (node (node (lf 1035920284480454790) (lf 7600896314765679738910) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644900102929465414) (lf 15235416144) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074449) (lf 127554087092256) (lf 132507192074449) (lf 132507192074449)) (lf 9060319260)))) (node (node (node (node (lf 1204359) (lf 1035914784774340638) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 8486457123895660675102) (lf 15637749925) (lf 15637749925)) (node (lf 12396576851988690042896) (lf 5903633720499123699724) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 12752044070) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 16912449541) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688749) (lf 1080959575597350958) (lf 62125695688749) (lf 62125695688749)) (node (lf 118211661586583) (lf 7231799294908138962958) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104597410012) (lf 13289111622) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 954862087250813060) (lf 810734797835190300) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685107371) (lf 131956831289446) (lf 12685107371) (lf 12685107371)) (node (lf 107598678076771388835266596) (lf 6789149498030877360148) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506477)) (node (node (lf 12819095695) (lf 1080981565829988380) (lf 12819095695) (lf 12819095695)) (node (lf 5973286981) (lf 9371981935014948159574) (lf 5973286981) (lf 5973286981)) (node (lf 7584194661) (lf 6125057710773940551712) (lf 7584194661) (lf 7584194661)) (lf 3211625))) (node (node (node (lf 1220741) (lf 963864887183458348) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 7822203208151649861676) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 846766899294666764) (lf 14295916739) (lf 14295916739)) (node (lf 8389566517) (lf 882802290296651824) (lf 8389566517) (lf 8389566517))) (node (node (lf 6420178585566483398790) (lf 116557158711372) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 797232803100295312) (lf 139650057355316) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384969) (lf 87970459942926) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 13154107460) (lf 3416479) (lf 3416479))) (node (node (lf 2214797335) (lf 1035922479140667420) (lf 2214797335) (lf 2214797335)) (node (lf 140200551768223) (lf 9298086856935755857978) (lf 140200551768223) (lf 140200551768223)) (node (lf 135805324288199) (lf 104463537520660) (lf 135805324288199) (lf 135805324288199)) (lf 3350935)) (node (node (lf 12013854883) (lf 9371720695450234617886) (lf 12013854883) (lf 12013854883)) (node (lf 5302231115) (lf 1022435872735952918) (lf 5302231115) (lf 5302231115)) (node (lf 1135039063399366828) (lf 828750298675085344) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3539315))) (node (node (node (lf 1187975) (lf 963865986695086126) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 8855274919476792344620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974708232082422267924) (lf 104466222252044) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800663) (lf 12752191544) (lf 8523800663) (lf 8523800663))) (node (node (lf 9731956877) (lf 1026933971449659397) (lf 9731956877) (lf 9731956877)) (node (lf 64324987297813) (lf 131953878499386) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718556701) (lf 12751847438) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162383) (lf 14496284760) (lf 3162383) (lf 3162383))) (node (node (lf 12416458905) (lf 14362001436) (lf 12416458905) (lf 12416458905)) (node (lf 14161600707) (lf 1080980466318344268) (lf 14161600707) (lf 14161600707)) (node (lf 15638257893) (lf 846764700942467094) (lf 15638257893) (lf 15638257893)) (lf 3440975)) (node (node (lf 8412526037914533249156) (lf 9371756724247253647390) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827885064449117683724) (lf 15235219512) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718439) (lf 8117459193125526880288) (lf 17114718439) (lf 17114718439)) (lf 3473791))) (node (node (node (lf 1006739467) (lf 1135006071070359604) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 9298239971626505338924) (lf 97318524477583) (lf 97318524477583)) (node (lf 9003002017000365523092) (lf 891789698342109196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135256306679992) (lf 13289095238) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1237139) (lf 1080981565829988357) (lf 1237139) (lf 1237139)) (node (lf 9002857884217955877012) (lf 138552290541646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 120960776274080) (lf 7674521155976508391444) (lf 120960776274080) (lf 120960776274080)) (lf 3490077)) (node (node (lf 1279072873855819796) (lf 139646433067036) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 127007486189767) (lf 9371909873022863589454) (lf 127007486189767) (lf 127007486189767)) (node (lf 909355) (lf 12617695254) (lf 909355) (lf 909355)) (lf 3342681)) (node (node (lf 2751782949) (lf 8855274911780210950174) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644899552838074382) (lf 15571116136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057660081) (lf 7674638258362913259556) (lf 132507057660081) (lf 132507057660081)) (lf 116553869918213))))) (node (node (node (node (node (lf 155659) (lf 125353251864604) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 1134993975838081054) (lf 3825541157) (lf 3825541157)) (node (lf 131405666967695) (lf 7674485122781442850828) (lf 131405666967695) (lf 131405666967695)) (node (lf 1085498367919390896) (lf 936853187104210980) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1171595) (lf 14228168788) (lf 1171595) (lf 1171595)) (node (lf 105015105904783) (lf 117659421818926) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232775720983) (lf 120955675049996) (lf 52232775720983) (lf 52232775720983)) (node (lf 1024123) (lf 14765490268) (lf 1024123) (lf 1024123))) (node (node (lf 1220629) (lf 1080989263820882020) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 138552693194836) (lf 12416622761) (lf 12416622761)) (node (lf 827491) (lf 6789122476433113088020) (lf 827491) (lf 827491)) (lf 3244321)) (node (node (lf 52229017165847) (lf 1080977167783411740) (lf 52229017165847) (lf 52229017165847)) (node (lf 7896134315035445444742) (lf 8855401042256591503444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941731) (lf 12751912982) (lf 1941731) (lf 1941731)) (lf 3514795))) (node (node (node (lf 1597579) (lf 783720902088310828) (lf 1597579) (lf 1597579)) (node (lf 3959791659) (lf 8855401012569777553438) (lf 3959791659) (lf 3959791659)) (node (lf 14027448465) (lf 8117243009348296425484) (lf 14027448465) (lf 14027448465)) (node (lf 2007219) (lf 104466222546992) (lf 2007219) (lf 2007219))) (node (node (lf 43432789811215) (lf 17046683655) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703085) (lf 8855392014166615818286) (lf 7583703085) (lf 7583703085)) (node (lf 9076770979996205891734) (lf 6125039686479826386958) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544902529118) (lf 14765506652) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256777027746147745798) (lf 963857187447488540) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916399665325) (lf 139654889193596) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074085041039229092) (lf 96766955749396) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309873)) (node (node (lf 2214846481) (lf 1135032458745249820) (lf 2214846481) (lf 2214846481)) (node (lf 13490512069) (lf 9372081021903331885156) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 6789149504627947126816) (lf 7315693645) (lf 7315693645)) (lf 3391851))) (node (node (node (lf 319495) (lf 1080958477495304236) (lf 319495) (lf 319495)) (node (lf 11068532857727317475340) (lf 11543347244) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728707) (lf 6789149493632830849036) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 8117504237917893689392) (lf 2007269) (lf 2007269))) (node (node (lf 1187857) (lf 131948912148485) (lf 1187857) (lf 1187857)) (node (lf 1080961228892078224) (lf 1135006070465986612) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14564368585) (lf 7231916388498450808846) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 8117540278809540624454) (lf 3178761) (lf 3178761))) (node (node (lf 5972893717) (lf 12080021532) (lf 5972893717) (lf 5972893717)) (node (lf 3825606689) (lf 8412679170193105797178) (lf 3825606689) (lf 3825606689)) (node (lf 9076843046387410583718) (lf 8117459186528457113620) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195205)) (node (node (lf 88253503491431971867082756) (lf 7822203200455068467230) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663115) (lf 15235022880) (lf 1663115) (lf 1663115)) (node (lf 7584210991) (lf 103364831199264) (lf 7584210991) (lf 7584210991)) (lf 3375485))) (node (node (node (lf 1253509) (lf 1135002772669693998) (lf 1253509) (lf 1253509)) (node (lf 1433647) (lf 1135001672419475500) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 12617613324) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783975) (lf 107764891746372) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456909) (lf 963886877416013908) (lf 11879456909) (lf 11879456909)) (node (lf 103915996995749) (lf 14362001484) (lf 103915996995749) (lf 103915996995749)) (node (lf 16980353237) (lf 891790797853736974) (lf 16980353237) (lf 16980353237)) (lf 3195157)) (node (node (lf 12550660235) (lf 17046683676) (lf 12550660235) (lf 12550660235)) (node (lf 97926681115941660810297348) (lf 1135032458745249868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241481) (lf 7969714098252183502870) (lf 15638241481) (lf 15638241481)) (lf 3244369)) (node (node (lf 10846892702916925472774) (lf 117658348077086) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 52232238784587) (lf 12751495262) (lf 52232238784587) (lf 52232238784587)) (node (lf 16040714415) (lf 114359947362336) (lf 16040714415) (lf 16040714415)) (lf 95666437472284)))) (node (node (node (node (lf 548883) (lf 139646903238684) (lf 548883) (lf 548883)) (node (lf 7046897705) (lf 8412643126002923978782) (lf 7046897705) (lf 7046897705)) (node (lf 1071971074416656526) (lf 6051198665889813790732) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 958563) (lf 107763145932836) (lf 958563) (lf 958563))) (node (node (lf 1663115) (lf 15301640199) (lf 1663115) (lf 1663115)) (node (lf 8781505959783715651750) (lf 138550143057966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151174) (lf 5903624714399380570126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675347548) (lf 891820491110137924) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 83418980732527781374738436) (lf 1144040758250029158) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1414197357163462698) (lf 131955757547606) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1859779) (lf 7674566191972782178324) (lf 1859779) (lf 1859779)) (lf 3227943)) (node (node (lf 10805829783) (lf 1026937269984591900) (lf 10805829783) (lf 10805829783)) (node (lf 8486466157489704943750) (lf 9298194957620464107604) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958091) (lf 936831192174034966) (lf 1958091) (lf 1958091)) (lf 3457381))) (node (node (node (lf 7158066364012550996100) (lf 837764097616855084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 9298185920734395400222) (lf 11611234467) (lf 11611234467)) (node (lf 1080978823360086160) (lf 846764700271378444) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1859795) (lf 882809992380973104) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723237347941498886) (lf 1026922978548154426) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524526761) (lf 9371981913024715604014) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106603545) (lf 855771899660337166) (lf 48934106603545) (lf 48934106603545)) (node (lf 14093884496544902529118) (lf 891820484667686980) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 118208171532435) (lf 1134993975837704220) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916332548268) (lf 1080966172667117626) (lf 103916332548268) (lf 103916332548268)) (node (lf 1892455) (lf 104466222317588) (lf 1892455) (lf 1892455)) (lf 3309881)) (node (node (lf 10805829777) (lf 1135039055815114780) (lf 10805829777) (lf 10805829777)) (node (lf 14027399365) (lf 936826794463068174) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 846773497706709024) (lf 7315497005) (lf 7315497005)) (lf 3375473))) (node (node (node (lf 1368199) (lf 1144008872278605868) (lf 1368199) (lf 1368199)) (node (lf 103915728511141) (lf 125355869110316) (lf 103915728511141) (lf 103915728511141)) (node (lf 51133264076821) (lf 7231916387398939181068) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980549845) (lf 120958090969136) (lf 16980549845) (lf 16980549845))) (node (node (lf 5435957263) (lf 138547525812300) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 8412670159695316156468) (lf 12148170915) (lf 12148170915)) (node (lf 1777817) (lf 7674674275065304383502) (lf 1777817) (lf 1777817)) (node (lf 3293449) (lf 972891875030270032) (lf 3293449) (lf 3293449))) (node (node (lf 10268893333) (lf 963869282075574300) (lf 10268893333) (lf 10268893333)) (node (lf 175925618933792) (lf 9298239979323086733370) (lf 175925618933792) (lf 175925618933792)) (node (lf 62129454243913) (lf 114359142055956) (lf 62129454243913) (lf 62129454243913)) (lf 3162439)) (node (node (lf 125905692565667) (lf 9371729702649489375262) (lf 125905692565667) (lf 125905692565667)) (node (lf 51132458688525) (lf 1022425978204897318) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523735119) (lf 104464342827040) (lf 8523735119) (lf 8523735119)) (lf 3473789))) (node (node (node (lf 1384593) (lf 837768495663366196) (lf 1384593) (lf 1384593)) (node (lf 25841409253391) (lf 7896161321232462676012) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704738771093) (lf 1044939576550686732) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577798329) (lf 1556668) (lf 16577798329) (lf 16577798329))) (node (node (lf 14027202705) (lf 1080980466318344197) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025317) (lf 16912449612) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825364353055) (lf 120955809267726) (lf 69825364353055) (lf 69825364353055)) (lf 3162391)) (node (node (lf 1532043) (lf 113254932774940) (lf 1532043) (lf 1532043)) (node (lf 1026937276495052932) (lf 7896161339924160348238) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8855486620552901755048) (lf 7305658333195195957270) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490133)) (node (node (lf 127005338427555) (lf 138549069316126) (lf 127005338427555) (lf 127005338427555)) (node (lf 52232238784527) (lf 124807858077766) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992432) (lf 120957017227296) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1089564)))) (node (node (node (node (lf 1335429) (lf 927828393717252126) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 9371873817837565493278) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434573) (lf 7674512144379207122956) (lf 62127843434573) (lf 62127843434573)) (node (lf 974931) (lf 114360215797796) (lf 974931) (lf 974931))) (node (node (lf 42334217805837) (lf 16107217008) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 9297996778346138517550) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 81373390077966) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675347548) (lf 13154893892) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 954846693886673028) (lf 1144052852743716988) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105016045559987) (lf 131956697071716) (lf 105016045559987) (lf 105016045559987)) (node (lf 107598678076773038304280644) (lf 6789140490831622602772) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391789)) (node (node (lf 105014166282383) (lf 1144030862041055260) (lf 105014166282383) (lf 105014166282383)) (node (lf 5973286983) (lf 9371972927815693402198) (lf 5973286983) (lf 5973286983)) (node (lf 1663147) (lf 120956346138646) (lf 1663147) (lf 1663147)) (lf 3424615))) (node (node (node (lf 303109) (lf 954857684640038917) (lf 303109) (lf 303109)) (node (lf 12550791339) (lf 9372080983420424912926) (lf 12550791339) (lf 12550791339)) (node (lf 5704933395) (lf 720652912501719052) (lf 5704933395) (lf 5704933395)) (node (lf 2007157) (lf 7305793455477668479024) (lf 2007157) (lf 2007157))) (node (node (lf 113811198713999) (lf 1144016568389681157) (lf 113811198713999) (lf 113811198713999)) (node (lf 132503030849681) (lf 113261777895476) (lf 132503030849681) (lf 132503030849681)) (node (lf 1549287205720621080) (lf 8117288046444081840142) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 17114710206) (lf 114362363281476) (lf 17114710206) (lf 17114710206))) (node (node (lf 963857191877664902) (lf 927836086473162780) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 138551150149804) (lf 7896134307331279798330) (lf 138551150149804) (lf 138551150149804)) (node (lf 108203214782563297027211302) (lf 12617678868) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473723)) (node (node (lf 11476967587) (lf 94568603549726) (lf 11476967587) (lf 11476967587)) (node (lf 15638077641) (lf 124804502634516) (lf 15638077641) (lf 15638077641)) (node (lf 16980484325) (lf 96767761055776) (lf 16980484325) (lf 16980484325)) (lf 3506545))) (node (node (node (lf 598057) (lf 95666437718062) (lf 598057) (lf 598057)) (node (lf 130304812916909) (lf 139649520484396) (lf 130304812916909) (lf 130304812916909)) (node (lf 102762974726248130400632900) (lf 855785093665849356) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443416757) (lf 12617973816) (lf 16443416757) (lf 16443416757))) (node (node (lf 3288604689) (lf 954876379626373198) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 117660227125306) (lf 1482805) (lf 1482805)) (node (lf 1810525) (lf 882809990099271694) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 127557308317776) (lf 3260685) (lf 3260685))) (node (node (lf 10805780629) (lf 622620) (lf 10805780629) (lf 10805780629)) (node (lf 13624713411) (lf 1144027563506122828) (lf 13624713411) (lf 13624713411)) (node (lf 13282128667113555558440) (lf 9932881940) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457357)) (node (node (lf 125906229502117) (lf 7896017198347805163550) (lf 125906229502117) (lf 125906229502117)) (node (lf 51132458639373) (lf 936845486160740400) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114734831) (lf 8117450185926272122912) (lf 17114734831) (lf 17114734831)) (lf 3383707))) (node (node (node (lf 1646761) (lf 1035926879268028468) (lf 1646761) (lf 1646761)) (node (lf 105015240155307) (lf 8855401020266358947884) (lf 105015240155307) (lf 105015240155307)) (node (lf 8117540287063797563540) (lf 107761535320076) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443449529) (lf 972886383780364358) (lf 16443449529) (lf 16443449529))) (node (node (lf 1220755) (lf 1144030862645379156) (lf 1220755) (lf 1220755)) (node (lf 9002857885867424759972) (lf 125358150811726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832771233) (lf 6789077440436839301140) (lf 14832771233) (lf 14832771233)) (lf 3293463)) (node (node (lf 51129505521677) (lf 126450682920988) (lf 51129505521677) (lf 51129505521677)) (node (lf 47834057990211) (lf 8486466157483194499150) (lf 47834057990211) (lf 47834057990211)) (node (lf 892971) (lf 891816090379272214) (lf 892971) (lf 892971)) (lf 3211609)) (node (node (lf 1035923583082487942) (lf 7822257243650597011486) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100949364581849158054887438) (lf 124809066037336) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507191877809) (lf 91270471270436) (lf 132507191877809) (lf 132507191877809)) (lf 113254932381701)))) (node (node (node (node (lf 1335431) (lf 1080950780913909790) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 8855392005370522796062) (lf 12416589993) (lf 12416589993)) (node (lf 101553901283135817486237712) (lf 6051207673089068548108) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 111830139851395718072385586) (lf 891803991993270310) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 79174300680324) (lf 16912523388) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288719401) (lf 1135002771931103278) (lf 3288719401) (lf 3288719401)) (node (lf 135804116066455) (lf 7305586271203111387150) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104597409980) (lf 114361960742992) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1237015) (lf 10603446300) (lf 1237015) (lf 1237015)) (node (lf 12819325107) (lf 138553901154406) (lf 12819325107) (lf 12819325107)) (node (lf 130307766132933) (lf 91269397528596) (lf 130307766132933) (lf 130307766132933)) (lf 3522861)) (node (node (lf 855771900802154638) (lf 1135024762163740700) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 7047028805) (lf 9372081014206750490710) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 846766900636844064) (lf 8389533805) (lf 8389533805)) (lf 3260777))) (node (node (node (lf 1351813) (lf 1026915279751708677) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 7895990184446622285868) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 7305649320498383061004) (lf 14295916691) (lf 14295916691)) (node (lf 7852564565) (lf 107763951239216) (lf 7852564565) (lf 7852564565))) (node (node (lf 7600770206283894702214) (lf 117653516156933) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1080961229026328744) (lf 7600896326860307644468) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1777879) (lf 7674584203072756809742) (lf 1777879) (lf 1777879)) (node (lf 3449251) (lf 127556503011396) (lf 3449251) (lf 3449251))) (node (node (lf 3825410071) (lf 1080958476085461020) (lf 3825410071) (lf 3825410071)) (node (lf 105015844126878) (lf 7896161328929044070458) (lf 105015844126878) (lf 105015844126878)) (node (lf 128108608413863) (lf 1044939577087557652) (lf 128108608413863) (lf 128108608413863)) (lf 3375425)) (node (node (lf 8338730055520019054755) (lf 6641611579735509680158) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893198019) (lf 124804636852246) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 8560118000500578123808) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 1253511) (lf 1026916381478387758) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 9371783753541599313964) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 102762974726246480931749908) (lf 891816089708183564) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986798679) (lf 8117450199120411656248) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715087) (lf 1080977167783411717) (lf 10805715087) (lf 10805715087)) (node (lf 11363716797751741530148) (lf 138550948364346) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725718491165) (lf 7305793436785970806798) (lf 68725718491165) (lf 68725718491165)) (node (lf 3211535) (lf 14764720220) (lf 3211535) (lf 3211535))) (node (node (lf 14563942553) (lf 15301640220) (lf 14563942553) (lf 14563942553)) (node (lf 8338874188302428700867) (lf 1144030862041055308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175145191) (lf 855771900197208086) (lf 16175145191) (lf 16175145191)) (lf 3457359)) (node (node (lf 8412526040113556504708) (lf 102265185058846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939109294114947084) (lf 124809335242844) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911055) (lf 891800693458386976) (lf 16040911055) (lf 16040911055)) (lf 3506559))) (node (node (node (lf 9597722763) (lf 12483338298) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221927) (lf 9372026947921477763116) (lf 131403519221927) (lf 131403519221927)) (node (lf 9003002018649834291348) (lf 936825694615896076) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135256306548920) (lf 990906279848018000) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 12013723795) (lf 1080981567373705302) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 139651802185806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14765719712) (lf 7969669061156398088212) (lf 14765719712) (lf 14765719712)) (lf 3522845)) (node (node (lf 1279072873855819788) (lf 954876376337989660) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 127008023060679) (lf 8855464089352839921742) (lf 127008023060679) (lf 127008023060679)) (node (lf 811051) (lf 882809990636142614) (lf 811051) (lf 811051)) (lf 3162463)) (node (node (lf 3288670247) (lf 954849988058906654) (lf 3288670247) (lf 3288670247)) (node (lf 114912858300615) (lf 5460875833932270125068) (lf 114912858300615) (lf 114912858300615)) (node (lf 132506789224625) (lf 96768029491236) (lf 132506789224625) (lf 132506789224625)) (lf 116557158711324))))) (node (node (node (node (node (lf 286731) (lf 126452897726492) (lf 286731) (lf 286731)) (node (lf 7046766629) (lf 1144001175227039774) (lf 7046766629) (lf 7046766629)) (node (lf 1071971074416656582) (lf 8117206980551277395980) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1085498367650955440) (lf 990896382632755236) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11476787339) (lf 14362386518) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 125356003328046) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106488855) (lf 9396011020) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040507) (lf 127555966140510) (lf 1040507) (lf 1040507))) (node (node (lf 46731190542357) (lf 1144039658604183652) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 139652204838996) (lf 12416622745) (lf 12416622745)) (node (lf 843875) (lf 846764700808249364) (lf 843875) (lf 843875)) (lf 3277089)) (node (node (lf 52229017165839) (lf 1135020364117164060) (lf 52229017165839) (lf 52229017165839)) (node (lf 8486430125394151096454) (lf 9371909876321398472788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941707) (lf 107762206408726) (lf 1941707) (lf 1941707)) (lf 3375461))) (node (node (node (lf 1335443) (lf 810742499852582956) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 9298122870339612098590) (lf 3959808043) (lf 3959808043)) (node (lf 132505178595473) (lf 675616916227932172) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023651) (lf 882808892869345328) (lf 2023651) (lf 2023651))) (node (node (lf 43433863667727) (lf 17046757502) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703081) (lf 9298113871936450363438) (lf 7583703081) (lf 7583703081)) (node (lf 1108004270018969750) (lf 6493974567954688507918) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1720444884832141422) (lf 1556574) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10256777031044749778950) (lf 1026907583170199580) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 139100906021045) (lf 927843783054819386) (lf 139100906021045) (lf 139100906021045)) (node (lf 8707908163813707907236) (lf 855785094202720276) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3473717)) (node (node (lf 2214830105) (lf 1144039658134208540) (lf 2214830105) (lf 2214830105)) (node (lf 14027399367) (lf 124807187365900) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 855775199403229216) (lf 7315693613) (lf 7315693613)) (lf 3457387))) (node (node (node (lf 581639) (lf 1135001673023848492) (lf 581639) (lf 581639)) (node (lf 11068532859376786243596) (lf 113261241024556) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728659) (lf 7674593209172499939340) (lf 1728659) (lf 1728659)) (node (lf 2007253) (lf 936845485825196080) (lf 2007253) (lf 2007253))) (node (node (lf 1140973581) (lf 131950321729612) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 7822347327737772490804) (lf 1466419) (lf 1466419)) (node (lf 1777877) (lf 792711606051405838) (lf 1777877) (lf 1777877)) (node (lf 3211529) (lf 972886377472131142) (lf 3211529) (lf 3211529))) (node (node (lf 3825475609) (lf 98961147199516) (lf 3825475609) (lf 3825475609)) (node (lf 21475295280) (lf 8855401027962940342330) (lf 21475295280) (lf 21475295280)) (node (lf 9076870067985174806694) (lf 891794096388620308) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227973)) (node (node (lf 88255274414894044227608580) (lf 7895990176750040891422) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 44535388921869) (lf 1022408385884373028) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735143) (lf 12617777184) (lf 8523735143) (lf 8523735143)) (lf 3391869))) (node (node (node (lf 1384581) (lf 1144009971790233646) (lf 1384581) (lf 1384581)) (node (lf 26941189349415) (lf 7896134299634698403884) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510599237829) (lf 936853185493598220) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783959) (lf 114361961513040) (lf 17114783959) (lf 17114783959))) (node (node (lf 14026940557) (lf 963886877550231636) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447589) (lf 15301640268) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825364418639) (lf 108861181181966) (lf 69825364418639) (lf 69825364418639)) (lf 3277077)) (node (node (lf 1302667) (lf 927843783054671900) (lf 1302667) (lf 1302667)) (node (lf 954873085387358340) (lf 1135033558256894028) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241449) (lf 8117288050842128351254) (lf 15638241449) (lf 15638241449)) (lf 3342673)) (node (node (lf 96218610196643) (lf 125354929586206) (lf 96218610196643) (lf 96218610196643)) (node (lf 44535523139599) (lf 1859774) (lf 44535523139599) (lf 44535523139599)) (node (lf 1974385) (lf 972865486751203360) (lf 1974385) (lf 1974385)) (lf 95666571690012)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10604290078) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 8486430102297896402974) (lf 11342766245) (lf 11342766245)) (node (lf 1071971074416623758) (lf 846758103201513484) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 958547) (lf 7674737337554715590692) (lf 958547) (lf 958547))) (node (node (lf 1155085) (lf 15435874309) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 139649654702126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038939215151126) (lf 7674512145478718750734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711436586065756268) (lf 972885284402954308) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 83418980840616371656237060) (lf 1135039055815114757) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 172631513325618) (lf 138552827412566) (lf 172631513325618) (lf 172631513325618)) (node (lf 1859747) (lf 7969714097152671875092) (lf 1859747) (lf 1859747)) (lf 3260711)) (node (node (lf 10805829775) (lf 1035944469373550620) (lf 10805829775) (lf 10805829775)) (node (lf 1646665) (lf 9372026969911710318676) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 114359276273686) (lf 1958059) (lf 1958059)) (lf 3506533))) (node (node (node (lf 1089541) (lf 94563100622853) (lf 1089541) (lf 1089541)) (node (lf 12550774955) (lf 9371972897029367824414) (lf 12550774955) (lf 12550774955)) (node (lf 1728595) (lf 855771899526119436) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 972881984928546864) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590043142) (lf 1035930177802911802) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524526737) (lf 9298239972726016966702) (lf 97318524526737) (lf 97318524526737)) (node (lf 12691760790363645214744) (lf 7231844330904412749838) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114775790) (lf 8560181070686570725444) (lf 17114775790) (lf 17114775790))) (node (node (lf 711652314142883974) (lf 1144001175226662940) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 138551150198964) (lf 1135009369000869946) (lf 138551150198964) (lf 138551150198964)) (node (lf 57731273252903) (lf 972880883537870868) (lf 57731273252903) (lf 57731273252903)) (lf 3359035)) (node (node (lf 88521290481808) (lf 1144046255204073500) (lf 88521290481808) (lf 88521290481808)) (node (lf 14564270277) (lf 15234875406) (lf 14564270277) (lf 14564270277)) (node (lf 16175177957) (lf 855780696961450016) (lf 16175177957) (lf 16175177957)) (lf 3408241))) (node (node (node (lf 1630343) (lf 810743599364210734) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 126455380754476) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327403610181) (lf 7674638245168773726220) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980549813) (lf 11811930160) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214731789) (lf 139646903238732) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 9371900851529957670964) (lf 12148170899) (lf 12148170899)) (node (lf 1810643) (lf 101164599672846) (lf 1810643) (lf 1810643)) (node (lf 3326217) (lf 990906273539784784) (lf 3326217) (lf 3326217))) (node (node (lf 10805780631) (lf 1135006070465789980) (lf 10805780631) (lf 10805780631)) (node (lf 1597507) (lf 963883575726948428) (lf 1597507) (lf 1597507)) (node (lf 62129454243881) (lf 118757188632596) (lf 62129454243881) (lf 62129454243881)) (lf 3260743)) (node (node (lf 125906229436579) (lf 98966650126366) (lf 125906229436579) (lf 125906229436579)) (node (lf 51132727140421) (lf 936839988602601510) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735087) (lf 1044939577892864032) (lf 8523735087) (lf 8523735087)) (lf 3506557))) (node (node (node (lf 1646737) (lf 98964972601396) (lf 1646737) (lf 1646737)) (node (lf 11142328842871013457958) (lf 8855392013067104190508) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 121510330671253) (lf 12751831052) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577667257) (lf 990899682778251332) (lf 16577667257) (lf 16577667257))) (node (node (lf 7674638256168252850316) (lf 1080980467727859796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025301) (lf 17046683724) (lf 134702591025301) (lf 134702591025301)) (node (lf 1576312102153994270) (lf 9530228750) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3211543)) (node (node (lf 102265185779850) (lf 116553870311452) (lf 102265185779850) (lf 102265185779850)) (node (lf 1026937276696404100) (lf 8855392031758801862734) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 909421) (lf 96767089967126) (lf 909421) (lf 909421)) (lf 3424599)) (node (node (lf 783718705347707014) (lf 139648580960286) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 52232104534031) (lf 15235334214) (lf 52232104534031) (lf 52232104534031)) (node (lf 111225344864161882050265136) (lf 1044923081460269088) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 1105948)))) (node (node (node (node (lf 1597573) (lf 963857187447488519) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 7896161313535881281566) (lf 11879653541) (lf 11879653541)) (node (lf 62127843434513) (lf 666609716973174796) (lf 62127843434513) (lf 62127843434513)) (node (lf 974899) (lf 120957285662756) (lf 974899) (lf 974899))) (node (node (lf 80999653353768227677749252) (lf 16107044871) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 927837185985052718) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 846759202847375374) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436585663037532) (lf 936857586895552582) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 7822230218758660702340) (lf 1144052852877934716) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819341499) (lf 138553766936676) (lf 12819341499) (lf 12819341499)) (node (lf 107598678076773038304280612) (lf 7674584206371291693076) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440941)) (node (node (lf 10671546511) (lf 1026938369496236060) (lf 10671546511) (lf 10671546511)) (node (lf 7047028807) (lf 8855473100950141190230) (lf 7047028807) (lf 7047028807)) (node (lf 1071986468854513834) (lf 10067099670) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3457383))) (node (node (node (lf 565253) (lf 954857687928700972) (lf 565253) (lf 565253)) (node (lf 12550758563) (lf 95669054717996) (lf 12550758563) (lf 12550758563)) (node (lf 14430150867) (lf 87970325725196) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 7674728336952530599984) (lf 8389566565) (lf 8389566565))) (node (node (lf 113810124955787) (lf 113254932774917) (lf 113810124955787) (lf 113810124955787)) (node (lf 132503030833321) (lf 125356405981236) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564384981) (lf 720654012013346830) (lf 14564384981) (lf 14564384981)) (node (lf 140204243271870) (lf 990899676470018116) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 963857191810515078) (lf 954857684640038940) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 140200551866543) (lf 8412643141396086767674) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407277777095) (lf 936853186030469140) (lf 131407277777095) (lf 131407277777095)) (lf 3506491)) (node (node (lf 12013838499) (lf 774706002426953758) (lf 12013838499) (lf 12013838499)) (node (lf 15638143177) (lf 15234924564) (lf 15638143177) (lf 15638143177)) (node (lf 15906676909) (lf 846777895753285664) (lf 15906676909) (lf 15906676909)) (lf 3359091))) (node (node (node (lf 79791760605869320014184452) (lf 927837189676056622) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460010125) (lf 837764093791649836) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762089264516544363790356) (lf 7305739392490930634764) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 891817192172601400) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 963883575726948357) (lf 5436088337) (lf 5436088337)) (node (lf 29140480991253) (lf 125356808634426) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718556749) (lf 990896381156360206) (lf 68725718556749) (lf 68725718556749)) (node (lf 3293453) (lf 990910671586295896) (lf 3293453) (lf 3293453))) (node (node (lf 12416393365) (lf 13825064988) (lf 12416393365) (lf 12416393365)) (node (lf 14161584323) (lf 963886874261880908) (lf 14161584323) (lf 14161584323)) (node (lf 13282160193960214593576) (lf 127553281785876) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3490125)) (node (node (lf 6641602578041397330052) (lf 8412526032412612132894) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100344827939109294114947140) (lf 936845487771353136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194319) (lf 8560172043696106668064) (lf 16175194319) (lf 16175194319)) (lf 3408255))) (node (node (node (lf 7379454317793767374980) (lf 1080962874132037637) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510351) (lf 9298122878036193493036) (lf 97318524510351) (lf 97318524510351)) (node (lf 9003002018649834406036) (lf 7674737324360576057356) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 15638143161) (lf 990900782289879110) (lf 15638143161) (lf 15638143161))) (node (node (lf 12013707411) (lf 1026938369496236037) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 126457662455886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564335777) (lf 846759203250028564) (lf 14564335777) (lf 14564335777)) (lf 3326231)) (node (node (lf 51129237020685) (lf 131948912148508) (lf 51129237020685) (lf 51129237020685)) (node (lf 56630687948871) (lf 8855401038958056620110) (lf 56630687948871) (lf 56630687948871)) (node (lf 909411) (lf 972880883672088598) (lf 909411) (lf 909411)) (lf 3227993)) (node (node (lf 1035923583015338118) (lf 7896044219945569435678) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100949364644900102929465358) (lf 15235481688) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057856721) (lf 846773497975144484) (lf 132507057856721) (lf 132507057856721)) (lf 113258623778844)))) (node (node (node (node (lf 1597575) (lf 1134993976576671774) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 9298113863140357341214) (lf 15637815465) (lf 15637815465)) (node (lf 12396716465226540187664) (lf 846759202713157644) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023669) (lf 936839988267057190) (lf 2023669) (lf 2023669))) (node (node (lf 94567463469188) (lf 16912539772) (lf 94567463469188) (lf 94567463469188)) (node (lf 7583703087) (lf 7896134300734210031662) (lf 7583703087) (lf 7583703087)) (node (lf 1108004270019068102) (lf 7969669057857863204878) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139104597278908) (lf 13960200272) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 47830836387863) (lf 837756396002066460) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325099) (lf 139653412798566) (lf 12819325099) (lf 12819325099)) (node (lf 130307766132901) (lf 846773496901402644) (lf 130307766132901) (lf 130307766132901)) (lf 3359023)) (node (node (lf 1318945) (lf 1144031961552699420) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 9298194966416557129828) (lf 5973352521) (lf 5973352521)) (node (lf 7584194637) (lf 7305649331493499338784) (lf 7584194637) (lf 7584194637)) (lf 3309929))) (node (node (node (lf 1613957) (lf 1026915281966759980) (lf 1613957) (lf 1613957)) (node (lf 11068262641749675245580) (lf 9297942734051098345516) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1761491) (lf 7674584201973245181964) (lf 1761491) (lf 1761491)) (node (lf 7852564533) (lf 891809489551409200) (lf 7852564533) (lf 7852564533))) (node (node (lf 7600842263877932630150) (lf 117656804573260) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8855234388183685070992) (lf 7822257255745224917044) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564384921) (lf 7674593210272011567118) (lf 14564384921) (lf 14564384921)) (node (lf 3514795) (lf 936857580453101638) (lf 3514795) (lf 3514795))) (node (node (lf 5972893719) (lf 1135001672419213340) (lf 5972893719) (lf 5972893719)) (node (lf 139650796044462) (lf 8412670162993851039802) (lf 139650796044462) (lf 139650796044462)) (node (lf 135805189808295) (lf 12751896596) (lf 135805189808295) (lf 135805189808295)) (lf 3408193)) (node (node (lf 1351717) (lf 95668115193886) (lf 1351717) (lf 1351717)) (node (lf 1695947) (lf 1022413883174158368) (lf 1695947) (lf 1695947)) (node (lf 7584211047) (lf 104466222415904) (lf 7584211047) (lf 7584211047)) (lf 3449251))) (node (node (node (lf 1384583) (lf 1035923580733145134) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486540) (lf 927836086473424940) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726248130400518164) (lf 972880883000999948) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2089207) (lf 108863999754296) (lf 2089207) (lf 2089207))) (node (node (lf 11879456911) (lf 1080977169192976462) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447603) (lf 139650460008506) (lf 103916265447603) (lf 103916265447603)) (node (lf 1810645) (lf 7674728318260832927758) (lf 1810645) (lf 1810645)) (node (lf 3244303) (lf 127558113624156) (lf 3244303) (lf 3244303))) (node (node (lf 14564139161) (lf 15435874332) (lf 14564139161) (lf 14564139161)) (node (lf 1613893) (lf 1080981565829988428) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 7231844335302459260950) (lf 15638257865) (lf 15638257865)) (lf 3490127)) (node (node (lf 8412526040113757855876) (lf 10603823134) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 100344827939107644646129676) (lf 15235252318) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 108862389141536) (lf 16040911023) (lf 16040911023)) (lf 3539327))) (node (node (node (lf 1155211) (lf 1089612) (lf 1155211) (lf 1155211)) (node (lf 105015240155279) (lf 810743595539005486) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 114358605185036) (lf 1761367) (lf 1761367)) (node (lf 1108019664322756792) (lf 13960183888) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14161207443) (lf 1135024762902249558) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 117661971955796) (lf 1515577) (lf 1515577)) (node (lf 14765654176) (lf 8117243013746342936596) (lf 14765654176) (lf 14765654176)) (lf 3490079)) (node (node (lf 1279072873654419468) (lf 963883575726948380) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 127007486173379) (lf 9371972923417646891086) (lf 127007486173379) (lf 127007486173379)) (node (lf 614443) (lf 990896381693231126) (lf 614443) (lf 614443)) (lf 3277151)) (node (node (lf 3825541159) (lf 963857187447865374) (lf 3825541159) (lf 3825541159)) (node (lf 114912858300559) (lf 5903597691702104670220) (lf 114912858300559) (lf 114912858300559)) (node (lf 1085498367919587536) (lf 104466222448676) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 117653515763717))))))
set_option maxRecDepth 524288 in
private def p24765 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40248149027114640b43585029a06a142c44e803f201240a43138fb1114540d644e9023007e402402c801500ce07bc8109026a067168c31b8f8ca06300ec01e902f8c923c42813c88b0c6e409a816c03b007a21ac3c6c6490f1940ae2eb8423081d40a631d902791162244812c5a31f19408e80888a28d231a143484ef9844e3be2810c55d0cc2404a125c24b0b2d09be80e81e1052e09ba80fc5d70846181280ec55d0ba618027a9c68f0e5f3d4c397501b9d52144c74a4dcf8f661d72636cd3d18da05c46e750198fa21b041a34f8d8d0a3e3434744b588a212d2120c1c304813a3e1698632861b1a24113830c9d1b197c1a0478d85960c5c17d47278f1a1ecc3934d7d9d1e3a342438d7ca02f00e401e82b104560972120c63f0a0a169c14c82230a2e09043c587bf0e2d40562c786048e3f1f5438f46b18baa1ac2809c5d30a85404632f8fb0a01f3c6439e500d8bae108c2ff500b8cc612f433c50098a1240223cac7950f7e1d6a804c6450ac6148a803c4b9093d40163d9878ca007131c23c50018b8e14c2364c7bd0d92015a7eec41f1fba015a7f0c0571fc207127ffc78b0f7e1f2a7fec15100ed3fee7f487750cf93fe63b986ed8f821bb27f3c4cd00ed1dd60ad8fe6896b12d408687750dcb1f0c37244b5873612d27fbc0f102453fd60a9812e9fe70e242084ff1899a3fbe21580769fdb0b2455c47b98f7e1ee430e47778f7a1dda36dc7c10db53d6e32e848d1eb614c27f5c7630da31f0c3684fe982ba3f9e07480769fcb0ecc33c4fe381d601da7f0c7090d8d1b2e25a80570d961de27eecfdd0d913f7e3bb8fdd8f7a1d92484c907121201da7edc15f00ed3f6615885d9052111f609e814b091d11d623a862308f93f5e31484d29fab16ac34943378bc60cda7e9c7bf0edd3f460af821d01da01da39cc7430e713f3e3d987969f9b0a64138472f8fa61cbc353c6870d4e185c1864fcb9e321f127e4c37717dd3f1e34e862506453f167bb85969ecf16847b34fc38cb2171c3524fc181be02f27dfc3770a613ef614c834a9f770ec403b4fb98d96015a396c7810e593e7e25b8f9e9f6f17043524fb58bb218127d9c7a70b013ec62ea86ae9f5f188c2694fad8cce1aba7d5c3771d953ea6342865b0d513e9e222802c8f8f10e426946bb8d761f1a7d2c4150be13e8e11a85969f4302e42064f9f886e128a355c6870d553e762e686aa9f37175435a4f998f8e1f2439f4f418bae3d027cbc0fb026d3e563268476858310ec21e802c857b0b0403682bc9f2718e47c8c5a90d19129e2d9833483cf079c14a44a1894e18a42504f8f87820ef4016468d8d0e1a347c6cf611f171a1c32c85c70d4d3e2628385349f0f142c2ee83830cd2151a34bc6390d2d0cde19b86b08f47085410785248d871b0c3d185809f0b1a547c1c5810f8a1f543d14f818eae1e1438d4f7f811a05ac1e1802c9efb0ca42dc825a9ef70a942f64f799ebe1f627bbc50d0a1e00b27bac65b09ce1a927b9c7cd0eab1ecc3aa4f718b4210541dd809507b93dbe3e387c90f5d3db677687ac9ebb16847ae85ed0e3e1f543d64f6b8b823da634386a69ecf0a942f84f659ba234fc0b88c6e9ec708d41484f619ea61f4a7a8c68704463d427afc7bf0f293d76111829b04dd1e963d285809eb71e5c3d987709ea30a643568f5104dd3d66218848c9dcb10e477246a58d0e1a927abc4d509a53d56272864d0d353d4e3ea87c48e471ecc3914f518e461ecc3ed4f4f809a07bc2ef8f268d971eac365453986a60e1a13ec04d0a7209f40f842fd807a083c0d981da85e70bcc31282fc81f31b943e1870281ef03e407b86329e9b0b2c1914f4b8076191c324811a9e930e9c200842c9e8f00ec0ab80769e8b14f41d58f349e8706cc0ec4de38c920bda6ebc5090a1a0da26e9cdd31bae0e646f14dd387420e746e94f41845e165a000c0090002114c1b14f3f83fa082c6d44f35809a3cd279ec04d042601da79dc0f502253ce619e85e306813cde07a815702253cd60f9802b07113cce0ad81ae9e63013c1d580769be737cc2f48de49e5f094c1624f2d85ce0c22795c31702dd3ca607181ae8e131f0c3844f27841e01340d981f29e4b09e4791c04d042207d23a6c7c10e993c861da80769e3f18e4343865b086215c62b886950f8a1b0c39787b7061a15f430e45718ae215d430e830d0f721efc3994efb89be131c27e47a98872137c78146bd89b20d8431e80950a0a146c3c586bd0ea71c5c3a98efb0afe0f7a35fc7570b021afc3d44f1d8bca1042260c6630982127a78dc16302ce00b278cc7d50e5d3c5e1dd83dc9ccf399462d83d11ccd3c561988e6c9df716b477d4f138d0e173c11386ab1e020c4277bc5050c7e169c77b4f1185960bea787c5090a453c363438f0b844a0c423a0c7df06961b0636087409e130ebc33c4f078d2615d41864f05887e3c0e1df84d29dfb18ec2d5868e8e631a1c77e86c30f8a3bd439886bb0fae1aa4355860b0ade1a3a77ac30f0c223bd2780c7d71dff1f243984efd8d0e1cbc3e9830f0c2e1aa277dc09504893be6164830c9def070c28d4e6f86c239ba77ac3110aea1a3a779c6db0f821d82778c6870b9e088c35385810fae1e963e487a49ddf0a642e783470d4e1cf4776c7d50fa53bae35f87dc9dd302540be4ee7887e134a772c4e309a53b8e03580710589) (q (ReplayFast.packedGroup 6 0x2c0a3e0cf75151627ac5918b0d163622640f1865d0a0e190c7ad85870b3216e45758a511de20eec57c822309d61f043ed87230b9610340518fcc801f003c3624f759132078c2c18f5d8c863d6e270869a8ae31a142b84f078d0a3c1a557c049155d3d4615790589e5f14248224f2d80ba40ea795c0191fe53c2e2838f5a9df310a47f84ef585363d72777c6851de91f563438eee8a47142429147c98cba3efa3e1c5cf1ea11af62d686bc8f831a1c82347bf8d123be23dec0431fed1eee28390008eeb08743ba47b78d123c2a3d9c6851fa91ec60a8830883cf08cc0f347ab84323cb23cec07f1e551e4e0728f2e86231a2418845158a0a1452085c033021514c62838530838b00d40e24363806e0d8a1b2c03706c9026e018809a812f00c404b409980620262092c0430249048e0218122824f010c093412180860482054c041015102b602080ac8157010405540af808202ba0f2c04503c9043e019810e838f00d40e3410d806604321bcc04706f11aa634386a88e2b1f2438a47518f921d423b4c7c90ed11e263e487888d9f1f5436747858faa1e4a3a4c7ab0e911c3e3d5870e8dab1eac36a474f8f561e72370c7ab0dc11d1e3d5874e8e871ef43a3470d8f7a1c32378c7bd0de11c763a1871c8dfb1d0c37e476d8f0a1db23abc7850ead1bfe3c286fe8df71e1437d47a18f663eca3c5c7b30f611dae3df876a8f071efc3c5473b8e761e0a3a5c73b0e951e7e39d87a08ef71cec3bd47678e761d9a3c0c7810f3d1c963c087248e231e04388470b8f021c2a3a2c7c30e89003e3e0800e8efb1f043be461d8f761872367c7b70c39015e36780568d9b1b3402b46c78d8e015a362c6c500ad3d3e3438f9c861f1a2418743138d120c4a34ac6850d291a4e34286928a2f141428b45198a0a146228dc5050a353d162d990369e87012c7fa4f3b80923f0279bc50b20253bf61158fd884fb084413e4eeb841e3d3a3d1c5090f4514e602785389baf08bc7be489780963e5a449c5cd1ee91f4e1078f428f4f00ec79b4797842a3d123b8c03b1e7507be02681ee83e301340f841f3809a07ca1c4c04f07110e36027838c870f013c1c34385809e0e121c5c04f071507d602681f483b300f40ec409f8072027a04ec039013906f628781bc86bb14341ae41198076046208ac03b0229044e01d8112817f012405f40c38092030a2a3c50b0a8d04c602581308267012c0994137809604da09ac04b0269030602480c08177012405d40bd809202f2050c0390141045e01d8116825f012c097411b8076046a292c5090a4914a628485288a8b142c2a245438a16150a2a0c50b0a81075e01e81d683bf00f40ef41db807a076a0eec03d03b90da601f836886cf00fc1b3436d807e0db21b5c03f06d50dbe01f836e8edf1a1477e45278a12149a295c5090a551d7602490548d7316bc80445818b66405a0fbc03f1bad078e0f18b0d03ee27ac59184eb0a670d0c75343c98cbe2c34340867b0956191c5818431091a1dc43d9875d07f60eec57541f7961a2c6c4f585e107162be42748faa83c72c6c59081f720b6417409a8b0d15162c8c283865d1f161f6c3d987970a66078c2e585310d723efc44a826707922c542b38077018a27ac44b88930686361474f811f1dd50f267c587db0f661e9c3e987d50f0e141c34285a30c6e1454346858107922baa35cc3431d5114d62d48aea83ef2c843b781f700da07d482d905e83ef2c6c586865d1516172c283868513d61ae482d8b2309d6411c3ed87b30f2e14d41b8905f03ee008c05d83bf0815417e1a18e1a8d732a2c5868b1b13d60e2c57c80c1014e0ddc673400f8d72003a3b7c76f164141761a18e328edf152434084ab163614bc586865d15161a144f5905b164613ac82387d90f7e1dbc2468431098e2c0a82dc65f0d5d3bae1c98fdc955f02ec04380898112165a53dc05702161b943634a3f94f60a7c1528a3e94f72abc14c8a7a86b70e24286835b0c6511062208443005912d60a2803709691d7e6e38e55068a38aa299c5c70a651ab634385cd07ee1ab4775875ea0ab03841ff9054a0b308ac07080e7051e3c9c12e50578c42189c33c5055811202f2829c049009a0a3a828c645209f1424292867b043240e2826d04d09ce13b4513504d9426412e2758b78a09319142b18678a007400c02784a0a08f172c32c86aca08b143c2c981db04b940de15c9036a087398c1a28df0a083336c1358e1a8a4719147848522a07f198c25186230cf940f63318647097219f281dc12b098640ea7f9c02507823fca801c6630942400c251503b8cc6128425183a720070d6c1c346838c8e400a340c6810c3e1a0a69ccfe70a0531a66348d3902e2372a7f3c4cb1fcd40e633c867b02be0c2274ec4cd0a01342632384390c65305e684817302ea305a684cd5102e2320a617cc2f1a1205dc6e54d4b9a96324c1f58d469d33336474e83eb1d3140de2eb84270c0940d63f684db110940a611390278b9e3d4e3428f52a04700ec01f9028a04318dc2d1868f8d0a1a3a80dc50b20411ac601f90091116227481186b1007e402481a803d007e3824813855d203540d601f9009204e142c3309034866f197c19b47198f661c6281ac5d90aba150c13c901ca05b380c69a82d91ca940a626384748d6340d43588be70c4e3ec419f46b1a06a189c285889d007e) (ReplayFast.packedGroup 6 0x447e234911da1c6045432480f6a2370e5c364511980ea0b0a88bc59d222b18ec34751138b0e165412d46a18b72193c350451d8a3a0da2888c52106d11c2e08086328dd306dc0ed46d7841e07ba0e2c46b0229014e029805100aa071438586e90dae443e0858005012d443624b8132a217191429251098cd618ca883c0f50229434e869810ca20b01fc04e46dd80f602ac04c86d10db9440e08586ef024502b603d80aca20311a408a50ff80fa036c05e46a79dda3c6435350fd8e7e1cf477f8eed0d4d43ee34490f90f421cd43ed86a6a1f3184c30d90f79ed243d67808312a1e70204878c0e701393eee01f8fbaa1df14841b747818bae10322abc6cd0f02155a876c43f094543ae2d586390d1d43a639d86f6a1cf1104251506d8c7641b2872c6591f163de43dd4f97874a3e5a871c159023543867b08690a1bf038c05050dd829e04d2060c0dd0181436e08586ef8dca1bba86cc5dd0b2d435e06d80a0a1ab173c35250098c72402285bc5a5216d434e36a86e6a1a301ac16144b19f721de425850cf8c8619e2866c5b906521a727f5cfeb0135432e32a8632a193177433483830a81431e30b86a4a18b173c35550c38c721a42860c6430cf942fe115825ea17b08ac14842dd83860b7285dc65f2173131c33c50b786c2146a85ac3190c6542ce7c78596a1631a547b086a8a15f19a4319507f8bba41fa2a2c6450a8942b631d9008a157197c35950a98cc2151a853c63b0d2942960a6812ea147075429250a1852e029c2e88270a13f1b3c3e2509d82a604d284dc21303e93f160b6816b063e3f1284cc65106d1425e3238476a12b10dc23b42f785960bda7a7c4ed1e9d364e6c9818319d5424e0a7812ea1230754847c5b70a5542362f28596a11710c422a5089845e0c8a7ecc2cb0c653d362d186370d2927ae1178f4c83c727ac0f1907b16463f6430f8623211213b42758af9161a17741df8f050706127c27884069fb3078c83d8b2313d63f64844c1e320f6421e7538e89210b0c5c1a0508382b601da7ecc4ed09d62be47ec8b0c8a8b19842a2508187a21f3c0bec6fb02f941fe1c184069fb319a4285843f07063f6424f4ee59dca161c7aa507d86ae0d9a83dc6650bb61aba83cc5ab0d1d41de78086a8a0d315241b885408a8b156c2a247a3821205ea2a2c5410a8a160c2ef87a320d207ba83ac43908e541ce7b0868ea0e3177c2a0506f836e075a836c10908ba1a54835c76d0f9d41a60d98524a0c70d4c1c24fd58d1e3eae7e5830e9f3b10dc2394f8586d211ca260c0f705c6044a0f1c4c103c6108458dc07300de132c7c244c183c601cc4f58af9098213a42768b0d164610fc25d86671fa9130657c81e300e62c6c2608b0d06ee3b2c1d483a7071a0e9476d84f900523aec26f8115160611446aa44c183c612ec21f807300de13041d38f85835e14026f4c5b50c961a6a6efc3a9075619e22b2cde91bbe121c6b545238aca148a2b3c085017514d61dd8f8483c73e740f18fab20c62c8c29a8b21208e2c543d48b0306de159c575453596363f0c3eb86bb1f561ea458186390a6a3b7426d89609f3b27ac0f18f9d1619078e0f18663097a10fc251906781f641960a8812ea0c72c3458d89eb1de2405c57c838b15160ddc05380c319c94186110856ca0bf0874184505d85220a4c11981f2a0b3055c089505585920c3a061c085018512fe07b811283c727ac0f184bf20aa130c58684eb1de22c8a821d0431c9d415658d81e309862c3432e84bf099a3bc43408edb164615242e38fc30fb63f3c2988487112e365a7d9c5a51f6512fe0f189eb097e130c7d544bf95f201ac27484ed161a2c8c21f84bf0cce128c0a7842d0a0140de6c284871d4140262d586949f7f0d8475c48998ca23c3a261c66300e2130c221c6811f7e19f20f1cb1b113222544f581e3202e2c8c81b8b0d09d63eac7e185e5077e1ea4581843120120dc42038443084a01da29ac4d50a6a1a52823c64b0b6a3d6a822c0851e7540ee04280bca06f12f47e0903ea02f178c82d5013898e1a02804c65d0fb61f647e78fd30f761234800c54909561a027fbc3bf1dc93fd62d486929f572be458d8b0d07163eaa3adc51508aa1db43c743c98b521a520f1c9eb03c60f247fa8af91de22c8c2758b0d077e198c3ad4ff593d613a42768b0d16463eb4333858d0eb53df607080c08eb710fc26984f11fa90f261e4853288872bac1df87a908862c0c1b78b150acf0d8475d44438c8a159c33d86810c5213c426943c983c62a2c58d89eb0cbe110c7be8b0d0cba104c2e580a706ee0fe43ad8f5f0a6215241e44f938b1a1aba0f1c1e308863e4a7c2c685044e3e127f9c6430cf53fc610f856c9fb310fc31984a902023d0a221c667097a1abc221903f0bc20e1c014812e9f27078c58d89eb164614cc2768af9077e10fc26987a909aa13845818b211f262baa7eac4a31f8303ec09744438942127c221812e9f7f19142b64fb386c214520f1cb0d13d6078c7cec4eb09d22c8c57c8ef18cbe3dd20f1c1e30a66197c5868a8b163627ac35785e107162be41bb80a719ca1f0606f80c08813163420441e39132078c77887c09f2f0d4c1c44ef1961a27ac321865f0cfa19ec77884e91ef93bc62a48b1b15163bc4785c5830d5d3bc62558b0d0b961a6c7788f0b06ee3df657c8f758bc21aba778c43109c6))) (q (q (ReplayFast.packedGroup 6 0x96e2c1858f04b5495e33184a89e43038405f4537843e3c82046c08d0116165a200c53708020e1a92ac2cd00591b5e0d986d6a4a705ac0164fe3829e3f8a3a4c74906c50cee2f1833a848f091c06f8aaea117135c845525187760f5a927c2a520f249367b785f0a4970a7c2f652498c4618a433e52478a1a142c3168627093e49161d38386a48705540d7465588ea11cc32a8770a48316c47aa42938db61bb4055800502410a2e149858f051548fe2e2827099d7190c34f4ce589d2029c6508ceb090e339237fc7cd200a146a1b5c50d0a120daa0c5c6ff031544fe2cd913e8fbb037481d46ff8dfe1f7291ec155220d3b36012802902dd3b1e6758ecd07d63b1a91dd217081148e61b3921706aa101a385c38523ce0e22081c1030e1502661e9817700f6031c04c521386a2484a91bc3e9242548d6038806d035d48ce1d48076a4630e9c20183848ef33ee43bc84b2a45f19842a0522d82b60c22915c181035d48a67dc87070351489e184875ea44b0ec41b34263876e488212cc2590b12098a911c66d0c6544461d89110a44305747f547498e9212ba90fc53d03e548761d8836aa4370eac1c441db83ae46440ed521981c6027290bc353074a0d9a90ac0d307a20262909c39306f148461108076a41f084c184520d831a04d2905c07b018e02aa904c5630b5e1802903c0fd026148161d48384a40703ec099520184363cc2411c41b0eca1d843a186db06c6002405548219046208403b51ff8bc21ad28fec0f52201446e023911aa3f7004c00d8076836f06dc16951f18022006403b42eda3e2045207bc0f702290b8617682e10c652ece3688bb2a3f30f5404c51f780d601b416f8308a3eb001404c51f3822647c67a580f6a3df119c1b351ed8cc619841c44117822e0b8c1778632a3d710947f351e986a63e5c1c291e78bba150a041c2e90f4d020604080830b2d462e1f681870155083e107918aa3cb066c2b341c581ea071204dc07b07a2026a8d7c5b3235d478e27291e18c9a1a7a7f5c03901c601da20ec399019a0f4403d8feb08390ffe1ff84050b2d1a8611286a686af0cac350428386ae0db213bc5af2019091e13b82830b2d08fe11f8575048d477e0a2844d0dd71bac086510182b244028eec2210432149223cc4370972191c23c46ef8dde0432043c08704ee02fa8edc17301f306a407c810c9e4303b479051d9876a10b28ebc25b04c2039404e51d588d21ada8e9c13901e204828e8c0db00fa02ea8e7c03d00720982887c3af06d11ade0a680f302290cee19d86b69fc306c47f0410f821e1b1a369c6c90d8e1b4c5d9c6e5221d043e372810e976300cc01b8bb2974f2e9c0b88bb0a39b006402d809ca3971bcc09151c996a20d845b751c78bfa41828e2c621238716e47ad51c182aa046a8dfc1231ff212ba8dec0f50231463e0a6918ea343142428791a0a377008404e51b988060e1a8dbc6270c5a128a8dac0b3081946ce10d825c8eb716941b0875aa3632fa42288bf6a35f0ae430247eb84d60aaa3f4c7e90fd601da3f3c7e50fce01da8d6c3ad06d146ae15b82210c0146a60ab811aa34f1f5c8d2ceff061d468e284850b00c2017c2b64fe58c4e18841da8fe49bbf189c3108dde97eb059c5fa51a18432076a5fac1631eed2fb65e28bdb068a2f625decbed17ea121c5de519f856218028cec2210611466e284850b233301cc038856ca32f164431684d2a147194c85151958b06162414851938e8e1de28c8c5b71e1d44360a9910ca31f03cc089449b8caa126c171903c8dd71bac3bd84ae8e931d243bc449d877e103224dc49b093a18ca667ccc9068a333a8c6c21303e514fe29e853f0cf1462e0d981d6a3130b4411b8322a30f05643b84e2998c6380411e8e28a30b03742b351838bf617d42cb4fa78b2a08dc7d384d2a3030d848b1517f8432077a866c643219945f62e9855d0bfd413e3228563209d432e28586690c1310dc86546078c12160c30347c98a0e1f228bdd0791ede3dea8bcc151026945de7c984d2a2eb1f343c585eaa0e741cc7b451738396451a8b8c3830cd2127a8b7d1410f8945b683986a4a2d70efc20351698a9616fc7bd5167857a0a9471551659ed215ec1894f7b8b423dea7d6c5d51f590f361e68242a2c714541eb87570f1d3c261b783b11e11458610d81dea2bf0ec41b7515d8c5210ec33c915b87620da28acc55b0cfd455e1bb889309ce1f6c6e783f2a2ab16bc2b1852505d61a02807d00f068d1ed63ab87b4a2a70a941a35151844a0c4a8a7c3c306d1453610d856ca29718ac17a5149854a1d060d087411ed12a068a284dd1501451e1658f1105ea055c08a51458b3a1a4a8a1c1d50b6e096a3c4c7890f5d45067768f68a27f152c28a513d82d20d0a89dcf6d0d4944e621f8632a14716dc85151098ad61ac403b50e78ce24422094c027004204a4873513781ee44ba07fc13301fb03fc07e8632a26b01f406d809ca26703740c781aea26311a489750a9a15215b2897c155022944b60ad80dd1f751d2e2fb85f30b2d1c962788604881f194c29544098812103a155c6cd0e4a0aaa36cc3630e961b62895c3b5076601d403983090c9219e2868c07121a1002e090800b03c944a6161821d043e1a02893c3ab0715449630f862908ed448e2f1833b0d693b862f48ee0a24310fc24f47ab8f5609727a1c0fb1e85) (ReplayFast.packedGroup 6 0xe0621f8669215e0e0424f45258b5e194c2925329a1ee41ca367cfb308621b3a7e5c2271f9542be28590aea64f0d7c9284faf9f5e1a6a7e5c3131f961a52992c59d0d29451e10e8f4685f70b2c17d80f5228d0e0616683811e3542be21f90aea357086412d91aa804f009c0b75069877617ac83483f2a64703f409b5321844e1b0a98fc22521d63f2c18952af8d12089493dc3bb255d486603f9218a0ef02541b085a7200a1d5438c8fb307c23dfc2a4841324f53c3678684eb20ed4c76046816ea34f469c7b446c38ba20eec361531b8172067298cc58f04bd4c5e20983f6a62b16bc78753138b66097222cc7cb0ed61162988ceed1e324592987c5b304bd3e262e38f88a04f08942d59026a61b166c3d0530b89ae0f22984c09518a543a687484ee8e271a8438953079a7e3a942298e948a4b4a5429242e585ca18ca982c3ad080d4c0e7768712a60310fc0cc84a28f371e6c24e526d807a00ec17d414d8b9a0eec87d4131829a04c22acc5d30ab249b478752ffa2be0dbc1d685fea5fb354c76c84511d711876343861ca5f7173c7b452f98b821674839473389b61a422bec7330af918762bb861d0f721ce42bec7d922c915de2be8576a5ef067404280bea1c3173c8708f689f4717647d152f59d0639cc2288d34a5e716ac83952598bb24962978c3ab09414bbe10882ba9f8b1b047e252ed82da05ac7bb52c1811a4b02975c6670d6544660379118a5d337b46a981711909372e7448cd3031235ea6bfc31b0b2d180e2ac860299af335c6bf81831b954b9e1d6836ea1b703c409c90daa5cb1b041a645418bb6150294dc29f25354b8e1d7836e8d7f1afc92852e18cce0cea96fc29f0b8a17c294ac03f007a14aa292d2950a4949d62d590790532088c93a87cca5bb17641a152db84460a647bf43e587ca17c296bd2d714a94b6692a8632a5af424458c52d58afa186c18952d3897a198c87652d186c24942967c5e508194b36312862b0cfd4b2e26b84db12f54b261dd87a0a58f0b9c19745358b52174429a52c5809a013c2a3470f8b2a0972379c1e50e1e1bca959c1cf2565454e83c8f9922a5436e86d81209d1f00a40158e8ea587105492852c1820605ba95fc3bf1f414af61138310816302c407752bb8a0e17243d0500f8b86403a95cc5e5077e165a95bc191035d4ad62f28406a4eb1c64121500f882a17aa6f7c227053e403c189422d859a08b22a1c5db0cca150a6b4c3af06cd32e66f78cb9031235a2116c22d24e90d5628485b721220d5495852b3846607b40de5225807a00e412c43c7878e17c2292c40f244a1492958d091244a428a7e2c1a106953dfe04a85ad0485370e8eb81cb1efe3f12698c3bb07bd31866988c6102e2370a957c5ad0f41357e10e82ba995f32bc0c48d5e996735940c48cb2995732ac6ad81891b894ab60bb8dc2a55732d46b381891bd54aa66688d79192f061c64b4cd1830a060c66852a799e634440c48c8c983730d45ff818918354a960ab910693d70c944f54fa58b863e92951d0d1251d4a862708356a53f020404e51d7a3ae01fc13046cf8d9e1e1a1aac3550b2d4a761aa836ca53717142f652998ab64a5e3308542a52b073c0164e3186aa0d9a3b3c0570ece106a717c6450ab6151490b852898d301bc617c073035d30467188d21089a38ba558cc69185e05cc0ba8c1094832ac45208a7ca5270a3414585e520754a46771928f81d206ba558c2a505322ac2946c04b00920672945c0ed0589290614f8a409e770a3479d8294a5131684121528781be0b127d4c4eb1f513e862f28fa0a50b01fc04f52839ef61b0c3d652818b6618128a5c61f229549fe2a485ec826303cc09852798a9206fc93c527da0421f1478c8eed0c6e168c7ea83110c2e15ec7b4527b852e181a93cc5a30c6e145a8abc5c522ad49de22283c309a549d60e581bca4e716c42dc8a6ea4e31f142bd927084df09bc80d5259845616cc2cb4f418b660efc7a0418b8b9e13b4053818b0d49476e2708cea9877025461d4fc78b7208bc7e34fef88523fba8aed1151f961efa8a8c2c922a144262b491089f4f05048ed474987361d2207cc14101f1045e0ab8116847308e47d3446188c245721adc04f06b5493e0639258a11718e4845524b8b3a493a8abc59d2495455632491548253019409450a581e6429287cc5cd22ad15de2bb90f8898701cc2614f2f8b0a3cba77ac5c51de911c60a884709fc7012c7f151e9874a47a204dc0cd013546ae2d991aa8dbb031c36e512d844244b2935c0e524d514761da851c88030eac20041c582b2071290fc215243d47be1d791ee8f9317243e440ad818e02b2804c4db20111ef609c87bc8f7719643dd4793843a1e4a848c6532121418e1d290629dd706cc7754539874a14e23e9c03d0fa5495616792548dd7051437550bf856242fa938cf19062549be0d08348a4db485c2a050f78ade15d487b4fdb843a3f6a935c217049e0b12177c15702360bbc07b479b81ce02823a2c7450f3511c6331813288cb11942388632a4d317942b35193890249a48c984aea4d312041f48378a4cf009c099408980ea01bc15d85d90589021e06f80bf010e0222932c5d70c06498e2c3840ca1df0ec4877526181ca028292fc0df0acd462e063807b07da462c779841aa4bb163c2ca8410a3b7114c8ed525b81ce441292cc3d50db9)) (q (ReplayFast.packedGroup 6 0x48762b482210c5a14242868f47243a2c1c1b48682a43b19dc284850d089248748d853b98ad219dc110858b0c5a14242c2850d0c0a10ac1b488a71e8e1a0c9dd51c78a12142c1da91c69ff7088431385090a1618848308ffb27714eee8d88b06a773162c2c28604a76f2fcc5d58be9276e46c68d88bb6a76f0f445ae53b5842a07c215dc06700c60aea9d9c74d06f1406680c9020a67f4cfc28a53b18a12142c9d7c06f00da15b21b5c3af06d54eb62f48bd8a7571424287824d042e07629d4c6270c4219ea9d3c67d076e3fc29d2c3b70ad93f362ec8fcca19f12f486753a38b12163c3004d13a746344c0ba8c18a74705cc9d14d5f81d2357a7c4cfc31ef23e229d1c177186d4e8614f8e32a4c704240e18d189c2b392470a823d18fd368e2c19262988700ec01c803d1a32310c0b88da2a73f16dc2ad910aa73b0a641528860a73712e433c53938ad215ac03b537f9bda05c48838d5296ef187c3118b769d8733a41f88ec299df3b4c76583eb19dd495e027804b087e495a8b2c3bf22c94c5e1dd90f88ccb176c33292c4a4030ea41d98406a2e749dc78d510d8aba48ba870c5ab27253f362d982b11dfa181405193169f3300f49004f918752443424b80290709311e6238c59042607ba7bbc2231f99090e2d592fb0532088c7cc87db0fae1c6435d824302ea1a4a5bbc04b009e12a221ac8ef0c72231c7c8890a8127024c0f144338c7243820e0c1c109d6139c50841c1944a13b45bb409382d22b6a007c109214e1f3c37d817f0122024c0bd87cb0ed61f3480286390b520d849bf90b720da117c10383a3038210cc21a8149001d3d2626c83612721130e7bb86490c66111421c9173005904be83284c3025d365e24084871b2d020604e80a10b66020236ec3d307da1b721fec3a71e9210b41fe8596a467013c919417d812a05f43db53998b9e3d4a986c4db1db94b660b88c5aa2cb17842084f838c163da27b0c54b1ec21f6a30ec3a70711186e3248591078a4b621e0c4310cb6187205bc3c1016e104230cc505261915ce2d092828ae314142d18f8320410f8630c860d0c26186c2b843d987c215cc1ec50f5a1763ffc85b4f539ea6459430890f4a2cb3da43058f52a28316743474fbd859245927ccc5cf1f7a3e6439e860b22814e5e1e1835c9f8b0a7c7e287d0a14f13742d490a6a6533bb47b5532180fe00b26e1c3251b8549c687b932924e21a3a977c085033949b6324803d00760be26e1c649059649b46e149b3854a26ca0fdc04503f53e6683c8f991f7942fe2d990bea1171a249905077a0ee3eca6e1cdc313d537f671e85131bf909ee06f827b25dd1f760c787dca0d70d8485d906b211541de7ff90ba9ec340147d94781877e1e02355cf610d55402626b900920ee1f329cac0e522094e4e11187a4a7230254638538f89b61a529c6c7db21894e2e2d9825b0c094e26311861f0951431e34385cd07761e8439a87db218e0c4a7ead0730c2e3f529c0c59b09ae0d849c090baa70f170435553858a961f229afd35f079114d626e8534a70703b421653819ee64b0a9bfc4d7267e3eca889c54b22254df63e28f192579370e18f8dc2a6f70e647ee472f8b9e089c3978732a6f3011c0228f889e034bec78092bca6ef1f343c59156a6eb131c9b9c6470cf901c603980710ada1a029b8c5630c0d4dbe0cf84fca6db17049b5c4eb0cb61a929b4c40726cf0ea41c45365853e3e929b1c08502dd4d86331867e9fa316bc2b192092092148c2ff8fd10cf54d7e7b792dea29317048a453538b524d4a908c3b524214d7667781831b2d4d6e1df9344a6b313647df5357854a3e929aac43909be134a78ec0b91f423c742108388a6a713743494fe18b621a6a386c23325711bc635d869284e708440dc827303dd07ee0fd8fe080171bc4386800a80f701ec054425384a649829a8c4cf0c654d3e09a812f0cc603f29a6c6430d354c2e7258d2508a238f2956c1550ee11d4e04a85ad0ea5464e1ca9192a11b08d48464003a37e000c258443b88ea10ec1b451ab856e46aa399c6390e6544b60b892ac8f03108c3c0412980ba04a2301c5af0c0542de31e90b69f1319647c450bb8c724c2a7d9c63d1f653f1e1948fc69faf01248964deb8c8e42ea688d2f701be067260bcc171bd634440bb8c349f271384562869b1f5e187c7c94ac58b06161c7eb86ae8a8319942a0494f958a136426b894e958b251c26d8ac496c32d8426d84d712e12d864ce84d916c11ace3578f390d654d0e0399342a69716d494a5349812a31929a3c44b1a8541fe21f83bf1e0a45c4278907ea68b02e478e46bf87761afa9a1c06b0859444e2df85eaa15f16cc92c822b0b020ac482986010c0a42bc889510381e2440a9a0ceff06193e962cf8fa49f573eac348495192824a844a8533f9ffe1a5299ec35306d1467e2d985d9233d4cee2e085ea8c07174c30153398b52168c4b950b38bae42ca8dfc13f237d4cde23b847b098a0da2964c5a925914cd628285a50d3f1a242e782270f41193e327869ea6671a2411285a10f413cc62d983bf0bae108c80f900d080e0adc7985331875e11ea78bc0950b5a3c5a997c4a30cd214e2996c5d9051d2b2e2e68acaa657108c27f4aa38b9e2a8a39bc22b051d09462c3858d0c0105f60be87368493092412885969547173455150af84363fba329c6310379) (ReplayFast.packedGroup 6 0x214a407c279007600fc32d847910b51ee62e9910c8c83089c9cc458190e249144394493912a18e4224827900ce00540f7803f0d72406c44588910b4640d4346445d86c2135c85643c18c8a14a2194d3790aa909e61e0889d0652160444a832904f248748e79321086a1f147768f191ed621f430b830e886b18e48a043c1865209e4195918086534c84194863d0c7247c2194c82b06524c848f887ed10fe00e401f8361012a31d2194c27920f21f143e886c1065249b417f83c110fa05a43f6926f101d0f0678c87b6865309e499082c705964c7c43e42798c82241422e827909c2211a13cc45d264210d431e806500ce0c241e082790fae3bfc44e886b0652415443e43c18b02225213cc22b2642487401d80390026005401e85c1113a21ac32191c50b720ca43f6825d05a621f408482c91a7e3e2c7b483c1050209e44488657110e151c31984930cf9117648284d50c824c8421a863d243a350444a886b08ba4684448445d90fe3d343e5876b264218f4282921d0d0e0d8487a90772702152444190c9110e196c218845d05ae1ee26a0c5811055241643f9321120a00ec01f843506c2135c6a090f500ca019c184886b05b239722f6c5c10bd9241644e88790c8220aa43cc5b9269920c62d8934c8c8310d443587ed264200ec01e9262886b4c8490e803d007e10d4439864b0d721914294908f10f621e42a488270c7217048bd4435886a222c9908641243a00f401f864b0c8a14a42ad908f120a20c4420884709ae468221ac43523ca4c844618805007600e4084809518314d2e71e83d118a510d601e803f0ede1f343c5934b11161914295868b04764c8490e803d007e16ec21a86450a52135c2a48f7b118d4d2e01f86b9111510d6345823b2642112490e803d007e16ec32285290ab6152421a8f7b8b823dea847c03d007e423a856d0ad1ffe3bda99fc6610aba42e2482c03d007e241435c852b0b6e21123fec4dd0ff94cf6330855d0cf14c868118884a173191c85c52b78b5e149a482c905107d3b562288eb69d7b00e401f8c891d7a0f4476a5245807a00fc32885af0a55408e26f90228de316a437849058b022412271c03b007e193421c84e308f5487680b88a2a41b16e47ae508f8c8a423a8fdc361012a3132818c327206143b633390ec9eb30ddc7ac48b3915a192c45951f191164796325889c86530ca48c051cf864a40c23adc63d0eb5471e1b08ef6a3431674346464b8c964d2a8c0c22b0b72473a46cc8d91032139c40a48d989d613b446c5177874a4cf28b1cf7520f60e2a236c46308da18ca895c6230c3e137c8bb51038b4a4602756d1031d620fac756510387e20fb47554fdf83ee0d7c8d84fc98a16143492246f3876a3f22090c6f302412f361c98fb894f329e45e64bef9316263c1bb897c97d30e7c20d8fdf095d2f360238045179907de5f48bef17d207dc1d890568dab04e488140978daa025a884c0eb035d3f26284850b0bfa3fc27adc46f24791176218845c9eaf179c2b64bfb81c6490a5f5c0e302ba06ba5f3cbfb275a2fca5dec6370b464cfa5ddcbbd17732eec240848517712eee5f5848b1775053e0a7920c94f7012c07d8a7a97b716443168f5697a3189c31684a58096013c2524bcb82ea04ec0d4461d8a16143430e4a7b8a1e143401c9320914f16948b148a182b6417a388c0dd1e651b360ad92b68c03056c947451581be09fc8f2436b833242920f2c0f114f506c60f281b11f922f645f3860106d62fb445386270b16164c310867d02ba442459193b1053e2a3c1478195035d06c65f181b1164a07962c286211eb506c61b586270c4219ec8d085fd0a92142458c86370b464eac8958297114222941b58be717b62f2c5e8902117e608140d887cd0fa24014360851506960e640a380d70d9a1c440f28265062e0cfa8dcc4db160d468e26e8aeea213162c2c2860501d644228d0c36b2337189c284850b0c424e9c33d512b8a16143c10881f2a21f0c5c1974fc986d64ea27ddc5850c421a6a300c50b0a1e0e3e10a81f286d70e3c300836b098e415a03ac07300ea0c221b5c36b20ad2fbe284850d221d1bfe2d186370dfe3d3253cc50b0a1e4632486c4870ef11806486838f0b0a29e42c58601275617fc076821d0c4e44ac284905702be2e84484490d921a0e3c82b490d94f20e3c2c58585121a0ecc2ff490d82be3eec53c838f0b161614285850f0a1a18842ff86010d3a087407681f323f647c4358802d246624345e8852f17dd3eee1c78bfa94f329e48d082e717c53d4610e928a97630ba48d44ba197f62fa42898bca94f329e4285850f043a07cc1c786270c5e14243109057099612f41ad8bfb17d22f2c5e88bef0a5e144c5d04a79871e189c2c585930a121614285850d17f62fa45e58bd90a26241c5d18ba10bd20a9414f905717e629e4555815f22563d4479e8bd1051e14bc8dc8bee871f2f8c1108fc923360c24284850b20c20ed48d193b11f7619dc31682e90d060e3c3c993b6871f3f248d193b10442466c7dd830905d20b9c16a85090a1641841da838f0cee143c0f98bcb238e2fcc5ec8bb101b22fdc5e88bb7028a0a940fd51c79f92468c9d8822123363eec33b862d0d0646c45c74fc98cee4ee48e3921d0c4e162c2c8862d0a16012c024804f121a102c25288e31f92240290ed3b9238e19dc90e80e90a01)))) (q (q (ReplayFast.packedGroup 6 0x21ac31d806300d20f2c2168011017e00e400a8017007e019c0f8838710be138c15f852f07e231f470f83d505b514be13c824104ce218420a85c30926218c2d4886b0c76018c03483cb085a004405f8541197e0b6e34a852f22e90afe249827910c616a431d8039007a31dc70783d50d2a1f343c5908f0bd6144c42e426784ce16b411183bb078221ac1208493057e105448886850ede1f3495d907b12150afe031824104f2019c35882bf00d20f2c2168011017e21ac01c82db05361b0c11e87d518090b6e2d6822300c6090413c80670d620afc2e883bb00d20f2c216886b092600ec01e8bd71a4637ec5ea82db0f4a49ec3d787cd0be21a3c48842678d620904249884504ce211a3eac279007600e400a803d182a30fc62782d904d6311a02cc6af0b060162358c6b104821f5424989110b520f044358039007e457445887e1014e0fb440e833918d60f4474947e18022018c13c83cb017e090403387e105860c5c91247e1807200fc66a83d118051f5612086b110d6018c03483cb085a004413c80bf00ca00ec03386c30faa323c16c830919991f563588241014e20741208493122216a40318069079610b41e0886b22ba22c419c8e9e8d87090424989110b5221ac31d806300d20f2c21683c1002209e405f8039007a00fc5e48e0b197a30fc05383d5103a0f243e2908b11620ce470246b180c601a412083cb085a1054120827900c6019c161829f1c91099e2cf886b0d0a18ec133868e8a8300e401f8cdf07aa3012133c4150b3e17441dd806300d209041e5842d0782004413c80bf002a019c3e687c51b9e1e2c2f885eb0a921ac41fa8bad06e21b0c2a0826703e232fa358c4150b3e09e400a806704d209ac36181ef179d15c631d932487973bc41e0c0130482244c249891504f2219c43591170f9a1e2c8ab854900c6019c161803d007e0f2c1e089068797004c13c88670926245488b87cd0f16455c14f82a1807a00fc6fe42418542124c120887b0d0a09e4427803f0d72157443986b110ea18dc2d985f90b9621bc4138223053249d42b883cb1c790a862498241054209e442786b10b660aec41382991ca10a861208279109e124c01e803f0a920a8443986b10b660aec41382991bf90a8601e803f256d0906249889d0026090480888f3119e004c033806500c601a401f86b91212124c22e884d0b661ac2120c64700260a8445180670926197c35890390b66152401f86b910560904445464b83de150a02cc27900c600e401e80670b1e175402c45258d3616e419642dd8c7e0b72249c2a30925138e7568cdf19c20fa466e44938a4a138c325801300c6005c0338069092623cc45d88ef0cbe3dd483d88d5085a23ac1c3856d082a152c8678ec106ee2392249c4e1002609e47c9886712261494467864300c6019c34d85b9109a0afc14d849310191496325801300ce019403180691f262422249c039007e47ea195c5d7084645aa0d3cd21189605c46d7401384f2018c03385250586124c32582a10b9e1f5414f87e1044e004c0d390fd06960d1c3f2832b10e51f9615087e1044e173c13c806300ce149416186a70f5a00f43ea829f007e166c6fe929a80271f8418582a10faa0a7c13c806300ce149416180130d4600f401f833f1bf238b43f287ad23e2166c289929a8fcb1f8415085cf0d4220aa3f0c4930fc240c443e47e184f2018c03385250586124c01e87e11bae21f23f0c82b0faa16841508223053e09e403180670a4a0b0c2e78687007200f401f87e11bee31247138bd30fca070c2899283079621ba3f2c01323e11f8615087d504f2018c03385250586004c3f487e10fca22ca3f4c2a10faa09e403180670a4a0b0c43687e5862e4e823f0c7d505420a7c13c806300ce1494161803d007e37f412047d58a4a225230ac03d007e4a54294859924fd16061e98e3686570cac40245258546124e009889c865700ec0cf834518860b6469242a38b623d72150c27910a1069e13c806300ce0cac161922480b30b0c12e401390a6408c02c91cf059649b417f80130c722212009c01322a620aa02cc87f2046016426b87fc80b321fc435863b2046004c2ce803d264a1a343e28891110a3bb47178f6b111618541b0906d0fd900be35d91408027225401f86b90026160443f8279005e213c412885d038609e4412868b007200f43f28335187500be2c0882b0026222c11185cf10fe1a1c032806300ce01a481085710f9a4014017809507963bdc3f4402fa0421f3438c887f044616a412281c310d5004e13c88510b0221fc009802f0b52173c02c883f115a088c7a940598b0221fc009802f0b5218dc02c90291059016631b902710f9004e02c80130022005c9228524805f0b2c93682ff10fe124c13c802f0faa1f84412885910ba1f9440790210fa21b043e6875509ba025431b85a925e640641a485790b9a0a8c15081a707ba4dec1ef47d5859649b417f887f106e20fc40287d5012a182c93a48378b9e0b2c93682ff10fe16a424986372066406483982990cb620dc42090cb1075160601d803d0b02192442983251e21214e43e887f0b5209e432088508b03124c2c088530b9e21fc2d490730cb6221c01d803f08f222122c0c6370c761602429c87f0b52124c13c884f10b218ec922885d20423e343e2885f1dda3c64285880f1ed2173442b8fbd1e82) (q (ReplayFast.packedGroup 6 0xc401a80371c1a49ac63a486b8b663d14429900c90b30a940188035047d1e262cd878922d1166e2cd885890cf18f489f4863882613e2430c031006e0eec2cf841507b5217e0d581ad00ed1fde3fb87c890bb16349aa42778ac609da42dc66322411226240848908b5216601a80370a96146242ac03910ad1f462db822f064a07548eb46fd8b46408437ccfff10a905e60bc86f90dfa3c643e88eee90af00c401b8d3080731d5401c4855806a00dc31b851a83271a4c0bfc7cf0df605fa033c1510326019a008c0111ff5214e008939289870044261461b8022186a428c0112465213e0089172909b00447e84847802242ca1c0c011070121160088f309087004478d484180223fba41fc0111fc520ee0089254906f0044929483380223f6a416c01123d508e60088238905700445fa482780223cba412c0111a7120760088fe6901f00447f4477580221dd2301c0111df10b0600882c0863f004479e402d802200b203bc01100ed01be3248191063e490c91e8155251e01bc03680dd01d6131c8aa8607100a157430285890c0607cc147905b0685160640785811c8a0f4471c458187aa1602407cc51189e0f3c626460380560da426f9074863f064440780dd01d2180c32f8661100a0d041a1831f062e40bc793828e8c07064430183171f620d02301c80f01c603a407580dd0322201440e8343068242fc18f902f051e1f4c3018f26903b064440286ae901f40440c8880f06821b3417b480f8c9206447998317035e1334746867c8463097c118822f02dd2036632823d1c0520162ea92dc8ffb066496947f79ef2224a3f6c1f52136085434047e9897a13e23f3c62d0c52188c99146ab83563a722bac5750af61aac34a45db8d5645020f8c5e30bb607c23f2c3ed0312106c779920a8fc716a49af46b1808e1ac2107c20f0dad099e16482668fc3033c5e541fb806a07ea3eac5a525a1150e0458542857f105415f446188c20a0a085c139021512a607084a884f30b2c13c407b818e01ea17bc64905ed1ec63248fd885eb192417a47a5831e46123cac15702b21a023a3c68525910bee32482fa8e2b196c78645598b5e1562230c62308c11b8626d906c8d8b167c96146c380220edc10f8fe8821703c4085424f849e4982358c0d717991a3e0c4813901e2122c1bc91ca86271aec77f82c9222a15d418946098cc61822334c65b24e1192e00892ec8c2b013c02584a0879313741e4460d9b160fac6c64543802208dc929420f8022176479386610aba467c10787d30c923f422a0c159223d14de198833506320be632482f88a630044908446d82b211b488e43798dc21d1c055800906f114be2cd859d162d149e0c381a8896300c406386c48953100c05e434f869e0d9a249c13f0961118e48785b91085117e21b8663200d115e298879507e5110600886290cf249241109082881f10e49568476825b004429b85fd1dc502de00885e50cd20e0c2a39345016e07b47c78441025a12a21e6c39907423aba1e5c0330062302a1e0c15908c644721a2c5c30f16373c20a9068857f0eec2e183f2857713e407592428543198c323939a853734d40b88c6484f3192419282f48483374405dc3451cb501a60a880678f6219249a740658332419a031c13f024501667269261190900fe22f860f08ad00f600880771fb6087c33d403b802203b429b8fdb0cf5005e2d7856322150056008804b1ff9004e2c1858f04c1004613c88510022004c32f80591055004601d82790482004c008801500ce005c456863703de00f445885c522f615242a1829a807b404400940178076088c14c8241002e40844454017802e1f143e88f190d820c4c1a382c705fe49b201dc03b007a00fc00b86490a52152420785af04460a6412085ab00221a1445888a90b8a18548bd87af0c1a1aec38a90e1079a1a4a01dc03d007e005c20785af112a00f401f80170c9214a42a482990482171430a917b0f5e18449a040138026228a008c241002e192401d803d1e220c940098011109a16ac406827910ce233c26e92db0e3200e63e686928023005c324803b007a3c44192801104f2018c41280392739018e00880170c9200ec01e8f11064a0a7c14c884500730c5c7cd40118cbe05a4778801700c60194324803b007a3c440d78279064a0aec01c80110542005c13c8649007600f47888325057600e40348317189501a60b883171a410046032801700c6192401d803d1e22004413c80bb064a0aec03380690fce1f8c3fb80a7062e330a150cc291a062efc0bb8fd9099e36ca120c4931139005e15f8549002e0f0401e803f0482230c29485270c3e3c2a120c0170482231c13c8855053e0afc031806705860a8215fc241002e231c15f801710d6124c46582dba6ee445a15fc279002e215214dc8af0a9622b2133c63b1f95005e120827900c600e401f806704ce005c161934a802f0f2c00b824111be099c13c885700c601a421683c100ce0a6c2f488331d7a41ec15f42678796005c12088df04f2215c14f8063048209e403382c3079609040318069085a392200bc26704f2090443085c310d6124c431863b082a005c9258824857f423c2b640178782005c13c824104ce218420a85c30926218c2d4886b002a019c15f87cd0f1617ac2a4864a857f16a488a401784f209041338861082a170c24988630b52) (ReplayFast.packedGroup 6 0x4e46ac44b58d1e12d2431c04910c522ee10b821d05e522e645c80cf01ae313a45ccc2901a636c2457c8af194e031c614440b881622e406980cd17fd22e661980c71961102e06780d7019230121adc35b081522de6b181891bc122d667481831b1d22ce0a3813b19e922c610b821d05f122be06780c9180122b61d8835322ee156c1c348ab9a1a33ec0c18c8e911f050444748a9809e0e9403b404180823272451c0cb01a22ffa19dc0f1024902fe19d80be913b0544901489b9b32060c6784895830e060c68048918306309a447c145027235920a4c13b029233f2445c2870dad221e2db88858c8a3c3a441c449242d1b66022804119491a3e100820d1b4912d66d481ff1b7909ae10881ee801709ac005419587e21a3a060c1950181001625a8451000a003436c488187260fa4347487f88a60f540bb896e858b17e42dc82c48cd30fc4334487d90fa21fc64283cf18e921fe1e883d31d7121f675a8c7f07aa3b4243dccef07da0fa4673480d901a38aa43bc2cb12a521d632d895a90e74e5c016484d8c8a2132438c2a514751f4e27e84f90ec7056c07585308da708ac28485b70b2d0b9632482e48cd3031c3474001879e0e64069841b0eca1d8c3a186d1000247e20dac1b503ad148601986d2891f03b42fe91d884fb06cc13e83b10a421f4c8a7824888fb0b2431d8668869311f41a4813b0292123a437c43110dd1d6e2a4875a90df13643ad41bb837607ca436c2c915751c7603981130e39219e32c865b1615218e06f807690af1704565485589c213f2425c04d042a01da41ec6610cf920be8bb930506dd1716417903e8b7f17142e185bf154120e6212842100ed20d62c385830092013c208482f8cc612844048679070641823c7c78f1b7d1c9e6318d3302e2371216ec2dd0e4e3bda414c4151655144e2898a4c9017198c7cf48098cc64bc433c480381461ab23ffc46725c51fee289839d0aad0a16142875d0b2d1fd632d90b08fe3175c24e47918fae1aec399478fa5b234b23c4c2cd03b1186e1e1861a8f0f105431c87e28f0b18cc239835f03ed1e0e8b787328edb01ac18445ad9a660b6470043c78b82089415286a10b5a43ec3d683c68eaf08947a947538436088417c471da66211da38dc0e7253d1c5e09f84b31ff2018a36cd21507a21b62389ca3914be029c4db4311844a4ccc39a83108dff0a9414c8a9a8dfb142432286328243179c8b3400b83fa002c36f80a9000a001c09046f987da02ba35ece911c0e144c75145ad844a170415287132511166e3089140884f109c8da451b843e084479b442f8b3a4df4349440f8ac617fa0bfc647098e05e632f867c8223158c851403f860a3d1a01bc17f006e00fa01cc0e7085900de26384df0872425c32390750f5214e442d80370072223c37e840f022205e4404440f89be131c21c90970f5200d446d837708c6384c1788e7a8223131c26f8439212e191c83a87a90a72216c01b8039022205e68aa8462822314e4345888f00622374462837709ba10bc63c403991f61bf447b80170ac645543ca845b0d0100de26384df0c8e41d43d4853910b6167401b87ff11ae22f426e803910c100de26384df0c8e41d43d485390872223c01b81f7081e05e4088865f0f621aca088c4df098e10e484b864720ea1ea429c885b0262044428d8bfb02da43c4281451b8f5214e444780310a360bc4440837718b9044626f84c70872425c42d81310222166c2d3c07f02dd166e018851b05e20d0462d451b806200d461e8c41090e30720bcc4c709be191c83a87a926aa05a42c6905b02f206b477d41798cba16fc2f38031220a122427d819f02f2146c1bb84e718f5146e3fa88ab116e146626e824482f300c4019880b02f222d2244c3ad0859103e2f384df098e10e484b87a90c8e103c3b8934309f5118e26f83da88b7086418443db8c8e131c2078efa848b3da43eb8eff0d761a443088f0682ff00fc0bf824509b6137445c42458ff6135c3f8417f807e223c0bf87fb048a1fd4778880b0cb2171c8b790c2848b18e43f885a910ae064e7b9869482ff00fc0bf819311da091446983db117110be4478035006611fc1bb8f971c22351473b825705e20cd21edc5a910a9091601a803704ee1bfc4744193806200cc2ce819282ff00c4019817f0e6508fe2d186f91e9900fe447889b007e08fc01a803700663d742c385b90b6216d4231882f107a18f485b854b0f0e1e3c2708f931dce3bb43c2876d109620e47e184890f7508fe01f823f241a20d211fcf550b7220a201fc2a3085e116c2d6803f0c8600c401a9047047e23b448184e523c614643c787910e3a09142bf87570b5a00dc018886307b5146601a80371dee146443b85490cf21a041749124847f00c401a82a5047e1c5c38d87830eae166c43088e90f52236a22dc031006a22e446284e5054a08fc6f4871711821e0c2cd442f854600c401a8037085e2314152823f0e2e1e0c27088671bd22302217c031006a10bc85b86bd0f221c7411f82a5101110be2708de9047600c440184d9250a321201fc4c7007e10bc15188ec885f1e2482388e8807f12f42558035006e00cc3a9863d0b4e146c3c787570eda116c01f842f0862135445e88311e0623ec43088d68ea7131c82392e3095600d401b8033118221b441884d5007e200c3b5875290db00dc48182a51c7a))) (q (q (ReplayFast.packedGroup 6 0x297c4db89b310fe0f34271887d12d9007601e901703f6098400e84f111ba048200ec65f20b6160c2c584c70136071c12a82610cee22142f3901703f60af40c090ab1de200f418282d51172244452f89b7177e050411880ef103a06a400e870303b220345d94261832242aa12ac677075e41f497182e1221507ee32f905b0b16026c778803d202e071c18285830b1e179c12f82610bc644649c182e101d2133c27f41d196a62a5c2178b26838f00f404d864905e6179c32f867b20f60edc10d856d21560bdc80b833d03aa06442f382bd0ebd037e68c8d1d1186352201ec09b0c920b5482d858b1de241ec80b85bf11ae42ac32f85e703a20a5c258911921a20af445b938301fe08ec95083251e4a0cf401e806d018a06b406f869d099e18cc48c82c723ee15247f881430a220c040e38877061e1cd478c878b0e7a07ec2f7859d0b3e25e20fdc4b5068d071e0a181fb11d2095410281c70e121ca418141fb916e12d418a8391072607ec62281711a3512d625a83030e521cac38486b1038e384a25ac20503fe37d21c8cd1502e230e218acc5702e234a2180cde5116e0c541c8814311820c041814391840a07fc6cd4315896a0e4c6dc43018e521cac3848fb9038e0e4c6cf41d18136416c2c785830cbe41ec2f38301099607447c9833083a3192412e82e703a207542b6867a86030c5c85542318336030a0f8c90903e2231206ac0d5115d07c60f88caa817f0ebc83e87ff1ad2191405f409ba15608c43898301120e131c83d80372156197c1c8809b0d6507c66688c970e4d026e82d858f0bce405c15e858304c2085c0f8865f2156162c88c83150476434428a84f10f5641ec18e90cd20be133c87386fd179a050c04d829b11d90e467c9910e862b41f43ff8d6907221bf4766831523ad0c067788713215608c448384c720f6235c18044b59b7636e46548d591a0a19a46154391a1de1602180d07b006e42ac2f3901721a2417c15e8f25067213c428a905b0b16163c2c1865f1f2606440a1823b08160604020910f04c2133c0b181b70dfa439c971809b05360e444a283011ca9026e2058c37096a1b446f28dd9013632ea389d0ab0462405c77885e70e261a743d5c15d251d1c4e0c8869da2324e0c27f42db982e0b6c955818511dd0b6e16d8187030a05cc64542db983605dc95342d389ba136c4fe4231a156416c2c5858f0b0641ec32f85e705b60edc33881030e2608c434e8317065a097410d856d039a0b4c9a84713a0b6160c9a6823185b619dc11890ab221e1d7a2c0c7ff0c8a2f2433d42dba0b6163c2c190ab0cbe0b6c321869d1fe60c5c0af87ab06590b6e11890ab20b6163c2c1910f04be0b6c2788911177e22aa16dd0ab221e08c477885e70996133427f842d00da489a118c4c70e2613cc32f905b0b1619c40818ef11f2642ac4838583202e15243ee84f70322443c11892771ad2372c4628581140a274416d89c08e273bc427b87dd1f2605748558191098e416c2c78583202e06bc88784f300da097c479888503be1c4a5e4c67720a24b8a455d017024100f626684cb0079036e45580db02e22f225e7d1b300ed09e63e8914d04f12f369548dc697973a2c73f85e91c552f26611818318092efe52f8171136d22d6488889b0d8e17a445a438f80460e3a172c58f0b06097417281b6975b05c4629400b9b6a32ec6b5800b1b55243e168802c91ef192448c48b5916a3792451c90f1b911c4e43e880d0e26334a1e6c177136d0e461e6922911ee0e420dcc1b903dd035606a88a2959736646b785e91b1d2a862f48ea882430484498413d9c9238847308d8f19d2032c09e800a807b00f402f82c2953708648374a5f98a632242f48c7e9473054c93349b79a4a355c2f48d4c93673b4472685e91dbd114e22983cf12dd24ee7268d2508a638f248dcdfd1ca12466319867b05be40e248ac5e70a1614249d28be69227037c01e49119be636d2487cc6702e234da484cdad1212347a485c54b127524260b88c48920f066484e41bb9e4e06ec17c48d591aa32423c4cde30f120bca482c3170661240e41d8de28bc7178c16188e491f7056488340418086010247bc3cd119648a2479c3af20fa38c426942559a5605c462c41f1836607c2125c255049523b6476891885cb160c2c7858b05ca0972431c21f10c523be612817119fd23b649689291236249c2a582da91d705c40b98c7891d3345c6d08171187d23962c1931891bf49dc1c248dd91ba31840b98175181d2376616912d1a0d22ce19c819c828722cc0a148db82a603fa46bc3a9071523560b88173180d234e901819c919f178c147470f8b0e1c3a465c39d072e3aaa36cc6d91a0d231e0a992028963093415e41db83b61ba425848b99172231a1c8cec107223aca020c0470081050e0a18cf3027a341245cc0d51171231e45c80d901a230ca45bc033006a00c460645e188120ea42f040db916e32c205fc50d1d1d01f606d807d017e43fa462c29f136517862f08707881a0ef620483bd07110f3606b81a90e0a1c1c36486b10799230602188c09167050445948c3872607ea3f0c1850fc112c62878632815b12c436d80ac9183011c0228d6c917b013410880768db336dc16c8d9c83a722a40e991768d8f36d466481831add1a3e66d8dd103063612087c033021d12d66e986d9096a1b1a0a1c1430282) (ReplayFast.packedGroup 6 0x8a40548aa70dbe10c41a4911a87cf1e2c3918227053e4b7c34f83e7247d0c4e18983c310ae2ce45a087918f22224a42bc65b1ed61f5c35d92f9228a18e426e8b288787198442b83c2979716742e08f6b20e61f5c30891a486270c4c5e54c1d8b9a1e0a5e5c65b158e2be444987d70d761ccc9a98b5a958f16742e08f6b20e61f5c30886391dfe1aec78384dd15c50c4e189866110ad07560ea939e90af4d5421c858d258a186a189c3c30cb6215c44987d70d760c4c39993531581215e5e592710592215c3c18ac6979718e431d8ac68787131c32384df26aa058c47483c30f4e2f2a60dc59d1ed61904540c7d70d762a0238ec639271d0f0e1e1843909be1c7499b914f230e41d259fc6390c6e2cfa60ac2a50e11304e24284811b11303e315867c981b0a9402c4c0ba6ae1ed47b84c098ac6005c33f8680980f3a0c6bd84851d1130163d78eff0f6d300e31e91029803139c8634bff8cc2177c1a2c59f06892fee1bb845697eb177c9174bd7807a33aa3c2c6270f092f5699487c497a71a1431c8431213e1cca5e7d10503b12f2e330864522b12f261798dda97870f8429a4bbf8bb20ac49404bb58b3a1a5a5d9c73904812eb686a930325b523be63288ef1d092ea65e18bb502e22ea22d6c5ad1ca50b366ee8d4702e231ea0e5c32f06620b340e582f885a30cfc97b41b7836e3a1211bc23705a206f2567c02b240918762c5861d08212b362c3858d0bfd2a863248de3152f18ac33d4a5f8c4618a433d4a3da32a3ed22c0c5811c6527ce24284811ac126de8089017225126ce0a4888f1a1d24668a290c3143910ee21d8f948f0b1884317862d0f0919fe10c81d6843f4a2c7a8821f0cfd23de1d68e3086b7175c2ae835a881b0c7c38543bd877a23dc93243bd8bae1034932855d0779244e203926908110ec61d8884a921712a40129230921319cc9114895912a324a448cc3511223022483ccd91b02060c6e648f787561022479c0f1237d157e2af866106f641c209ec5b7027923be0ba8dc691db3b646ca84871d9111ce314847291d7179436948e98872425a46dc639159d235631c86370c762b32465c1ed051d230e4fa89f906c227c2398c4e70e6122e63239074916f08948634739860e1ce245ac6230c5219e23fdc8530cf100fe01f9058840f081c3fd48af81ea4c72455c5870b1a18123cdd0d70f35226e0508c1690ff355464381711be121ee4778d6690ef235465a486d8092013c204485b856e0cd2422c2b3056a01da15cc331056f0adc15c80768fff0ce4975443389b610ca378c6f10fad1f1e18b819c8f5716a43204739860a01da39ac9f513a627f44e285a904cd1ca67f6830d0e721f7c7e18b1c804f008c0134713a1be3212140c049122509d613a82810b2d1c262ce924d228902ee05d8e328da32eb46924467830a119a091c7010e061bb436891f50245095681d807d84aa01f49ae45278192149a2edc5c10bb50b1610f82c48df321b456f44278bae109a363c0cd0df10f1e2cf83c6841f0134107412181c60482358c3a111950cee09c833a829305040a4469d875a0d9a2f1c4bd10b50f0631483c08927198c867423f8086124a007c23f001d000e09f800280770ecc01d45e18c7a40222dfc5d9215d115e2e484568b4f3d1442243818c920e022c0caa11d3d150603b883b0ea514ae0ce928d01f600b222cc6930c721162120c2411c6514965ff8177191912d66f88175190d12c63d487dc88cf3b4c7708e4e85e30bc438742d385a6281426c8a1e879b0f344d944199bd24b8a1e6c9b702ee297a1c8cd5502ee321a065ced11aa633b47648e4d1b2a3b7406588808583013c01682c106a611ea180c3011d9e320c1e88eb685e723ac17943159ed63db42f6430f8a1a142c2c8858b26d10c061808c73079e31f2180c3d307aa3ac2146c5830b120a32157c29f054a28f2077c0ef179d0ab615782ad00ed0bce60981751a8909862e0886704b744ec2f841f5921629320e8c78903bd05660708566824346ec89740bf87660482005c00b20b6162c32f854120b6002c2c681590f8e441a005c00b120e42aa00ec467017d002e0059395003901f60c381851945002e778801d0cbe01f482d858b2156074400581f509e2098445a825a84c319c408185a7063a133c873425b801642ac0fa8ef109aa405c7c9825b1426270c217829f13e60c5c715425b803a3bc40fa84f120f6235c32f807d039907d600e81d105e613fc2f384cb1de210b20e8c01d01c6057400581ae839b21ec7618cee836f34d40b98dc6827b073429540df819a0364664400b803a44d418082612246007483d88b324b6178432f905b11ae00dc7c9858f220a01b492d80e5122a07d4062928509aa06042f38163099e0c3c33b93af21ce002c12d9143036d002e288823b04ae0cbc16a8143001604f443d80df03a2106466784b51cbe35cc0ca8e62861f24545e588f7065d0c0600e826105ef4414179c0e709fd0b1e68992e88537226c65c42559ad637c40c48cba84630ecc9c141fb862e1d7a0f8c3310ebd034606880d31c91076614d8dc6838f2efc488412181c210b2061c03d0c9a0cba04dc02906d100f6292832e803b197c04d864920b6162c01e81c7003a1acc80b8ef101861ec433b858311b6131c83d88d70bce09540fd82bd099e04840f88943053e1b1c48e412189ee)) (q (ReplayFast.packedGroup 6 0x4b1428582c30552100c89a85450a8e1b5c0dc85970b76096419780a18c920282154c3bf0bba10440ce837f0d6e00540b391050a56072c3c742758bba198496284f1105a09d442740b3877e177433092c5080e0dfc1bd884304ea217c2ee849d01660efc2038661258a0dfc4218275103a140213ac6610ac207a48f341eb83d6158494b4057808a3bc402b4111a53a20ba02bc04500ae108c95f833f084621b4355886b1e29015e0888b230222015c56f40ada0d6400483b4057822201143d480571621028639c867c80af16741f188a5160e136c5da842f0f9a2a3c3aa80b90bca2bbc9ad92bf242e104c2128057014208ac1aa8b1920d60d8483b85510aa612b41ec80ad19c5028619880a12692295202bc43109b61be41978abb17c23a24084805717a509be0a880fe8223011408880930f520efc13785e5257e104c586865b16062bac31c84db0b52091434885790f9a1d541ee83d7012a0d8452886d3162909be545872f1605044602287a902222b5432d826f257e104c1df85e50b824be431c8b3f16521b4c26e8c1514b109be7b587db0fae1e2c35d91410c7218ec59f8abf1522455c121854921462962088c7a902222b9426e8aff0c724be430b8faa829b207433c41118b82167432d8c1b20e64d6c02783bf0c2218e431d863726221f1434984d509ba3c0c93b884f15822d6431892b31e39015e2418458808b0114808804500ae2b7402b8b250222015c58783c30bb22bb457d85cd09ce224c1dd87db0fae40146e78fcf1dfe4b54957814d04de0aa41ce8331149a2f7c13a439d8bb216cc158919f203a48242a487c9173d0aa67d98549233e294a137ce691f9a0cc20a6ca710b660ac48cf901d0a920532088c05715ba0cfc02b8b25161e2a34551822715da2bec44984e707761f6c5f293350e461a7c957859904de1ca458b811114a505363e48b8c80af015c1e18adf15aa196c154814d09ba1bc4449414d89ba16a4599814d0c7210c4399868d0dc21f2c56c8abd0ed61ee480d864908aa12ac29f42a996523074593414d86be0d8435c8b3680af015c15483c3029a2c421a4d0771729053657285a915fe18e47c68af3029a2c2c112855d233e292a154c05705520f0c57785a909ba2c1c31c86950f9a2bf41a48fcf163e141c2e487c9255e15248cf8a54869317642ae8661258a467c4268a55073a2c6213ac5af0ac61ae490485ff11ee09d2154c05707860aa426e83490cb61734122434989ba16a432d8af10c7211f41228f8d0af62ad457b86490aba19842ac919f06910aa63988ae080af015c54283c300ae0f845c38b7b05522d8a1f0c7ab0e5e2d5a02bc057151e0f0c02b865b150617341f085cd0cb614621f0c78315310e7611285e0855318e4023405780ae0f0c154839c80af015c57e43dba0ee2dfa1e1c4df098e13e493b88e911720f6c8aa91ac873b2c1c31c804715dd0d265788ae115ea178452342a989ce3c4a02bc2270cb6173c97d86a70fae1f1477f8eee808f13745e14045808a011c56e8261164242ac82d85bd0b0641ec891800b00ae1354546829f044e1a2458e8afb160a2bb4283859f082a0a9c35f87ad06be0d842f78b17012315244424047808a011c0488b47166a170c891826115262cf414f84db10521c22048d12321562c34005805709aa10bc5424047808a011c56d907b15b242ac32f800b00ae135456991450f9a3f3c3e493850a922b5c3228678808f01148918261008e2be4581863909b60f84545853515d5011e855907b2246197c005804700ae13548a287cd0f8a3f3c78c809106ee1f242a486790d02192403a832f071606641144091951202445744057832213f2023caf109b610bc5414045808a2c440228b0f008a011c56a80570b8e1964154851916bd0aa632c8bca80af2e5c4338bca808b01145928047008a2c8c57e8b1f0a0e19741308b0717a61be402b8aee84c3137c26388b91df613e40d68488845339e473a84851ae901160228b21008a011c1148b3b15b20ddc2738fc30fb6373c15f8b2e84532bec27388930fb61f5c6e78fcf1dfe2c741bb87f7270a0afc2a48261045239e419790a316c909863db8a6484533e5c4438b64808b08a4049804704522b642e3803715a6139c1bb87f71f12153c2a688930fb23f4c02284e70b3a196c8b6860f0c721234248813f0d96105c1548260845308a43988af88453196c5e54047808e2c44587822916190c4e32b824484530f0c56a85c10b3a1d5c563860b22821f343aa878b15e62bfc5258ae509b610549c086c526762c24083c35f020d011e114804716490a9e78c92d52115041e2a48886812310542cf92df25aa422c3d640578b8613747fa84150f9a1c243aa82a50d8a0d7c9c092d6808f0f0c57e8b2303022bbc2e1859d0cc213747fa84150f9a1c243aa878b053e1b142f5835f0a92011c1a285830bbe221455493811555011e26e8ff50f9a1d5436285c30b3a10543c585eb073a0eec1ee809110c21c24154829f054e373c2968b0708624e042aa87990f3e1b6c05483f5008e120402b810708b108a6189865b0cc208a459d8b4d0b9a139c35287db165e1e2c2cf8415068a4b7c2ef8a9484530f0c590866103022bec57684e70cb63dac3ef86c10fb23f4c3ed878b1b9e1d542bb83bb0b3e10544308345057e3e940a683e726761ab42ef82a70552) (ReplayFast.packedGroup 6 0x245405981c117f1128e316862714f6128c310857901c615dc33e4579a4b614022bbc0b31e65158610181fd178d157e94786052761156600d805d0229020607280808aa72f145db817104a62eaa1f0c39f07c115462c78589115d129e34c84a68a8f2e9c5e045259dc609020d3c1a70bd231b2207c877081e1492179cbc905e6342c0bb8c308a7f19346f48f8483bb086c98a81dc8a6b142c1df90d8823302cc08c84bd035a063433184a107ce128c027880908810cb640582a108be0eac00a4119823212f40594167851a3e8a08cc855016604640b38169065911e623c88ad08bd12b69d19312870f34ec0b88dcc82cf059c1c89104865b0cbc0ec4167895a059c0b481c9865a476a0d5c3170659059e256853f1f8e059c29a81ad035612b42dc80b3031a138434d8faf24ee18945bb938907ce165442183a910a207241c3453f832214d625685b91eaa12b427091bd09fe496c163452b8cc612f486044ad82d214ac0c684ad0a56463c197939503b114b690c85128a57121c05944ad816612b40c684868a330cbc73645139d0a31940bb8d34896b108c27c44ad8ebe443c12041e9a32a07a20b9cd251b6a05cc7264489a08238ca243c4bd207d120e2c49014882314f49da440f82ea05cc5fe41198cc6463c08c440787a22fa21f2ce871c0239c47148512829305241f24403865e1e3a1f3c61f0c46128a145cd511daa3b5a0f4c22b051609720e4c1c903d206f2001c04300050f9644789b3027e33ca145d0bd1dd60a2a08ccf9f02310f5e1eb8d5a87c30e541cd8eaa87b31b5c7758f62825304a46e043d799ee05c460f41299a5e05c462f4119823604648718128878710e423b43c19d02121c6bc439d82aa12fa1c8c06d0ed90dee6d78cad1b4e3cfc3f543118cba3d62162c5af081d0b0e240848b1aed0abe92d81d8852335c46938e5918aa332c3348e5685070c5c55842758bae1e6a0f3c02b071102e621886e0816705a402240578bbe0a42022c04500ae02cc90684e10f520efc7818de91f5e0b0c14192850b6220d405c81e709c20efc7d788350f523c0c161862310fa0b1c212831083cf0af45948a570dfe24ea05cc4e103cd02ce0228f9300ae0114059844909c23c0c3118629269a37a416185830b723c243cd82c703224c1a059c0b309c21ea41df8f0324ee188c314862d1fc22e3c4788b85109e196c7808aa5017217949ad92bf1e3a1c341d38425045a07b4162870a816702cc1aa84e106ae09d42708f0308924d346f48461058620d40f385e7057a0abc49d427589c20d5c7818449269a37a4230883503ce0b0c13a4311884213dc22042758bce0af413a8a4112750b0e316923d078213f213ac65b04e9079e93b83bf03cd09d678085c11ed21f5c77f87b7146d08ce8de8bce816702cc7fb8b8709c209841ab839c81673fdc0b392a109c20efc93b934d250a20d405981e7a57e3c7413a82c309f902ce2f382bd016629045ae930914e502ce32d8f010165059e2708f0323b6188c01e40b395320f1c51d4057808a3e4c02b80b3008a079c5a18b3109b2138493b8de9269a0db40b38b4b0b72027c1b0939114b9079e0f38233167a2cac26c84e124ee37a41b68fbf168908ce27384e1269a16e42c38fbb0c86134c76e92850c520e4489b84b483cf2ccc59384d9164e2ccc27092771bd20db47df8b3680af015c02240b3808a3e4c022823306aa13841ab92771bd220c41b692850166079c53e8ba3171e3d245b441e7a4ee0db4188837b14aa08941528aef09b2079c7bf437b96aa29ac7a48b7e86232dc45ae8a731716170c1dd8505062102ce93b836d10624d341ab80b306f62e4c5af8b851e9229d21bdd27706da20c41ab837b0786224c3eb8eff0f6e29421e1cb7d14d22d448e4809509b231c21bdc59917122d6c5b792730a0a139c45b40b3a69a166493b836d06ae17041bd839d078615dc05983d7054a0c4460283e487af29349ac8a6087872d3c1e38a66873b29b41e38b5686f7196c1bd83571ed61f5c77f87b7148d0dee27380b286ab1384130c64317ad08ce772804483cf3e047b840b39d4e3b740c884b480af4904130404580ae3bc4022405780ae01140f380b2845b08cc46541e7a57e10842f280b926b6013c11684f50322217c0f3884e845b4afc9ad83bf084210943d4822d071249dc27880b90bca18741aa8f2b013a0dec0cc8b2506e2076488387950a9243946038b9886f74c6c35b878e86ab013c198832f04961cdc39c87970d0108b695f84230f5209d405c85e5077e4d6c30e835524b64d6c1bf804f0bca058c421870d03da4a642dd822d023207621aac331065e092c39b86490a7d0b0e2f2855f03d6217a154cc6f1d4a05dc69f41b9a4361022059c045016610842128057037213d427b8f030c46227c22041b9808a02cc210842508461ea419f928d24b60aa48948bb3065e06e2154c4f111f62ac2059c04510da015c05982a9035a06ac19f82c306f6214c8948355031e441424e8da30812163c7cc825c86f71a040d6818f220a1e0424e8da32252163c1aa88e5258e09721aaca3f06623892161c4f324ee063c9b38408855301143d4833f0d56234c8838259a26a3d920dcd105237a1e3a059c5dd0cc24b14059842104b2217c0dc425984ea19842b091e704261a020dcc7a9016610942108275067e108c1df85dd0cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x302c51087cd13764e043aa878b145e4944083900e8543140417d934301660a8217dc0b313de05ee28080b30842109426f817b03770d0492d88971d9a0d9c0dd808502de03d420187390d0205842a041bb8af22f3419780a10e72424431586610d0215b48cc91070ea505ee28080b30842109426f83bf09aa496c44b807d121610142b386f30b321a4c3e786fb037605ec8de8f6483770c5c14382fb046505ee11a80a10e7227ac3308681025a4a4c0dd810502f50bee39c82fb0d02086c28f90a8854318b412ac0e1207501ae035842d00e604d412a41dd854240f411081dc88f3202c15084790936463a0b3c87f254a398a002c00502cd1c6e002874a8aa300142a8470d800a35fa1cec005073909be002826e897f001425f470b800a2422384c005240d092e002824a8dff001496040ff800a03fa142c005050909f6002827c8df3001438d4067800a019a034c00500d11bce002908c84930014124446d800a11b2304c0050c11091e002824687fb00141fe46f1800a44e22dfc0050b7d1b8600288468daf00147d1408d800a0232369c00525711afe002925888cb00142324087800a021a356c0050f610ffe00283fe8d5700148f94103800a040a07bc00501ed0b8600282e0822f001408b42ed800a0bb234fc005230503f600280fc8d07001489b4669800a439a325c005155d18ce0028d088b2f00142cb462f800a18ca035c06b01c218b609a807c8c4f167499d46218cc6028224dc00508be40f440582a1060a0c1c41c849b08f118764a587d11319185e7e291448bd34c942b888da8bc321d435245c58b3a16a44bb43879fea0e1a2dec5890b1e17fa220c8b1250d02e65038a35145228844ed85a901710f2e2208a3286f7161414d83a303420f2c1bd45bb877e4ad22c9cfd50c1618448d345758d724ce42ba895b0b2318e43fa4575924626344b7898b12fa3ea428286370b9a1f6c2ba874688bb25744a2845d126108b62d9822c871f42047fa422d93d620146e1409f940e27444f889fd045a27fa040c005226a020404f8607071e0a3a260c00502ae1304484458b912a4a9a2c2c5851966061c0c28c9e8b0b364c6f3417b834205ea2bdcbd5228915e61988bcc8aef0efc9674561a28a1f14776855f90ea3daa2a9c5c10a8f4dac4ad45319cca39ac0878dfe834f069c451400f939e277c40889e3001e279a287d1450f8a3bb49c3450d92321f1477685c105de3da2285c9d513fe205c50b800f14451426276904a85df196c4f24215800a19b417741bb842a06ea261cf6f201d128e483913504a5115e27684eb15e51106503841514290e1e8a28976837318e497c408b800a040c766816f011602146d181b886673e2c4af432d9dfe1aec777430f925a091448f42e989da13ac4bf4253870e31aa11fc005099e42d2116c2c91e3d081e3128c0e83ef0d8427141b98a6a06e20f5c925125224843fb892e83bb0cb481e41d783ba075a077c3d301dd076e2ef822c8383177c0f541b18596130a0c1c3e70b890516242823e801f1374007410f806a081a07cc623088103be06987e4800305dc000401581e2060c07c401181da0ecc4194005a32e00440028bd1009e012c07781c0800b00540028bdb17b9005600a84f5232e004419986270c4219e400a882b0abd00160029197002313cc00a4005a0ae005400286270c421d8c33e4005a0ae189c310867d002a004407486270c42056c3fd81b10f260ba40024011a0ae1884313867d028a0054077850b0a1e00446ef8a7903b60b5417482e7231a043a0edc0150363056c8ce401597c6465c00a84f10362189c310867b03b600541db86270c421334140825303ee2f145f98bf9175e2eac1cc83d12315076e5f681b1802a13c400a86770b1616142ff81db02be03bc0fb835f0c4e1424285850d0c4212f426586af26ce0c3c0d88bf908ae2f9c14081cd1742260222bc99b09ce26120edc1f706be189c31685090c42086417381da802b0054199c6210c4e19f200ac5010666055c00a43338c5a07dc1af86830a0203bc0fb86270a12161428586210cf23f9400a86f320c2054480f91b71f922eec4b8899706c2262a00ac41301de189c28485850a16188433c8fe50a921bcc1109061203e10ac4208fc9002a201c5e888010ff21fcc32e8bb906ee0eec22b41c1977620020a2c1f707320e6c5f8400583ee2fdc1cd80ef03ee2fdc5f98bb7000a2eaa087c1f706be2fdc8d88bf317b22edc0a280d90ac2043a073c0e7239a14c2077c0ef0382131c47d41c181de189c31081c10f0a156433c87d30cf907060e080ef0c4e142428586210cf219f47f2822102ae418442084df0ab107062bc850081df164431684d309c2128c2bb84f31752189c2c586af036212f4278830f0b0a151c05988d90c9603bc2ff81c10aa62f9a077c4cb099a19dc07782b9233503be27884f30b16164c31785090b0a142c39293b10ada40ec3a980ef066515de2bb84f50af31884313867d0cf215e45e885e31bbe00422bcc6210c4e19f433c80b30abf056c2c585850abe3cca2bbc5010946151c31681f706be1a0c31385090b0a142c31086790cfa3f94379822120c2407c21592471f9200545dd84e10c4e188433c867d044215dc39c8fdf11cd15de41383348947164431684d3094612f4313858b0d5e06c4278830f220a4e54942806d235e) (q (ReplayFast.packedGroup 6 0x2cc213885300ee181c45d895508ba256200ec039097a235c80884cd0996131c27885e70d161354040807f0572211479182b724c2011c00e861f0c5619bc8fe88c71bc6050c68888c11d9a1f040138d690816075c298401da4c21a2c176801d0cea09bc1408d110af23b344ef8d691ccd0076930868b154200744638d110f8215e473389de808f1a2c80885490ac615ac33886770cd6218c07f82ed0af206743c4804680ff00e427884cb099a4044040868b098e12f446b860726e219c433b866b22be03fc176807f25de040c267887303961d7a03fd3710c0e19dc2b584830d16027c940807f065e4e2c374816080ff3b3433b80b1261e01fc48140b19d9a19ac0588161899e19a2058c631059e20ec03f82e4813f1a2c0f8408186820cfc2ec8bbf108a181c2418853010202c2023c735013e011c83b89f8808f235404f9077124e283402389c882b32efc35f875d1df905262de8322825f105436287b50bdd04b6211850081cf471c4ae40d5853e21c201cc4e1007102e60d0817c807300e48088039017242ac3fe8501007202e409680e70cbe0564855912301aa13540cc8943025e05244ce4159874e458a0a4c99b085e25aa097c961053e392c6cb8e40825b140401c80b901ce0114333930125d5039e89183390ffe47fc7cd81651e4222cc469815121a2090205cc0b9020e00e205cc0b90a0200e483d833702b23bc407384291f5a3e6c44b838b062e01f4094892481cf140401c80b9066e496c855905b01aa0c5c47280e71256231471540e78a0200e4778934303b902e626f80b90a0200e492d84cf01ce041a094c22905860f02083c65f0d65039e808865f21564d0c356910f05da076206ac0ed136d02e67788039817200e44b140b981720464059850101aa137c1c081190c92198c8058f2d01ee19f4073838681ab02e408c80b30a0210842128620817300e44b180d50a02041c2f192d3074e04bc21580b90c4204a2083c1070a010356280803901aa137c20984d5025a05245028a1f1426289c2e683bb1126139c3ed87551b9e1f541f98a2d06e20ddc2a28a30829314240b18161237a496c44b825302920d020b0c30702c1058e92d910704a6421439341618a121a042479042825b00e44f68501084a108c210803901aa137c09691bd24b605ea096c0a10e72195c330868103760c2c13c812d208613ac049914914ed0526284925b0e4e0c5c251412f825e4d0c7e0412fa0fe04ba06ac039164901ae32e8bfa8073140401c806b01aa10a421586210ffa100a06ac06b0a0200e4214842b01aa0d04310851881ab140401c806b25a61344833868101aa17f43af40b98c42419c34085f70be602e206ac31706361a7c120406b81aa01ac0b084df007214042118429085613540a48169065e25944ab85cd12aa16a492d816302ce235443a907282cf412435c847106ce00ac60490bf05a1052621184130d0215242b1855d05f5035603584df0a0200e4211841309aa0354340917912ca21d40b3834112aa255c1dd85cd061e0ba4401814882cf259426a84d104aa059c99c807d124a248c49084e70b21059e2d786d7068624740a4c2e9120d035603584df0072140421185f70ac617cc97f855d0a9207aa05cc4d10e1a08ca035c0b302c2137c2808039084610a4215806b0d0245e405c80d502530cbc11940d581aa4b9c34091a924b61344150850b02921b5c35f84a707ae04a42fd917f090a0f920a4c65b06860934273825281ab1a048d4814905fe179c82486b9002e16bc32b92171c620d9c107802b1182496c12a8ecd0cfe1b5c11d822f06861a7c06a837b049a278c0b384e70866271a126ca090866270a05cc06b0d0246a48bc824d01720a84197903b17990a267be828905090a860a485e724b6134412a8bcd221e0cd4253870d0476467c2e985f50fda0e2c06a88c106f502e615080b8849b1a048d481490bce1ae400b835f242e0d9c10780b90056230492d82550cfe2f3411d824d221e03541bd406b8bee17cc429855d071601ac33686730dfe0c84268871a86430c84267870a80d717cc2b185f725fe4924035416189be00e42808423085210ac20984d50c921ce499e86810a92158c0b082fb88f2126c17d89992066265a24dc97d12da41dc4c04479932a26244d3897b0c720d841dd88a685f7224c3ed87d71f9e1aec3e48f4d134107ae26a89650aea0ba40f541618a0200e421584290e721a0442985f309be158c2fb92ff0c924cf4211838b014218a4059806b89a21c6c1ae88970a8615440b0403980d6137c01c850109aa0bec2f183a70cc610fc2e2841308f210b424d8391040e1a0433e86fd0a9218d434a87cd0f164cec4bb899120ee268a24dc5c512f626bc4ca89890bd24e042e187cd134e1e2c32285eb0a92402a23cc2fb25a610fc8b8812f0332100e0b4851885f7198c969864905be19f40328e6c807301ac26f85010bc64b4c1d386b705f64d0c01c838702323f021c3c2df03b10bee96985010bc60e9c21f842522e2188408c812f81f604ba16fc6630c9219f416f86f0854328bc50383611441077612a8fc100f9041e0ee842508f101ae26a806b020e258443a8bd5070d041e4b2806b816601ac08384df09aa14340f1417b9eca42140ec406b816614040bd806a820f02cc280841309aa0bec1508a071466285426f85a91fea) (ReplayFast.packedGroup 6 0xd4c032847f24764812032c449247a34947278cc90312003472483ed21d21ef2018d23d1a4a002471e800d1c9213cc7278e4b073e00c466480df032a485c720403181ba063c3d287dd0bca30bc91c400986be0194004930b09e624ea004c0651a4a04e40068e4900620264004913518a603440008e4d09e6393c14d8e4a80130034724809900620e6466480df08361d943b087430db60d8c00480ab0312393a04cc3e30fba33241f68e4e80f705dc869809880cb393c91e8449001a392401883990106332406f818907da208a018c3d10119003607584f709ea393c7258e4d027e12140188e3d08960e6c0328d2500f646fc006874907aa023690c8c528063393c27b8e4b090a13d472680a906a600c46928065074648647288c530a3a10040bb808d02ca06040c484a9199100c60418cc9015203ac0aa88a903f20d4c02783ad09ea13dc7258e4f247a03d495684492432314c01880c7028a0e8c728851d1f320ec4200808d005a20ec23281bd0a76165477383888153393c27b8e4b090a04fc27a8e4d01d639041ca80651a4a01ec91e8083089233248df84af07e200349d98772810712c491e407b8302490a032c485089a03c403286eb031205dc03d4025804a36d203cc3532461019622688f2804b01e49b780251a4a131c9524025833e13fc7278065004a38ca032c14126de0ecc03c80a9010607ec032889d1ade1b54085848b0dca3904381804f0352031439c406588fe1b546b780651c6502a671982d51c9e009603c80651ade1e9c692808303f60e4403a80a90f7a11fc242848b1c9639040af86770cea19bc907845b020647a4206893b0a52246c012802b05822632054c07900ca35bc69281410106393437687010a4e1f8403dccc9226a314a03cc0790176067c16a875f035621e488740798176067c3af8079210a0c5c79c905a80f302ec0cf875f062e388c0a3808303f6066c0cc8cc91ade393c06485270e021c0c37686e50216349403c907b0526049c27e83e307e211fc47d84c50716390203cc6db1c9e0cfc132807b0d8e02a46298e4900f243c2041ce4d033e05cc0ba8e2b18a6020c07a82b90f3a090215cce2b033e05cc04182b91ade0dac12042b9833e05cc7158083023a02ec18b8487008907ee0fd8d6f030a393a0fdc1811c9e061c6648e3301f64194042819f03f605ba150d0a5226a1b4214dc48517d10a463068ca0851f176442088450c090a0621591ae84b316bc827412d897a04b48058259031a0f9a12cc4bd0cc604b48058623094a07c20a8c4bd0cc604b48058623094a09640a8825100723b9a0a8c259097a198c096900b0c461294340821d25a60544420850084b304b412c82510c0e13d47734259825a402c32484bd04b104b625e9257025a4b4c14780fb0501062e5b58b67140a2d4c54e8659031507de50a81f7145d0a3e25e84b50ad215ac2ae87e909fa20fc8014281a12600e2096d2570ad215ac2ae84bd10be04b42808f2d108109e62718d4b08a23b1a12cc8a10d0108fe97287de846712f49b04229889a12ba100c4bd001507c601c84fc83df1bf4322852923224b341708a9a81fb03f409b41eb87ee373c9c641dd897a0b7a0ebc59f201d072e1528a4483770c9c8ed41a7807213ea0ceceff0d76166c186417b8cc6191c21b862e82cf03341f5837882cb04fc07887bd089a1bba0b1c483051d05861db8acd2401052624e84090bba4d9a0a1c48b141504162338910801f011c0b48039097a003c00584c7213a050c0a4909d001612ac26a859d13de2594588843108b201f4082913502f5052684e800b0292050e4ac814313c5052626a8639264a1f1477685c10016027c84e895b13ca050e03e913523fa05ea07fc5c1013f196c7b440818cd2071a03fc4a31aba33e40c38171193244d4610400f808e003c0b481e2808f003c01c84bd09aa01fc83d80810166011a040c00f007201fc0f184bd098e41ec84e84d501020d0427880ff13de027c58840ff8a1a02c67538dd1030a361204fd1fd094613a457e85dd04b2127203fc00f007212f426a807f0166011c0058960808f011c4b0407f820e00e425e909d00fe02061a08ea71ba236140c2891c80ff003c01c84bd03c60d0484e84cd099613c434584d51e2a02044f78b1100fe0ab48fe8ecd24be128c9b38409011713a457e408190ce15ea03fc00f00720d0425e81e309e23a9c4f78b1109d247f4766936715fa16ec20491d1034e19c4335808a808f15844b2400f801e406c3dc855d0cc200e427884bd099613348be86070b66146c422827b03de368c567401d8bae1c1a007c01d00721334265807f108a003c3c0816924bd003e0408039097a235c26684cb00fe0adc422801d098e13c401b8169213a1f048fe84d1099e011c007862b0cde052484e8143108a3c8c46b88c10f820adc930840b0bce1a2c42d82d5016214447b28e1b013e08042ab83a1072e3a5a058d09d0286235c460840b25c63d9470d809f0d6208041488fb90e560c0a04fc29b1a7a436c6c1400f8d161ab419a905f0cf62f3448e8645001d011e26385630ce219ac023408180721334265807f108a0074808913c80ff007401c84f10c0e19c433b866b00ef08fc3af4047a2be133c0b6823f06ba462441b401d8072133426584c7097a13c4345801d04ee21ac19883bf06560e240148ecd2202))) (q (q (ReplayFast.packedGroup 6 0x3560b680da8157035405542cd897a069a053c0a70b9613ac1bb87c907f20fec2a484130afe428430341b38b8206ca048c371242e02443dd40e18b1e1624070864a858713cc00742bb853e0022080c4df225613f415d83c2803300640804133803204ca0f8c01903e1069e00c81a6851f006414740478032011a116c019045900e600c8038801f0064007401180320042050c01901410b0600c8762829b00640a642b98032217a15bc019228d00fe00c803e855b00643fd42a180321ce214dc01910890a4e00c82b68517006415642638032213212dc0190fa508e600c883881f3006407c40b7803202da0fdc0192441079e00c86c28077006401d41b18032214a0c3c019036105d600c861a82e30064427416f80321b820b3c019070104b600c884081b7006441b409d803220ca030c0191fd5017e00c882c80bb0064131405b803208e2027c0191049013600c881c80970064407404980321dd2016c0190c05007e00c8f46803700b400cc049009e006c20480190096007c40a404b8036013c02481cc803f1fbc92b80b28037006c00c8812803701343f7805b00c205a40228615087e13c4781842c8033036c00d886d003201740b884f50f52013c02584a1117e1fbc00f80610ab20d9c47384d90515017600c80db03f5006600d804f0092459400c87ef00b6013c00d809d106a21b4024925d0096036c250804d003e018402e88fd120222fc29a87a911f215641b388e709b2017c2c282db02ce113c27091a111fd017e27a92fc80bb013c00d886d01b61fbc02584eb11a21ea447a84d900ba13d46098ec50916364202ec0db009e0124025858513e6120424281871939006e06d804d00ba016c00d801900c20274216805f02de13ec09684df0229017e030804d00b610b4027804b01b612840c0805f02ea199432f85011e66110a0bac18103cd05be02e805b2455036e0c0805d00b606bc02680db1192006402d809d00ba006c92b8ae500162344275812d098e045206dc0190fde016c04e81810092012c0ba80db10da3bec278855905b5036e0c081750032016c04e804d00c210b43f781810096012492b801b003205bc185804d098e156406d812d11b2024c100841511c5079e46c88e309d22402026c05b009a1fbc02e8151016606ba0cac46d1bc50136026804f009240aa026c04f0bc601348e681710fde02cc40a88190fde013c3dc881b1df60ddc2ac82cc809b01343f79257016623620b8c049009601f2096c7ef003600640c0816f0092012c448858b0e4e05c418b8dcc809b1fbc026807f825a02ca026d01100921fbc3c088e300ba017c02d80611042006c00c816f03ce234426e809d0096065466b84df0ab21e3c18d804d10d2029c129807f030a32b20cac05d00be016c03090111042006c00c816f0092012c0ca41e783ce006c00c816f03ce1fbc096804483cf0a8c027804903ce40ac470805b0fde01740d7804f0092012c05984a109ee07320f3c2a3009205a440f878111c2079c15184ed09d2245c7d688fe83cf0a8c3f781a100b600640248cb7014e02744668865186a079c04a884884af297c26942478b82096a0fdc04f009607ae76d8d971d95079e11582b10bb2414a0e2c7db1125058e2ec8162809b013402485d9052906ce35087ad1ef5066e66083eb1c3d065618b8bcc82eb017402d81ae82e7449484a8475093e19448bb41018202243c0b74167995e061c0c28c9a82cb331c1f58e4682bf0a6449e4145853e250a017cdef068e1844017873e8267192441d862e824f152c60141178706151207dcc69071103ce27685cd014e07aa06fc8d7224e19e206bc3bf0f02175c123901e81a312841f38437265e3e7205dc46f024102ae15e8008815312e4005409987da334a012c0f3004a04ca046c61f08e501ee1d584110a7a079a032c1b3243d009624c8495022d00260328025001200346b74065801235bc0328e4b09e613c46da8e4f1c9207ec04c808d015233241f6807b092e39041c981670efe13ba054c1970541023604c80651c9613cc6da80091ade4754692814109e2392406b81fb1c9e06a4380874d011a12dc25d84971c820fa49099237069e38f204cc47f011b0194725807b8012231c6b74065801235bc02584ab0072003607d818d2125002608e80091b6a00940fd800d1c9213c47278e4b090a019401c80490c2a206402287c71c5501960048025001a39242788e4b1c9e121401c8615100100360068009082600948fe8500801b00246da80d7027607ec692800d0da200c60d487010dda474a006cd25001a392c89a80091c9e36d406b813b03f633241f6803103520a4c380403180120094727803109163904027847f1b6a104c0fd811d1c5601943e3800f250a095c1928dd713b204242638a1e80cb01147668149240900c60048e4f1b6a07ec3de86f70e7644d466483ed09dd0036004841309561402004c00d1c9200c40328cc901323934004807b1a49002604c80091c7a00340e284f880f704e4078807b011902660328cc90062002471e800d1c9213cc7ad8e4f1c9634940c48485073e23ca032c00d0f4a1f742dd84b10012485c71e4031801238f40068449247a34940188e4d089a392c1d780650f4a1f742f2923880cb112491e8d251c9e00347248cc901be220472080091c7a112491e8d25006239342268e4b001a) (ReplayFast.packedGroup 6 0x60a023c04701be02fc4ab8097132601a43ed878b0122262c2738173018102462cf85c30fb61e2c2f882970c4e15243eb86bb1b9e1a1c1dd8663087e12f42f18371242e0fd40f780a3131a3d3430c911309aa09a44c7817103b6250a023c0df12b2255c0ba811701be02fc079819d008e26a40298069127e1f6c2db8fcf0122178a023c175008e42ea0cec59f033a135c31c93810d1a26820cec9a513523d8403440f382ea045c331891d017e255c04b84ed077603cc4a185df068a1f340c1d0bb12c5039e05f80e682eb02fc03380df01cf025c0738956822f045c48e417381be255c1dd85c3012e05d208bc95700ce05cc06f80bf0776025c07380f31286060c08b899c8307025c4ab80bf00ce037c07383bb0b860c340bac7db0fae373c3c586bb07e6189c85d83710a922fd45f740e78b86167c4d889950c724e0485d80e709ae492c4d387cd0a9225043aa9327110d05ce27684e9133d037e03380df12c904be26388b881bf04bc26384df01bd04be05f8957012e05cc097899d11264c5c3ed89a90f1619841a285df0181045e1dd8893262e03cc3ed8117135105ce4ab84e712b504be04b8957025e195c7db87db0f16189c3308957012e05cc98b895e82e715244cc854b016e014c18d8996825f256c263864711261f6c3c58627024f152433c411797fe250a06fc4390cc63b9c0ba817281570b8c3194067815602a4033895681834d944a140678c8e197c0bf8deb04b600e4110901720f642ac06084f500ce073440580de81cf167c26190ba815702fc08b90171286416c2c180e709ea080432f809712ae1354055907b0776060c4d4829f025e049c4d2412f8b86167c32285230cf219f434185490092348c09784511c85060e05f8117202e250c04b895709aa1e1c055c993202e250c3f1842f015618ec31b861d12d104ae27c84fd2686442208bc20120b642ac2c684f909fa134c07586cd2491042e0298936817f13849a680bf0d32025c73f80ff89e20bea05fc5870bce03fc05f84f701d610b41da88b509a502fe07f85e71f2616d42dc858312ae0eec04b859f09fa12f426384cb017e08c497381171282042c2738938822f255c02982a5134e26541b08e3b198a0fc493b83851c69042e2e1894100d21f6c6e7878b07e64cec1b88549245e07d207fc5b90b6a13fc86f84f9098e4b8c43e40e7840200e204fd0171285025e04b8415013e104c2cf90bb12fa1a4c26a84c709f1025e20a87cd01ce104c04b89890016027c0d3878b202e179c4a1829f22ae00242a4911900921a02073c415012e12f44c4841321da00340d340b7808e445a04bc097013f10544c38f93131210544c3864300a6470c49a4097882a011c85d897d00d21f6c3eb90051dfe445c4a48053126a10e426f84c711720d7c04b8eef12cd025e3e886ad1302198431b913f1305011e3e286bb1dda011a034c0471dfe014c49880e712a601a44a1819d0f7e258c950894480d317047b488750666070405b85c11ed221d419980470d763d3c48e92d3097a04ac0b38309128a14ac88b8962808f039c04b8047123a3d3c4ab40478b82157c04b80690f5e1d6419989570bc625541b8837d0b3e3e949b283bb07ea403c14b8943014615240ed81c1092605c415c804712c5025e04b855e80d31704034809f12b501a604b806912ad039e2e08169123a3d3c9b5895b016f255c04bd07f066501a620a895480a7025c4ad80b700d2014a05bc0ff0fae3bfc05b4069812e1704034873d1dda151a034c2a5012e039c034899d0696067c2e088750aa606e43ed898b0f16131c7b38413034d01a6073806912c617049b587d70d761f6c7e787190b420a9432d84eb048e0e8488b902106960d1c42c81a3034a0834181872b0e9e0ca47dc40e7a08e060404b80690a920a9411d85c10bce1a8c1a58347033e0bfc7f980090d0218ac32b84c7213a3da43ed9005021625144aa80e712b1042e263818103760d0434788fb0881025e15280690a92025c2a58f8b0fbe1b042e087db0f163d9c209810b09262694322823305fe0d340cf82cc8217025c7c587df0d8201a42a485a1054a3e341a3863505fe08ca04bc09700d2152415285c1022e042c0c1834b068e067c17f82cd0466104c31a924a8307170439f873d0d763bb47c19078822f01a42a484928217261c86489a8812f025c48e8f4f0fae3bfc05b86bb00d2152424989630ede43ac4a289590596182205bc7b712a5025e0b48953078e2552034c5a1054a17b40d987ad1dda01a47a7891d02d2254a034c0970b420a942f687ad1dda1ebc35d85e7062a3e2c305865b20f2256c25e896312be255c08b852b038202dc0348182812f168415285ed02161eb4776894325f63bd40f0871f0b82088c13890c50d0e184c2b983ef012e0cca085c7ad1dda250c43a92fa812f3e1c4ab405382d22472003c043040a0b64290810b00a61b9c00380968673013401c804e8643111c00d431b9272428c4a6430f807203b4281418782da061a186c5c10bc105ce21b80d1231e05ca17dc4f500710ba6158822b26250b9607e909d214a449216fc4ff24b6305a055c5e701550ab68c391c10071028623b846108e901ce0508073055904de04a8c0c826304c484e8137026a1f9c23b8475005201cc84c42d195024db2167c4b7086e1ea426f80d1214a05ca06dc33d2155)) (q (ReplayFast.packedGroup 6 0x274152813700124a14771928f220e344a057d2770c9237a42638439015e41d204ed27700e6020c01d83571bd202742638439117202be29f91ad16350276526836d26b22922039c64f064e00ec0398044810700ec324869b0b0e193c193808301333b9c02240838c921a6c2c380831dce2b92041c08306ae072c01d8aef0b82196c3a089de80770d5c04c803b1266014c041897a8077020c04e80990c9202fc34d85b10b060d5c16a8de9015e254415292771e0600241b6879b0c523b8c43e803b043d02be0298930813b02643d480be8133192434d85b112c1025e083834081071924562869a80f3250c0a2815e80e707743274071805a181a032c625152d01460ad805080c71924039402f853e00ba02ac28311b901460ae80708063081c312862b03ce19ea012d1b91649008e72d8d3f1d423a5474d8e9f029611441a891931d4d008627581ea802b101414280e107fd001e1db884a80070e440d74001800e00040648dc68003001c00a8cd3019a39fc02880011d0600946bd80031a6a03c409c8c071b96018c37b877b0452026200ad135000e319402880d31cfe00047418003004a35ec69a80f1180e05d2003c001004a301c0108007002a000474180251af6000c69a80f10e2e009401180831799008e0128dcb01ba1b347364021800e00540008e83004a35ec0018d35027200cc021877900023a0c0128d7b000634d409c811725ea12bc0108772802b000474180251af6000c69a80f1027201541cf839b0746039c73f8e731d160abc1608e55024a1bd43969111205a0c0a003c0011d0600946bd80031a6a04e400a80651cf60e5404b80011d06019473d80031a6a00946bd81390e0a1d940118dc703522f3473685150012001c033402380023a0c0018d35002a00c42268e850046104c0008e8300ca39ec1ca80f30836107c02384090b761e92032c00100060054018888325e900c60128d7b000634d40788139021a1b8c010c6ed067500560008025180d00060128d7b000634d409c80011b8e0324010803100ca005473d40658002000c74482af1cfe07646e380c9004a35ec69a888102e50056001800103b200541d48065049e039404e81831c05019600a800903fa082c1018e191d1601947014015804200046e380c9004a35ec0018d35027200cc021807919a6005415781d91cfe030474486c907da1b7c7ee80af053e4e54715401580f2334c01080011b8e03240128d7b000634d407881390066010c00a81a92452112438080c10dda39fc3de84f11d123a142458fa71cf6485c7394079804200046e380c9004a35ec0018d3501e204e405d80c11cfe13c41578e891d0a06a47d387011ce61bb43de847f091601e473d40c1804200046e380c9004a35ec0018d3502720e4c1cc8e7b1ce60d4c0188001000647bc0db40bb804200046e380c9004a35ec0018d35027200cc0218083245100860008020800f07f41018e191116380a000c0251af6000c69a81390066010c0ae84f709e639fc74280bb1b96037473687a5226a1f7428a828718ca144c1f180091c32034c1e9800103fa1d9c7398393074239ec7458fd71f323954701880d000d02ee27980030a5a02ec2798e851d1213dc73f818f19a61b7490c8c6481772474279815d00063ca428940838006033a010cdc7004a35ec0c28e888007020c09180211cfe48f4001802509ee0bec8f18c071d0a02ec0c88e6c8177247451384dd15c9020e09180250106372a04cc4f51d090086010841309f2048c90c8c651d120084742923d004a35ec2358e73073203bc0418cd2804300946bd812301ea44c4741813f247a11bc739844901063a246038cd3243202ec6324003824600946bd847f000639cc0108e83027e4ab491e864908923e7490c8c6509ea39fc0698083080e026474440bb818e0fb4203402389ea39fa010c4b7247a048a001c1230182009425083a506a6048c0018c6501c602ec27c869d21e2437c879836901a2008c01085b702de0ff2001c0250942220c0918155004a128409d80eb115207e4741847f1af64ab491e80831f3e334c6e580c70006074c1d1914b05823a2a09dc1231eb613e2091c1f1024612dc47d41239d1207c46e388fb024611a427f846b1ce600946bd818524ee48c49028cd307c60bdc7428c6511de493a091c1f108d211ac7398dc701923a240128d7b1cf6122c17b8e85004a35ec6e381850276319447787e107aa048a012c1a3004a231a067d13503b10096067800d004a3d0c28040cf833239b2012c00d03e200346e380c9096e3d0c0068153028211fc01280ce8283441c157402582a600346e38147028239540128d34819f0604067800d1b8e3a240d487010efa13ba067ce89032e068c24b819d1cf60fc4067419d833a065c1f18e89092e39ec1f8825519a5065e00681f1213a00341f18e89032e334c1f683f11cfe39ec1d3838503e213c493b419d801a0f8c7448e7f0a020fa40ce40cf832e334a064c0cf019205cc63241a3801a07c20cecf911cf5045e72a8205022e380a0c1c2051ca905d669a84f51d0a144c8ef4173a26a334a08bce5503fe08241068e191c5609f474540f387c60fac3ee8cd281cf0e541cd8e7b06a639ca06fc21700950306235923c812f1ddc25940918422012a033c1390066010c1ca890c808f019c06f80e700d21f5c35d8047017e) (ReplayFast.packedGroup 6 0x5841c440318022033c0a8898b202226544c787f712f9004626a80ed002200c4043856b005a13fa043c01101da132c26684d5010e181c12893a3085600b4038817109a60c7c10c8652810f135400880ed00624cac80884cb099a054414d80910bf617d404388d302d20cfa048c0ed09aa004401884fe80ef3c8c1358acf0f7100c626584cd09aa13dc0d681b10c0e16f40b880df0122012401881bc80e3094412b401181da01c406884cb099a0a4c94784d51062112407880d302a2004406486710cd615ac431870901ee1e240e8807681931354418844901e21334947801109960a6c0a8806514be3c0c3e080c9005a085c17a909d220e01da064d28f09aa13fa03bc94f25521b62008c4d5002213fa038c0ed019201dc066875f235619dc03840cd81da133403b80c30192404406686070cee03ba03bc0c909aa20c40a88b610892404407880ed00ee03cc27590432022132c26686770c0e09449d1842b005a134c18f821924ee3a9c31881bd01aa0d0203bd01109aa20c406384db09b21d7c5b5867709d601da064c44909aa20c480880f102a22d8406980ed25c6132c26684ab09ee48d40d791070c0e22ac24181fb01ba152433b866b09a60ef431880d1032a4c3c4a791610226136c064904d0b59044e26a80f309d60c04714893281a3112426a8831202203c40a88b6101a2031c27580f2822311349a340ed89aa20c40a880ed0bb213e427e84b5085610a407c927709a60e140a787dd0f720434340856b091e41745b0806f221e04a2086c4f9085213f412d804904a103ce96589b081e30b4c48e40ed89aa03b427e40ef86860902076c0d3089203bc9738423085213544188151202203c4340855d0ad6449c41f82b9068603b45b040f181de10ac21480f909aa096c024825109a503be26a84f881db35f42258ea081cf181c2ff85b31abd038600b82190d72482416280ed085223dc34f82a1049206d2069c4490d72135493b8d6906ce0eb427c40d1819a031c00e84cd09fe2fac947801d202220c4263860726e215748af830112e625e4571897512f618f481240cd803a132c26684c7085604b406684cd0362094400e88310996134c8828a5f054208642568334819b20c41498011042e23ec29b40c7899a031c068928f0199034606380cd099a06bc06e801d24ee13dc303855d02a2486c2a484c71ad21ae484e88fb202220c4255832b0197032c16980cf0a120322067c4dd09b62b8a066c01d24ee054484e84c711f620c427f842304aa496c90282db05e6103c16983f1028621ea063c01d098e031c47d82df099a169c06184cb052616cc80e9011003a20c4263819f09ee486493b8d690199031e0638077099a007494784c711f60b7a063c01d099a131c33582ed018e4a3c16f40c7899a06c421584c70cd60544338856322be15740639011003a20c426588ab09a613fc318819f243203741ad80cd86022b8c986818a818f007426584cd053601dc0d8856b051e10ac41884ff01ba24148ca4077803a13342638607220e01da061c5d9233e0a040d84077885613dc44d401d89c213cc00784f109aa132c26684c70956054403b80c3132626744bc801d08620a4c06340c3818601dc279800f09e2135426584cd098e12ac0a88993133a25e421884e7018e261c14d829304ee1fc44a1893f134a028c2e7863d06c23ddc22a87690e41030e03b84f3001e40444d8407789e6003c80884f1099613340a880b300ee0a4c06180cd209a28d45ce84e91705033614d925f0fe101de2638151016613cc007901109e2132c25593710c0e152433886770cd615740649043001e0544826832b071201dc76640c996d62e445ce886f1749030e26384cd09e213cc00784d5099612ac0a880c3003b40444d88993133a24fc4bc865b0862031c14d89430f86173c86a81e10fb61f6480d87231fa626a47bb8311014600744c340c7a6e2181c3ad89a48187131c266910709e64a14393890504a5030600784fe817f0cbc00040bb874e15a430340b992f2011c4d640af95c6020e43c92850106067c05782c680e7193401d84bf00e60eb404640af8076461c9b78082813b00ec8c38502810700ec9428083255a00040d582a8810700ec04187a70ee246f432691e101861a6c18b85b10a49020e9428d131bda020c0578831011e02548ed8319062e02746f4803b023231a41b7923503be293432186bd0ada1984317887d01d613dc07c40af8076072204ec03b255a04646f4809998d2131c21d40838e2637b2039c03b0226046c014843d0a7d00ee01d86490d3616c432783270132020c03989fb03420d5c52d8b2d012a37a45a49277015e0db45a0836109b2375486f8c708133020c01d86490d3616c42c3864f064e0d5c04e80bb013202e205dcf9314f902e604e80830076192434d85b1158a02bc5b48b8f1466136405c409d810600ec324869b0b62161c327832706ae02745318ee7008a2b9438a8a02813b192434d85871dce020c01d86490d3616c4327832706ae37a4022809d149a49dc057836d26b229ba04ec64f064e00ec02280830c921a6c2d88de9015e02ec5158505044a00ec04a864f064e011404186490d3616c42cc858306ae37a405d8a251802027205dc1a10e2a05f426c8b84813b287450884d906c204443cd8c70810701cc041803b0c921a6c2d88357015e)))) (q (q (ReplayFast.packedGroup 6 0x257202bc151161213ac57382a3162e015c0c085b300ce035c57a40678b662b9c4ae84dd02a22c242d481811126019c3eb808f1dfe1aec8538ab700da2a1c2ec86bf177e0ac4174875d0e6e4074793406d83024af41168ad680cf0eec2d988930fb61d543918dcf1f9e0f742098bbf22fa2a1c0538b1280af257426e85a91612293404a805715ea224c1dd87db0fae1d5435d83df21760d7c58084df025d015e13a8c86809f13745734033827200ca01cc0391dcd012619880008067010c01981e4807f429484a40078b2a161c147829b00da094405e8007119d00de2d785d90ac609dc0709209012217fa011c0130d01008608c81af18d248d40308049004205fc7c9811b004613cc03390aa804705e43408645202241ec9d74021a55a0004024802102324a3c6349235035e018401180370a660cd406e910f03d100de321867d0d02198427086431fc237a49d7402380920084011800d207d008e08c804f09c2012401084d5035e03ac06e8c69246a0184947802313de046401b832f06160cd401f808b162100fe7a285770126185c5474037973a00dc51a402382321a0407580dd00464134204857700f6443c01f805680471a0407580dd0232008c204857700f6443c244805700e313ac5424023865e0cd4117811908c61a0406e802304ba443c0f483d908ae015e24489be80470cbc19a822f061603ac06e811918d216cc2db809306de4ebc8878057004601ec2448a8505a226fa027c021023206bc07584f8804304640d780eb01ba31a491a8061251e13cc263811b0042013c033d10f0a25013e27985130042046425e909d098e13cc634832f066a031c753830b095649dc1b3814901aa024c1c283cd0a9219c409e80ca8043131c279841904c2433401040498232000a020c15b08b500fe587803789d62c92014d1ed0cf900860418ae30076470400f815d0051007e010801e806321f44a389731266070c8e09235251e077c70a8e0d1c2e114c68c4029a1be21f401d8de9023248d494781af03be002406e8029021235546a68d431832346464a823d07da072c20e402994860a640e58a7f158616c47da402182224bf200fced91a9e05dc86f8c80802707c4009801f01ba1e0200fc5d70846056c0d881af159a3e84073401383e2007c009815b0362008427a8607009200c40d7807f02a20bfc0cf895b09ce196c3ee8191043a0a5c2de80750c924cf474c838d005607cc01480c3128608fc86a403182b606bc03f8956804307c4808815b002606bc03f8964802707c400f80e9035a03740388021002624740a881f109ea404430388ab26e215748938163006219cc33680fd039a05440f58a0a806313849aa915f0062196482681cd049900c651081f7140d004e01081f101d2037400f84f500e2058c3038673035a054433680fd0aba00dc893854926e222ac0629011002600fc02084e909da13849aa80311739010602085491d8e0a446a5813f009e01dc043816500ce07f40cd40879c7e3afc70e81fd073e1de203bc5c90f923d7c3ec936a809f137c763915f04f20f845c38aa90d960ddc14e8e3e807f07c4074801f09ea181c2a493711156404402784e126aa00fc5c1404f83e2007c27a80e90c0e15249b888ab02a2013c27584e126aa2b945b98b7920ee2db2027c0210cb207c407480dd003e13d403881630c0e19cc0d681510cda03f42ae91270a924dc424180e303d62b944bf8a9f16e62eb435485a514ce1f6c2d9825f262640140df82e70a2e18fc564402183e203a406e801f09ea01c40b186070ce606b40a8866d01fa15748939011009e01dc5c0802116e901de03b8aad19ca2e6a03bc34309da3a62038c1f1003e13d407486070aba03740ad919d0fda01bc51e404f839a283a01fcb7107b62d52018cae506922e1a00fc01f085613e2014c0491abe022414a401f83e2056c0d888b5021a134a009c1570026069c2158429025a086401c8017054200fc8d4401382ae054400f8121235208547a5811517620c148aa82eb267a00a4096801306da181c56680491abe4a3c1dc8f1d0719004e06191ab002604b4073401f8062191c00f90b90872130200fc66d0c0e10ac21480ff003d00c60ab821d01d204b40d88acd26a9004626a8011098e13e402780310022131c26a842b085217f415b88b5212d013e0188011098e191c26a8071009e158c33680a101560e72027c0310022131c26a804f0c0d01c60188011098e1354281804f885610a400fc03f0c8e16bc82491dd003e449201fc2a10c8e02840ab86ab007e026c04640318022404c9ba8563098e1354046927722b5004600884d515c600c480d87b90aba485c0278681099a132c03888bd0856021a027c4d50062406c0a880a3017645f42d9827b0f02013c07482b500ee140a027c0bb2036084c330804d009e018c45040bb8f72406c0a8842908460e1413983590d3d028e01884d50aba1ee40a886070176108c46f40318062004426a883116090246214848f05361334340408781ca21f2018c4d500222b8c0439011019e05444c7899513162fbc4be803107761524048841321f102460088ae307764044067899502a2262c27385c70cba141c2d4868509aa181c2de8f890d4a07843ed8dcf0f420fec051826d1286176415982b5052a0134027868103221802043c1510846175c19584b524ee) (q (ReplayFast.packedGroup 6 0x3d341af89b913aa4244511408f95ca27849aa83c509be10e420a86271f4a152414b808f26ca271a047c91d13c22b9420a859d0136275432484dd07761a4c73e87cd0eaa49441ee8f1706be023c4dc82f108f5026e4f08415123a13742c685950b0e0eec2ce82d5222e39f43e6875524a20f7478b835f011e26e444c870f05fa038479d406b801a02ca034c61f09be1ea42638011267e41d429c813111d9018e06d804b811642aa01fc00d006305a4016402f807e202a016c045002f031c00b8965005a197c03f864912a62584100867d05fe00bc04f4017802e00c44a280b712c1005e02585cd12a6005c00883128063258402583e300d21f5c35d8435006201a43eb86bb2042012c1f18047009225cc0ea9091214625d429c85490fee117c4ad405d8b9e03c412287c50c161a42025c95300ba012c4b08069065a1f5a02ec9651de2255a025c953002e004401686570cc2259412285c712bd00b632f801782a2256c00889530d12005c016805d017a028402585050b4a251404d82c90c7e018c77880af0cb601ac26384f325c639bc062406b8a0a02f4009868126e6152436780c480c702f405f83bb00d50176016801702a2256c4a9806312e6012c4a2847d2022269a025c64900960172031c0c9002e4ce4016815112b600447a687cd1f9e018c4a286490096017433e867b12da13dc2a4855d01864044075404b802619dc18284cb09ee012c30340638022254c7a687c51e321f348028017267205444ad847d04ce45444a180632022250202ed375002e3c2433e867b09e613dc2b5805d10f903262118ef1002e4ce44b280c392a619040248bbf128500b60168423034e13342d38048805b005c0a8895b002200b44b980bd12da168c31b86950f8a3bb47d8889312f500b600b815112b6254c01680bf0776028428285a500d703cc4a1806b202202ba035c3bb0b9a139c44987db255e03245df919f082615242ae806b018503ce34482270ba240443d081c5015d005e3228016805b00444a985a9005a03cc4a1864120222622079c5d904c626047a687cd200a0124031c0ed24f2467a016c5a90022254c00080490d26026c3e282a7128617645df80ed233e0a0410d802d00c5005e35c80170ac641241d790b90cf6096483e82e081e3089c2e786a6812b025405140ef80760002076c5d90b662efc37c82e881d71f244d540e781d244a2072c4c72479038e26786ac804b0c84099401f803e009205cc01f0171038600f910e81bf007c19840d3803e2c3a068c01f144d033600f89ca8197007c4f640c9803e24fa063c01f12c5031600f89928187007c4d440bf803e261a05ec01f12f102ee00f8a34815f007c4d840ab803e2bea054c01f1461029e00f8ab8814b007c50240a3803e2bb2050c01f1349027600f8b048137007c197409988b6483c0de4091803e0b4a046c7a904aa131c27d408784ca0d0c7524083803e294c041893109ba2912041c083001a292a041c01f0106295423f808714a2294c04689b509d6143a043c01f0106295452980910132021c2b785c70b9a293c52384230d2a1f14776907f14963ea495f89b48133007c52986370c7229345248563098e008a048c08314aa28dc2e78087810e291c00f808314aa294c00687a91496292432d87831261021e043800d011b02cc4984087803e294c0418a55136a021c7a7408380920cdc0418f9b01170c5c00040878fae1aec3d98ff51489020e528808d146d012600f804880ff007c05f4073803e2c9200ac015051101b69ca878e8077007c19a40319322011c571401f9f260a8c041807f241a138401d801f006201b42709285058d00c600f920d09c200ec48e896100623c148ed84fd035642740584031808e022a00fd20d208e021c2708c69007647041b7801f0122437c039815d09ee00c2048c10b132101ce94890470076190c9a68ceb00e6160c0d5805122663d8c03c8c1080a3056c028401f807602bc010815d003d014641e8050810f138401d84c7248219343d483c3010e1dc49a1809c81072594270808315dd01fe0b4807f06a9023615e82ba811725ec02989328113158c00e8022810f4ab404c407f89c200ea03dc325000101de2f384df01521ea4095400da5a600340c684bd03e1003600692d280eb011c4aa400d801a3d0c0f8407380760982036d18700da13e427e815500e64702036c4e50559019e0f6801a80af37c486f8c86809f015c584804f02a22c5202bc05713ce11fc059895c80af013c58a805720222c62003c5d50f5204049aa86b5099213141e28317000e0cf2027c04f00ce2c642f38201202e41ec0f88a8700a20a7c9478008809f25740338b1900da2c5c0b4804f15ae011421792e1150d01b60338f931631002e00581f080cf01b42e0895d00ce2c5c297859315ae0b2c03a8639160205ec03b406d956e01b43eb86bb00ce445c58b406d92ba04644f385c100d901d603d80750f8901ee1e48ae680ef2c2432d85c11112223403b8b170a5e257405989e709d64db43ed87d90fae373c7e986bb0e3a2c043d4843915ea1ab48a0860f0cc22c4c1bb87f70a9e15342468491023e1b2c20b80a507f101de9508a4d12ba2c2432d80b32292279a03ac5c11dda01b44f385c11f163da4589865b161212f40b3811912b901b67a78f8b26d62bd4589907f1611019e57384e10106) (ReplayFast.packedGroup 6 0x46f4039804109d6047496980d2808334ec0708d3280430424053401f89ee05748998148802b02540614011803e005400f80210022030404185ab0086001c34987c50f9e3bb437d804103423ba45778fa915c90106021800712ca3ea44ad4021800e031c0d0804300e6007c0208015010e015c00ac0950456034404480bd017e00540598044803f010c003801f00e60084020c4eb001a034a010c043210d007e01085e50002007c0208049802e014c05b80611289010600380010086068400387a9001a225c84280cf01623a947538c6901fe13ac74f923915ca013474a403d80ba020a00fc00d008600844b2801f228a1f3c37d8007034200042f283bf0f52225c58390850f462bbc0588abb1dd21924041822b11d6165c0288041035d007e3d4801e8043010c003800d009201cc06380ab01a606847a7865b0fb645243aa878b0106008404e803d0146167c20a81d724a21f542a4835f00c500f604e80c709b2028a010c00d0c8e131c26f82e511d241d48318565007a05541a0807b0041012600680070092115c2ed850f0c1618dc31d804f00ea17042ce80070b2613748a4808315a21f4455940498086259457e80490f9a1e2c0258b07003e18e457781d701364d5c9c0854906be020c031c887009d012e0068b1112ca191c26384df05ca41d483191a311d901269a98aee806f49dc06a402f9e6a0dfc0334007819600dc003804b13de01240068063005e196c4ea4063819618ec17792f8805f1704003804b019616740248f6b20e61f5c31c86bb13a6451426384d5005e035a02cc26500f20aea024c049000f001c4ee4049809201643148f0313c2012c006891d019600dc06b80cf228a1f343e287551dda027c50380011ee20186192808280b3012448e80cb0d5a10e422380cf00c2020c01b82a500ba0164004809326fd012600680cb09be00040078049064a020c02e80368093001c06589f71d9a01244fa8ad125620db44fc88c320d63aec24290dd1b0d017615280c50011001e003830b00fd001e0038043a02e018a003c0070086036c04180cb13de00344f2865b25f2025402e809112390176065805d048a26fc2e6822b01b1001e06580db010601a44ef85a92146010c00389ef1f1a156c4f44069809e01a4003c0db0106040403b8063000e13240574069819649f44f74043819618e431d86370c22182c06d8083008627bc87b864100d2274c4eb89bd0b6e08ac369800d011e00da034c0cb01b6020c02189ef0c22182c87b857d1ebe190405080cb00d2003406b40a1819618e431b8a19001a27142db90a303aa285c11586d30a92028450d4043819618e402189e281b708ec185804881b31b4c4f040d78f52023a022d32d008901c62f3807080f3179c03c406980d2011201bc037008903460768044819b4cac02240c98bce4a8a028c5e700a1004600880448027004c02240238046011200ec01d0089001e00380448173179c05c40c58bce4a42061c0d7008903060a88044817f056402240bd977e0112002c005008902ee19580448167083c022406f80de0112057c5bf008902b63c080448153404402240a58aba011204bc5f9008902562d980448127179c771408985620112017c647005d01c6006807100962a3a038c071008a03344e3859d0cb6139c4f087a9138a250c26d8bd50d2d01e6073830f225101460ae805080c30c940c3404d879e0e3a021c65f00850116006803103c5010e42e86ae808302d42128da2807312f401c403da06e3a6a01ac06b002d00ce10d82368007000401a84cb000606b415c84f302ba0c7c10c823702e1000e0198035064a05740014035897a039433a84f3007a005c1828041006a0aa2020cbeb03f612ec059403380660104173800080670034019803501ca05740b492350f1a0c2201ac017008a025a019c03301d20874026403389ee00cc0528606806701e413280e509ee01847048d3f0012080c01a8e9f01b20bfc33a866f0cee09bc2c08ea91b0a0e8402181390066155c08782ab05ae0b72030c0e509e613dc0ae80b318d248d40248061061619dc1e6809280f30394279815d00f202cc634923500c20aa203ccd5f09e60024752801100f1021e04a8082806f02a42d98069123a054480880d713c200dc5728ae30f22281a01bc0a90b66035c4f0901100d22474008815126a61f1477680af145228840568a2f006e022404389cc815b41ac05684ab002502be0a8809e8153004404187b30f9a1f143e787551dda1bec0a8800100761924041891d202202a45728a070cb6090c4498f8b1382278450087810cc215740e080b5029902a6041891d002202a404180110182067c774406989be0b3c00884c70026008c1038633117215242b1806906be2ef451140a98826108c78b89e0814b19dc00940a18f922782047c9e1011e029405d80d10c8e131c20a8893262e1f6c054878b0cc2049c0eb409f9126279204dc59d03261b12047c08f140e24742f383cb13c2137c26e859d228a1f343aa925106be04ba047c08f13c2247422489df11261f5c35d87db0f16373c3aa84e70b3a105498b82bf1f4a075c26e837306ea082c9288f4d06ca1d142aa408f945227842f3808f2686247457284dd09be10e420a859d0d261f343aa925106be131c32a408f93c22b9420a859d123a137404787af0ea21aec9288f170ae2))) (q (q (ReplayFast.packedGroup 4 0x1334008807f002603fc002803680270efc0018039001219c433584cd002201fc0b48709000e13fc2678669063a02c2008c3bf001219c433581030f5223ec0018039002213fc26786ad006a4d8c76681488023002407f805f1e0618c43a94009800607c2002c4250472212c01940038026000c07f8421084a03e47814003800601fc00b806b1d9a009c1df800501ba0214489802518d247b2002c003001a005c0358ecd093a10242ee80fa800705a40068013246a31a400180bb002a008c0528f35000a03ba001c003001200440644003829e000c1528083000201ec07080211b09004e25e84f30025000e00184bd0586004e93b801e800748d4001922d040e004c77892491e0603fc01483431d4e01640384029801a31a491a800302da05ac1df85e50de616ec01780ef01164224125828c8027000c00a80ee80071ea491e800d059648d4634802b003e035400180130051000e06a87a9001a007c91e8c69246a0b2c1df802900820c1c8848003081247b4071402b8596192491a802b088a49dc31782c30cc207cc002807b0079010616586490f4a44cc38886f300a20be428f8680800b0efc06180ad00de008c04b80050f4900a632482f90cfa1a0401481cf0cc23d5c05d40218042031a001c00309f100863d4809d0f523bc40358021000e) (ReplayFast.packedGroup 3 0x1c03e8005118e069a002c89701fe05c451c84fc800700140048003003a0332002c00f000a0024265801101fe109478182a114bd00461df80030072002426692030062001c0028011020a2b2a008c003077e00e400484cd2406003c3d488fb09963bc40088169059600544588577016a0ce2008d203002e00b41a0801500da0a2c06f400f8012004c00e8003001e004426683bf007201fc0b48135000a132c778801900422b2a00cc07f02d2417c0328015046a15dc145827f00760c8a00ac0070686497c3474013800613fc008c07f02d205ac0b680050012133407f92771e06016c52f80190132006a002c0090996)) (q (ReplayFast.packedGroup 2 0x34000800b0151000601f8001000a000c12a81a7003a13fa000c001007e000c0028255034e021482290ff0012009c00b8ecd26c601fc01280f50cd6071a004c003001200fc18c8003000a09540d3904521fe003c26791fd0101003e001800504aa069c87f8055011a23ea004c047017201244bd4005807e) (ReplayFast.packedGroup 1 0x3f0002002c004800d029e000c3ee800706820012005c009007e041a004c001007e00340a780030fba001c04580059d4e336c0c48d848003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24765 : (runProg 6 (evenMask 217) (s24765,get4 s24765 0) p24765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h64 h77 h78 h91 h96 h102 h109 h111 h112 h124 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s24765 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4016 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),(R Z4997 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2009,Z6719,Z2009,Z2009⟩,⟨(R Z2907 u128 128),(R (R Z7528 u30 30) u111 111),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4325 u27 27) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1164,(R (R (R Z5210 u27 27) u91 91) u102 102),Z1164,Z1164⟩,⟨Z2194,(R (R Z6877 u64 64) u128 128),Z2194,Z2194⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7760 u30 30) u111 111),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4620,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u32 Z1405 32),(R (R Z5467 u27 27) u91 91),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),(R Z7050 u111 111),(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,Z3469⟩,⟨⟨Z705,(R Z4853 u78 78),Z705,Z705⟩,⟨Z1805,Z5746,Z1805,Z1805⟩,⟨(R u53 Z2736 53),(R (R Z7262 u31 31) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4118,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),Z5020,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u112 Z2061 112),(R Z6755 u31 31),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2932 121),(R (R Z7622 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R Z4365 u27 27) u91 91),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R u32 Z1193 32),Z5263,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2237 u111 111),(R Z6914 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3209 u125 125),(R (R (R Z7790 u31 31) u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4740 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u77 Z1490 77),(R (R Z5504 u27 27) u91 91),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2602,(R Z7109 u31 31),Z2602,Z2602⟩,Z3538⟩,⟨⟨(R u32 Z761 32),(R Z4889 u78 78),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u4 Z1837 4),Z5856,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2757 53),Z7405,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4170,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1098 u30 30),Z5072,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2123 121),Z6801,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2956 57),(R (R Z7672 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z332,(R Z4489 u102 102),Z332,Z332⟩,⟨(R Z1232 u96 96),(R Z5353 u102 102),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u124 Z2276 124),(R Z6968 u111 111),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3339,Z7821,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z557 4),(R Z4767 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5547,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2660,Z7148,Z2660,Z2660⟩,Z3619⟩,⟨⟨Z873,(R Z4925 u102 102),Z873,Z873⟩,⟨(R u117 Z1913 117),(R Z6310 u30 30),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2808 53),(R Z7448 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4238,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1127,(R Z5129 u102 102),Z1127,Z1127⟩,⟨Z2164,(R Z6844 u30 30),Z2164,Z2164⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7722 u64 64) u128 128),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z367 68),Z4548,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1316,(R (R (R Z5443 u27 27) u91 91) u102 102),Z1316,Z1316⟩,⟨(R u112 (R u109 Z2377 109) 112),(R Z7013 u111 111),(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨Z3386,(R (R (R Z7852 u64 64) u111 111) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z595,(R (R (R Z4809 u27 27) u78 78) u91 91),Z595,Z595⟩,⟨Z1729,(R Z5678 u102 102),Z1729,Z1729⟩,⟨(R u124 Z2701 124),Z7195,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3689⟩,⟨⟨Z917,(R (R Z4955 u27 27) u91 91),Z917,Z917⟩,⟨Z1950,(R (R (R Z6565 u30 30) u64 64) u128 128),Z1950,Z1950⟩,⟨(R u117 Z2846 117),(R Z7476 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4033 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),Z5002,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2025 u111 111),(R Z6728 u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2911 u128 128),(R (R (R Z7538 u31 31) u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4345 u27 27) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1175,(R (R Z5217 u27 27) u91 91),Z1175,Z1175⟩,⟨Z2200,(R (R Z6883 u64 64) u128 128),Z2200,Z2200⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z459,Z4692,Z459,Z459⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5475 u27 27) u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7073 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3489⟩,⟨⟨Z723,(R Z4858 u78 78),Z723,Z723⟩,⟨Z1815,Z5775,Z1815,Z1815⟩,⟨(R u117 Z2741 117),Z7274,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4129 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1043 53),Z5028,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u112 Z2073 112),Z6781,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2937 121),(R (R Z7649 u30 30) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z302,(R Z4374 u102 102),Z302,Z302⟩,⟨(R u32 Z1202 32),Z5276,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2241 u111 111),Z6935,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R (R Z7796 u31 31) u64 64) u128 128),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z523,(R Z4746 u78 78),Z523,Z523⟩,⟨Z1535,(R Z5522 u102 102),Z1535,Z1535⟩,⟨Z2610,Z7121,Z2610,Z2610⟩,Z3582⟩,⟨⟨(R Z780 u48 48),(R Z4896 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u68 Z1853 68),(R Z6018 u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),Z7421,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4184,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1103,(R (R Z5092 u27 27) u91 91),Z1103,Z1103⟩,⟨Z2136,(R Z6819 u30 30),Z2136,Z2136⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7677 u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4500 u102 102),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),Z5364,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2281 112),(R (R Z6981 u64 64) u128 128),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3353,(R (R Z7829 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z564 4),(R Z4788 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5573,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2666,(R (R Z7157 u64 64) u128 128),Z2666,Z2666⟩,Z3637⟩,⟨⟨Z891,Z4931,Z891,Z891⟩,⟨Z1929,Z6377,Z1929,Z1929⟩,⟨(R u53 Z2818 53),(R Z7455 u31 31),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4252,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1132,Z5144,Z1132,Z1132⟩,⟨Z2175,(R Z6852 u31 31),Z2175,Z2175⟩,⟨(R u121 Z3039 121),(R (R (R Z7738 u30 30) u31 31) u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4565,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1326,(R (R (R Z5449 u27 27) u91 91) u102 102),Z1326,Z1326⟩,⟨Z2419,(R (R Z7026 u64 64) u128 128),Z2419,Z2419⟩,Z3418⟩,⟨⟨(R u109 (R u77 Z641 77) 109),(R Z4816 u78 78),(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨(R Z1761 u102 102),(R Z5704 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u124 Z2709 124),Z7200,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3708⟩,⟨⟨Z947,(R (R Z4961 u27 27) u91 91),Z947,Z947⟩,⟨Z1982,(R (R Z6626 u64 64) u128 128),Z1982,Z1982⟩,⟨Z2878,(R (R Z7482 u64 64) u128 128),Z2878,Z2878⟩,(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4063 u27 27) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z5008,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2029 u111 111),(R Z6739 u31 31),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2918 57),Z7548,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z237,(R (R Z4350 u27 27) u91 91),Z237,Z237⟩,⟨Z1179,Z5225,Z1179,Z1179⟩,⟨Z2215,Z6897,Z2215,Z2215⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7772 u31 31),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z476,Z4714,Z476,Z476⟩,⟨(R (R (R Z1471 u13 13) u30 30) u31 31),(R (R Z5480 u27 27) u91 91),(R (R (R Z1471 u13 13) u30 30) u31 31),(R (R (R Z1471 u13 13) u30 30) u31 31)⟩,⟨Z2560,(R Z7079 u111 111),Z2560,Z2560⟩,Z3505⟩,⟨⟨(R u77 Z734 77),(R Z4864 u78 78),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u4 Z1822 4),Z5788,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2747 117),Z7283,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4142 u102 102),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),Z5049,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2086 57),Z6786,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2944 121),(R Z7656 u31 31),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z315,Z4406,Z315,Z315⟩,⟨Z1212,Z5309,Z1212,Z1212⟩,⟨(R Z2266 u60 60),Z6940,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7805 u111 111),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z541,(R (R (R Z4753 u27 27) u78 78) u91 91),Z541,Z541⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5531 u102 102),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2634,(R Z7133 u30 30),Z2634,Z2634⟩,Z3591⟩,⟨⟨(R u1 Z814 1),(R Z4903 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1860 68),(R Z6130 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2781 117),Z7428,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4194 u27 27) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1115,(R (R Z5098 u27 27) u91 91),Z1115,Z1115⟩,⟨Z2151,Z6825,Z2151,Z2151⟩,⟨(R u121 Z2980 121),(R (R Z7687 u64 64) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4512 u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5419 u27 27) u91 91) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 (R u77 Z2330 77) 109),(R (R Z6998 u30 30) u111 111),(R u109 (R u77 Z2330 77) 109),(R u109 (R u77 Z2330 77) 109)⟩,⟨Z3373,(R (R Z7839 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z580 68),(R Z4798 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1663 1),(R Z5659 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2678,(R Z7167 u111 111),Z2678,Z2678⟩,Z3672⟩,⟨⟨Z901,(R Z4940 u102 102),Z901,Z901⟩,⟨Z1937,(R (R Z6446 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u53 Z2822 53),(R (R (R Z7460 u31 31) u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4274,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1153 u31 31),Z5155,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2182,Z6859,Z2182,Z2182⟩,⟨(R u124 Z3092 124),(R (R Z7745 u30 30) u111 111),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u1 Z389 1),Z4576,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1331,(R (R Z5454 u27 27) u91 91),Z1331,Z1331⟩,⟨(R u112 Z2491 112),(R (R Z7036 u64 64) u128 128),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3425⟩,⟨⟨Z663,(R (R Z4840 u78 78) u102 102),Z663,Z663⟩,⟨Z1765,Z5716,Z1765,Z1765⟩,⟨(R u53 Z2722 53),(R Z7239 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3721⟩,⟨⟨Z966,(R Z4967 u102 102),Z966,Z966⟩,⟨Z1995,Z6654,Z1995,Z1995⟩,⟨(R Z2883 u64 64),(R (R (R Z7487 u64 64) u111 111) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4001 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4088,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),Z5015,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2042,(R (R Z6747 u64 64) u128 128),Z2042,Z2042⟩,⟨(R u57 Z2926 57),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z250,(R (R Z4356 u27 27) u91 91),Z250,Z250⟩,⟨(R u32 Z1184 32),(R Z5248 u102 102),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2225,(R Z6908 u31 31),Z2225,Z2225⟩,⟨Z3204,(R (R Z7779 u31 31) u111 111),Z3204,Z3204⟩⟩,⟨⟨(R Z491 u78 78),(R Z4734 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u77 Z1479 77),(R (R Z5498 u27 27) u91 91),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2583,(R (R Z7094 u64 64) u128 128),Z2583,Z2583⟩,Z3531⟩,⟨⟨(R u77 Z743 77),(R Z4871 u78 78),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u4 Z1831 4),Z5809,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2753,(R (R Z7292 u64 64) u128 128),Z2753,Z2753⟩,Z3793⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4153,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5061 u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6795,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2952 57),Z7663,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z327,(R Z4473 u102 102),Z327,Z327⟩,⟨Z1224,(R (R Z5325 u27 27) u91 91),Z1224,Z1224⟩,⟨(R u124 Z2271 124),Z6944,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3317,(R (R Z7814 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z548 4),(R Z4759 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1595,Z5538,Z1595,Z1595⟩,⟨Z2646,(R Z7141 u31 31),Z2646,Z2646⟩,Z3596⟩,⟨⟨(R u65 Z849 65),Z4912,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1865,Z6206,Z1865,Z1865⟩,⟨(R u117 Z2788 117),Z7437,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4214,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1123,Z5105,Z1123,Z1123⟩,⟨Z2159,Z6833,Z2159,Z2159⟩,⟨(R u57 Z3010 57),(R (R Z7702 u31 31) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4520,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1302,(R (R Z5426 u27 27) u91 91),Z1302,Z1302⟩,⟨Z2366,(R (R Z7006 u31 31) u111 111),Z2366,Z2366⟩,⟨Z3380,(R (R Z7845 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4803 u27 27) u78 78) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1698 65),(R Z5666 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2693,Z7191,Z2693,Z2693⟩,Z3682⟩,⟨⟨Z913,Z4950,Z913,Z913⟩,⟨Z1946,(R (R Z6490 u64 64) u128 128),Z1946,Z1946⟩,⟨(R u117 Z2836 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3883⟩⟩,⟨⟨⟨Z175,Z4298,Z175,Z175⟩,⟨Z1160,Z5182,Z1160,Z1160⟩,⟨Z2186,Z6865,Z2186,Z2186⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7751 u30 30) u111 111),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4604,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,(R (R Z5460 u27 27) u91 91),Z1338,Z1338⟩,⟨(R (R u112 (R Z2501 u111 111) 112) u128 128),(R Z7044 u31 31),(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128)⟩,Z3451⟩,⟨⟨(R (R Z673 u13 13) u30 30),(R (R Z4847 u78 78) u102 102),(R (R Z673 u13 13) u30 30),(R (R Z673 u13 13) u30 30)⟩,⟨Z1787,Z5723,Z1787,Z1787⟩,⟨(R u53 Z2728 53),(R (R Z7254 u30 30) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3729⟩,⟨⟨Z970,Z4973,Z970,Z970⟩,⟨Z2002,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2002,Z2002⟩,⟨Z2898,(R Z7503 u31 31),Z2898,Z2898⟩,(R Z4008 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4025 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),(R Z4998 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2010,(R Z6722 u31 31),Z2010,Z2010⟩,⟨Z2908,(R (R (R Z7530 u30 30) u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4326 u27 27) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1165,(R (R Z5211 u27 27) u91 91),Z1165,Z1165⟩,⟨Z2195,(R Z6878 u111 111),Z2195,Z2195⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R (R Z7762 u30 30) u64 64) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4677,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R (R Z1418 u27 27) u60 60),(R (R Z5469 u27 27) u91 91),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R (R u112 Z2506 112) u128 128),Z7070,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3470⟩,⟨⟨Z710,(R Z4854 u78 78),Z710,Z710⟩,⟨Z1808,Z5752,Z1808,Z1808⟩,⟨(R u117 Z2737 117),(R Z7263 u31 31),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4120,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),Z5023,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u112 Z2064 112),Z6758,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2933 121),(R (R Z7642 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z281,(R (R Z4366 u27 27) u91 91),Z281,Z281⟩,⟨(R u32 Z1196 32),Z5266,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2238 u111 111),(R (R Z6916 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3211,(R Z7792 u31 31),Z3211,Z3211⟩⟩,⟨⟨Z515,(R Z4741 u78 78),Z515,Z515⟩,⟨(R Z1495 u125 125),(R (R Z5505 u27 27) u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2607,Z7112,Z2607,Z2607⟩,Z3540⟩,⟨⟨(R u32 Z764 32),(R Z4890 u78 78),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u4 Z1838 4),Z5859,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2758 53),(R (R Z7410 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4173,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1100 u30 30),(R Z5076 u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2125 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7673,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z333,(R Z4490 u102 102),Z333,Z333⟩,⟨(R Z1233 u96 96),(R Z5359 u102 102),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u124 Z2278 124),(R Z6973 u31 31),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3341,(R (R Z7822 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5550,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2661,(R (R Z7151 u64 64) u128 128),Z2661,Z2661⟩,Z3620⟩,⟨⟨Z882,Z4926,Z882,Z882⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6338 u111 111),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2809 53),(R Z7449 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4246,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1128,(R Z5134 u102 102),Z1128,Z1128⟩,⟨Z2166,(R (R Z6845 u30 30) u111 111),Z2166,Z2166⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z371 68),Z4552,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1317,(R (R (R Z5444 u27 27) u91 91) u102 102),Z1317,Z1317⟩,⟨(R u109 Z2380 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2380 109),(R u109 Z2380 109)⟩,Z3412⟩,⟨⟨(R u109 (R u77 Z638 77) 109),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,⟨Z1734,(R Z5679 u102 102),Z1734,Z1734⟩,⟨(R u124 Z2703 124),Z7196,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3690⟩,⟨⟨Z924,(R (R Z4956 u27 27) u91 91),Z924,Z924⟩,⟨Z1977,(R (R (R Z6566 u30 30) u64 64) u128 128),Z1977,Z1977⟩,⟨(R u117 Z2847 117),Z7477,(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4045 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),Z5003,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2026,Z6733,Z2026,Z2026⟩,⟨(R u57 Z2914 57),Z7540,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4346 u27 27) u91 91),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1176,(R (R Z5218 u27 27) u91 91),Z1176,Z1176⟩,⟨Z2207,Z6884,Z2207,Z2207⟩,⟨Z3158,(R (R (R Z7768 u30 30) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z461,Z4694,Z461,Z461⟩,⟨Z1447,(R (R Z5476 u27 27) u91 91),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7075,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3495⟩,⟨⟨(R (R Z729 u13 13) u31 31),(R Z4859 u78 78),(R (R Z729 u13 13) u31 31),(R (R Z729 u13 13) u31 31)⟩,⟨Z1816,Z5778,Z1816,Z1816⟩,⟨(R u117 Z2742 117),(R Z7275 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4130 u27 27) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),Z5043,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u112 Z2076 112),Z6782,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2938 121),(R (R (R Z7651 u30 30) u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z303,Z4377,Z303,Z303⟩,⟨Z1205,Z5302,Z1205,Z1205⟩,⟨Z2242,(R Z6936 u30 30),Z2242,Z2242⟩,⟨(R (R Z3235 u31 31) u64 64),Z7797,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z526,(R Z4747 u78 78),Z526,Z526⟩,⟨Z1544,(R Z5523 u102 102),Z1544,Z1544⟩,⟨Z2611,Z7122,Z2611,Z2611⟩,Z3585⟩,⟨⟨(R u112 Z791 112),(R Z4897 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u68 Z1854 68),(R (R Z6026 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4185,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1104,(R (R Z5093 u27 27) u91 91),Z1104,Z1104⟩,⟨Z2147,(R Z6820 u31 31),Z2147,Z2147⟩,⟨(R u121 Z2977 121),(R (R Z7681 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4506 u102 102),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),Z5369,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z6983 u31 31),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3355,(R (R (R Z7831 u64 64) u111 111) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z566 4),(R Z4789 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5576,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2667,(R Z7160 u111 111),Z2667,Z2667⟩,Z3641⟩,⟨⟨Z895,Z4935,Z895,Z895⟩,⟨Z1931,(R (R Z6398 u64 64) u128 128),Z1931,Z1931⟩,⟨(R u53 Z2819 53),(R Z7457 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4254 u27 27) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,Z5147,Z1135,Z1135⟩,⟨Z2177,(R (R Z6853 u31 31) u111 111),Z2177,Z2177⟩,⟨(R u124 Z3086 124),(R (R Z7739 u30 30) u31 31),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z378 68),Z4570,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1328,(R (R (R Z5450 u27 27) u91 91) u102 102),Z1328,Z1328⟩,⟨Z2420,(R Z7028 u111 111),Z2420,Z2420⟩,Z3420⟩,⟨⟨(R u109 (R u77 Z644 77) 109),(R Z4817 u78 78),(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨Z1762,(R Z5707 u102 102),Z1762,Z1762⟩,⟨(R u124 Z2710 124),(R (R Z7201 u64 64) u128 128),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3710⟩,⟨⟨Z950,(R (R Z4962 u27 27) u91 91),Z950,Z950⟩,⟨Z1984,Z6634,Z1984,Z1984⟩,⟨(R Z2880 u64 64),(R Z7483 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4064 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),Z5010,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2030,Z6741,Z2030,Z2030⟩,⟨(R u57 Z2920 57),(R (R Z7551 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z243,(R (R Z4353 u27 27) u91 91),Z243,Z243⟩,⟨Z1180,Z5226,Z1180,Z1180⟩,⟨Z2217,(R Z6898 u111 111),Z2217,Z2217⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7773 u31 31) u111 111),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z4718,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1472 u13 13) u30 30),(R (R Z5494 u27 27) u91 91),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨Z2576,(R (R Z7081 u64 64) u128 128),Z2576,Z2576⟩,Z3527⟩,⟨⟨Z737,(R Z4866 u78 78),Z737,Z737⟩,⟨(R u4 Z1825 4),Z5803,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2748 117),(R Z7284 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4146,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),Z5053,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2091 57),Z6787,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R (R Z7659 u31 31) u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z316,Z4414,Z316,Z316⟩,⟨Z1215,(R (R (R Z5315 u27 27) u91 91) u102 102),Z1215,Z1215⟩,⟨(R (R Z2267 u48 48) u60 60),Z6941,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7806,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4756 u78 78) u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1551 u78 78),Z5532,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2635,(R (R Z7134 u30 30) u111 111),Z2635,Z2635⟩,Z3593⟩,⟨⟨(R u65 Z840 65),Z4904,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1862 68),Z6138,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2783 117),Z7430,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4198,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1116,(R (R Z5100 u27 27) u91 91),Z1116,Z1116⟩,⟨Z2154,(R (R Z6828 u64 64) u128 128),Z2154,Z2154⟩,⟨(R u121 Z2981 121),(R (R Z7694 u30 30) u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4513,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1282 u91 91),(R (R Z5420 u27 27) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R Z7000 u30 30) u64 64) u128 128),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3375,(R (R (R Z7841 u64 64) u111 111) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),(R Z5661 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2679,(R (R Z7169 u64 64) u128 128),Z2679,Z2679⟩,Z3674⟩,⟨⟨Z905,Z4942,Z905,Z905⟩,⟨Z1939,(R Z6453 u30 30),Z1939,Z1939⟩,⟨(R u117 Z2833 117),Z7462,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4290,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1156,Z5156,Z1156,Z1156⟩,⟨Z2183,(R Z6860 u111 111),Z2183,Z2183⟩,⟨(R u124 Z3093 124),(R (R (R Z7747 u30 30) u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u65 Z415 65),Z4586,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1335,(R (R Z5455 u27 27) u91 91),Z1335,Z1335⟩,⟨(R u112 Z2493 112),Z7038,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3427⟩,⟨⟨Z665,(R (R Z4843 u78 78) u102 102),Z665,Z665⟩,⟨Z1770,Z5719,Z1770,Z1770⟩,⟨(R u53 Z2724 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3725⟩,⟨⟨(R Z967 u91 91),Z4968,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1998,(R (R Z6670 u64 64) u128 128),Z1998,Z1998⟩,⟨Z2891,(R (R Z7488 u64 64) u128 128),Z2891,Z2891⟩,(R (R Z4004 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),Z5016,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2052 u48 48),Z6749,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2927 57),(R (R (R Z7604 u31 31) u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z251,(R (R Z4361 u27 27) u91 91),Z251,Z251⟩,⟨Z1186,(R Z5254 u102 102),Z1186,Z1186⟩,⟨Z2230,Z6909,Z2230,Z2230⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R (R Z7781 u31 31) u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4735 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u77 Z1481 77),(R (R Z5499 u27 27) u91 91),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2585,Z7096,Z2585,Z2585⟩,Z3533⟩,⟨⟨(R u77 Z745 77),(R Z4872 u78 78),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u4 Z1833 4),Z5810,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2754 53),Z7398,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4154,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,Z5063,Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R Z6796 u30 30),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2953 57),(R Z7664 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z328,(R Z4474 u102 102),Z328,Z328⟩,⟨(R Z1229 u96 96),(R (R Z5326 u27 27) u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 Z2273 112),(R (R Z6945 u64 64) u128 128),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3331,(R (R (R Z7816 u64 64) u111 111) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z551 4),(R Z4763 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1599,Z5540,Z1599,Z1599⟩,⟨Z2647,(R (R Z7142 u31 31) u111 111),Z2647,Z2647⟩,Z3613⟩,⟨⟨(R u65 Z851 65),Z4920,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1874 53),Z6214,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2805 u102 102),(R Z7441 u111 111),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4218,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1124,Z5111,Z1124,Z1124⟩,⟨Z2160,(R (R Z6839 u30 30) u31 31),Z2160,Z2160⟩,⟨(R u57 Z3011 57),(R (R (R Z7704 u31 31) u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4529,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1308,(R (R Z5427 u27 27) u91 91),Z1308,Z1308⟩,⟨Z2367,(R (R (R Z7008 u31 31) u64 64) u128 128),Z2367,Z2367⟩,⟨Z3382,(R (R (R Z7847 u64 64) u111 111) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1700 65),(R Z5668 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2694 124),(R Z7192 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3683⟩,⟨⟨Z914,Z4951,Z914,Z914⟩,⟨Z1947,(R (R Z6530 u64 64) u128 128),Z1947,Z1947⟩,⟨(R u117 Z2843 117),Z7470,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4306,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,Z5188,Z1161,Z1161⟩,⟨Z2187,(R Z6866 u111 111),Z2187,Z2187⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R (R Z7753 u30 30) u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4605,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1339,(R (R Z5462 u27 27) u91 91),Z1339,Z1339⟩,⟨(R u112 (R Z2502 u111 111) 112),Z7047,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3456⟩,⟨⟨(R (R Z675 u13 13) u30 30),(R (R Z4848 u78 78) u102 102),(R (R Z675 u13 13) u30 30),(R (R Z675 u13 13) u30 30)⟩,⟨Z1797,Z5724,Z1797,Z1797⟩,⟨(R u53 Z2729 53),(R (R (R Z7256 u30 30) u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3732⟩,⟨⟨(R u4 Z973 4),Z4975,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2003,(R (R Z6710 u64 64) u128 128),Z2003,Z2003⟩,⟨Z2901,Z7506,Z2901,Z2901⟩,(R Z4009 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4026 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R Z5000 u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2013,Z6725,Z2013,Z2013⟩,⟨(R Z2909 u128 128),(R Z7533 u31 31),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z4330 u27 27) u91 91),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1169,(R (R Z5213 u27 27) u91 91),Z1169,Z1169⟩,⟨Z2196,(R (R Z6880 u64 64) u128 128),Z2196,Z2196⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7765 u30 30) u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z440,Z4678,Z440,Z440⟩,⟨(R u124 Z1435 124),(R (R Z5471 u27 27) u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7071,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3471⟩,⟨⟨Z712,(R Z4855 u78 78),Z712,Z712⟩,⟨Z1813,Z5757,Z1813,Z1813⟩,⟨(R u117 Z2738 117),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4122,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),Z5025,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u112 Z2065 112),Z6760,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2934 121),(R (R Z7643 u30 30) u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z290,(R (R Z4367 u27 27) u91 91),Z290,Z290⟩,⟨(R u32 Z1197 32),Z5273,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2239,Z6933,Z2239,Z2239⟩,⟨(R Z3232 u64 64),(R (R (R Z7793 u31 31) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4742 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1531,(R (R Z5508 u27 27) u91 91),Z1531,Z1531⟩,⟨Z2608,(R (R Z7117 u64 64) u128 128),Z2608,Z2608⟩,Z3550⟩,⟨⟨(R u32 Z766 32),(R Z4892 u78 78),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u68 Z1848 68),Z5862,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2759 53),Z7412,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4174,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1101 u30 30),(R (R (R Z5090 u27 27) u91 91) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6807,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7674,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z334,(R Z4497 u102 102),Z334,Z334⟩,⟨(R Z1234 u96 96),(R Z5361 u102 102),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2279 112),Z6974,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3351,Z7823,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1623 32),Z5553,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2663,Z7154,Z2663,Z2663⟩,Z3633⟩,⟨⟨Z885,Z4927,Z885,Z885⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z6346 u64 64) u128 128),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2810 53),(R (R Z7450 u30 30) u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4248,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1129,(R Z5136 u102 102),Z1129,Z1129⟩,⟨Z2171,(R (R (R Z6847 u30 30) u64 64) u128 128),Z2171,Z2171⟩,⟨(R u121 Z3036 121),(R (R Z7733 u30 30) u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4554,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1319,(R (R (R Z5445 u27 27) u91 91) u102 102),Z1319,Z1319⟩,⟨(R u112 Z2386 112),(R Z7019 u111 111),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3413⟩,⟨⟨(R u77 Z639 77),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1736,(R Z5696 u102 102),Z1736,Z1736⟩,⟨(R u124 Z2706 124),Z7197,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3691⟩,⟨⟨(R Z938 u27 27),(R (R Z4957 u27 27) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1979,(R (R Z6589 u31 31) u111 111),Z1979,Z1979⟩,⟨(R u117 Z2848 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4046 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),Z5006,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2027 u111 111),Z6734,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2916 57),(R (R Z7545 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4347 u27 27) u91 91),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1177,(R (R Z5220 u27 27) u91 91),Z1177,Z1177⟩,⟨Z2210,Z6886,Z2210,Z2210⟩,⟨(R Z3179 u64 64),(R Z7769 u31 31),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z462,Z4708,Z462,Z462⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z5477 u27 27) u91 91),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7076,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3501⟩,⟨⟨(R u77 Z732 77),(R Z4862 u78 78),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1817,Z5781,Z1817,Z1817⟩,⟨(R u117 Z2744 117),(R Z7280 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4134,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),Z5045,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2079 u102 102),(R Z6783 u30 30),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2942 121),(R Z7652 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z304,Z4398,Z304,Z304⟩,⟨Z1209,Z5306,Z1209,Z1209⟩,⟨Z2246,(R Z6937 u31 31),Z2246,Z2246⟩,⟨(R Z3237 u31 31),(R Z7800 u111 111),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z532,(R Z4749 u78 78),Z532,Z532⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5528 u102 102),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2613,(R (R Z7128 u30 30) u31 31),Z2613,Z2613⟩,Z3586⟩,⟨⟨(R u112 Z793 112),(R Z4899 u78 78),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u68 Z1857 68),Z6077,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2763 53),(R Z7424 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4186,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1113,(R (R Z5096 u27 27) u91 91),Z1113,Z1113⟩,⟨Z2149,Z6821,Z2149,Z2149⟩,⟨(R u121 Z2978 121),(R (R Z7684 u64 64) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4508 u102 102),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),Z5376,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6986,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3357,(R Z7834 u111 111),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z574 68),(R Z4790 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5582,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2672,(R (R Z7162 u64 64) u128 128),Z2672,Z2672⟩,Z3642⟩,⟨⟨Z897,Z4936,Z897,Z897⟩,⟨Z1933,Z6422,Z1933,Z1933⟩,⟨(R u53 Z2820 53),(R (R Z7458 u31 31) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4258,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1141,Z5148,Z1141,Z1141⟩,⟨Z2178,(R Z6854 u31 31),Z2178,Z2178⟩,⟨(R u124 Z3087 124),(R (R (R (R Z7740 u30 30) u31 31) u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u68 Z379 68),Z4573,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1329,(R (R (R Z5452 u27 27) u91 91) u102 102),Z1329,Z1329⟩,⟨Z2421,(R (R Z7033 u64 64) u128 128),Z2421,Z2421⟩,Z3422⟩,⟨⟨(R u109 (R u77 Z645 77) 109),(R (R Z4838 u78 78) u102 102),(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨(R Z1763 u102 102),Z5708,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2715,Z7220,Z2715,Z2715⟩,Z3713⟩,⟨⟨Z956,(R (R Z4964 u27 27) u91 91),Z956,Z956⟩,⟨Z1986,(R Z6642 u111 111),Z1986,Z1986⟩,⟨(R Z2881 u64 64),(R (R Z7485 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R (R Z3990 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4080,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),Z5011,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2033,Z6742,Z2033,Z2033⟩,⟨(R u57 Z2921 57),(R (R Z7556 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z248,(R (R Z4354 u27 27) u91 91),Z248,Z248⟩,⟨Z1181,Z5233,Z1181,Z1181⟩,⟨Z2219,(R (R Z6900 u64 64) u128 128),Z2219,Z2219⟩,⟨(R Z3183 u30 30),(R (R (R Z7775 u31 31) u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z488 u78 78),Z4730,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1474,(R (R Z5495 u27 27) u91 91),Z1474,Z1474⟩,⟨Z2581,Z7084,Z2581,Z2581⟩,Z3528⟩,⟨⟨Z739,(R Z4867 u78 78),Z739,Z739⟩,⟨(R u4 Z1827 4),Z5806,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2751 117),(R (R Z7289 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4149,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),Z5056,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2093 57),(R Z6790 u111 111),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2946,Z7660,Z2946,Z2946⟩⟩,⟨⟨Z317,Z4417,Z317,Z317⟩,⟨Z1218,(R (R Z5316 u27 27) u91 91),Z1218,Z1218⟩,⟨(R (R Z2268 u48 48) u60 60),Z6942,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z7807 u64 64) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4757 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5533,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2639,(R (R (R Z7136 u30 30) u64 64) u128 128),Z2639,Z2639⟩,Z3594⟩,⟨⟨(R u65 Z843 65),(R (R Z4906 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1863 68),(R Z6158 u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2784 117),(R (R Z7433 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4206 u102 102),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1117,(R (R Z5101 u27 27) u91 91),Z1117,Z1117⟩,⟨Z2157,(R Z6830 u31 31),Z2157,Z2157⟩,⟨(R u121 Z2982 121),(R (R (R Z7696 u30 30) u64 64) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4514,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1288,(R (R Z5422 u27 27) u91 91),Z1288,Z1288⟩,⟨Z2348,(R Z7001 u31 31),Z2348,Z2348⟩,⟨Z3376,(R (R Z7842 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R (R Z4801 u27 27) u78 78) u91 91) u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1692 65),(R Z5662 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2690 u60 60),(R (R (R Z7171 u64 64) u111 111) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3675⟩,⟨⟨Z908,Z4943,Z908,Z908⟩,⟨Z1942,Z6469,Z1942,Z1942⟩,⟨(R u117 Z2834 117),Z7464,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4294,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1157,Z5161,Z1157,Z1157⟩,⟨Z2184,(R (R Z6862 u64 64) u128 128),Z2184,Z2184⟩,⟨(R u124 Z3094 124),(R Z7749 u30 30),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4588,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1336,(R (R Z5458 u27 27) u91 91),Z1336,Z1336⟩,⟨(R u112 Z2495 112),Z7042,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3428⟩,⟨⟨Z667,(R (R Z4844 u78 78) u102 102),Z667,Z667⟩,⟨Z1776,Z5720,Z1776,Z1776⟩,⟨(R u53 Z2725 53),(R Z7250 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3726⟩,⟨⟨(R Z968 u91 91),Z4969,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2000,(R Z6678 u111 111),Z2000,Z2000⟩,⟨Z2895,(R (R Z7500 u64 64) u128 128),Z2895,Z2895⟩,(R Z4005 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4106,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),Z5017,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2053,Z6750,Z2053,Z2053⟩,⟨(R u57 Z2929 57),(R Z7615 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z4362 u27 27) u91 91),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R u32 Z1187 32),(R Z5256 u102 102),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2235,Z6910,Z2235,Z2235⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7784 u31 31) u111 111),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z493,(R (R (R Z4736 u27 27) u78 78) u91 91),Z493,Z493⟩,⟨(R u77 Z1485 77),(R (R Z5501 u27 27) u91 91),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2598,(R (R Z7106 u64 64) u128 128),Z2598,Z2598⟩,Z3534⟩,⟨⟨(R Z756 u111 111),(R Z4874 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u4 Z1834 4),Z5816,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2755 53),(R Z7401 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4165,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,Z5064,Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z6799,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2954 57),(R (R Z7666 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z329,(R Z4477 u102 102),Z329,Z329⟩,⟨(R Z1230 u96 96),Z5329,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6953,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3333,(R (R Z7817 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z554 4),(R Z4764 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5542,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2649,(R Z7143 u31 31),Z2649,Z2649⟩,Z3614⟩,⟨⟨Z859,Z4921,Z859,Z859⟩,⟨(R u117 Z1909 117),(R Z6222 u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2806,Z7442,Z2806,Z2806⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4230,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1125,Z5114,Z1125,Z1125⟩,⟨Z2161,(R Z6841 u30 30),Z2161,Z2161⟩,⟨(R u57 Z3013 57),Z7708,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4537,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1310 u30 30),(R (R Z5429 u27 27) u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2368,Z7009,Z2368,Z2368⟩,⟨Z3384,(R (R (R Z7850 u64 64) u111 111) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1706,(R Z5671 u102 102),Z1706,Z1706⟩,⟨(R u124 Z2697 124),(R Z7193 u31 31),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3684⟩,⟨⟨Z915,(R (R Z4952 u27 27) u91 91),Z915,Z915⟩,⟨Z1948,(R Z6554 u30 30),Z1948,Z1948⟩,⟨(R u117 Z2844 117),(R Z7471 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4314 u27 27) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1162,Z5189,Z1162,Z1162⟩,⟨Z2188,(R Z6871 u111 111),Z2188,Z2188⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7755 u30 30),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4608,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1340,(R (R Z5463 u27 27) u91 91),Z1340,Z1340⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z7048,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3458⟩,⟨⟨(R (R Z676 u13 13) u30 30),(R Z4849 u78 78),(R (R Z676 u13 13) u30 30),(R (R Z676 u13 13) u30 30)⟩,⟨Z1799,Z5739,Z1799,Z1799⟩,⟨(R u53 Z2732 53),(R Z7257 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3750⟩,⟨⟨(R u4 Z976 4),(R Z4992 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2004,Z6713,Z2004,Z2004⟩,⟨Z2904,(R (R Z7511 u64 64) u128 128),Z2904,Z2904⟩,(R Z4010 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4032 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),(R Z5001 u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2024 u111 111),Z6727,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2910 u128 128),(R Z7535 u31 31),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4334 u27 27) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1172,(R (R Z5216 u27 27) u91 91),Z1172,Z1172⟩,⟨Z2198,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2198,Z2198⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7766 u30 30) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z453,Z4690,Z453,Z453⟩,⟨(R u124 Z1436 124),(R (R Z5472 u27 27) u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7072 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3472⟩,⟨⟨Z714,(R Z4857 u78 78),Z714,Z714⟩,⟨Z1814,Z5760,Z1814,Z1814⟩,⟨(R u117 Z2740 117),(R (R Z7271 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4126,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),Z5027,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2066,(R Z6761 u111 111),Z2066,Z2066⟩,⟨(R u121 Z2936 121),(R Z7644 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z301,(R (R Z4368 u27 27) u91 91),Z301,Z301⟩,⟨(R u32 Z1200 32),Z5275,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2240 u111 111),Z6934,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R (R (R Z7795 u31 31) u64 64) u111 111) u128 128),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4745 u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1533,(R Z5521 u102 102),Z1533,Z1533⟩,⟨Z2609,(R Z7119 u31 31),Z2609,Z2609⟩,Z3568⟩,⟨⟨(R u32 Z770 32),(R Z4893 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u68 Z1851 68),(R Z5990 u30 30),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2760 53),(R Z7414 u31 31),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4182,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1102 u30 30),(R (R Z5091 u27 27) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6812,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7675 u111 111),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4498 u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,Z5363,Z1235,Z1235⟩,⟨(R u124 (R u112 Z2280 112) 124),(R Z6979 u111 111),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3352,(R Z7824 u111 111),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4787 u78 78) u102 102),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z5555,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2665,(R Z7155 u111 111),Z2665,Z2665⟩,Z3635⟩,⟨⟨Z890,Z4928,Z890,Z890⟩,⟨Z1928,Z6350,Z1928,Z1928⟩,⟨(R u53 Z2817 53),(R (R (R Z7452 u30 30) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4250,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1130,Z5139,Z1130,Z1130⟩,⟨Z2173,(R Z6850 u31 31),Z2173,Z2173⟩,⟨(R u121 Z3037 121),(R (R Z7735 u30 30) u31 31),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4556,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1325,(R (R (R Z5448 u27 27) u91 91) u102 102),Z1325,Z1325⟩,⟨Z2418,(R (R Z7021 u64 64) u128 128),Z2418,Z2418⟩,Z3417⟩,⟨⟨(R u109 (R u77 Z640 77) 109),(R Z4815 u78 78),(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,⟨(R Z1760 u102 102),(R Z5700 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u124 Z2707 124),Z7198,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3696⟩,⟨⟨Z944,(R (R Z4960 u27 27) u91 91),Z944,Z944⟩,⟨Z1981,(R (R (R Z6598 u31 31) u64 64) u128 128),Z1981,Z1981⟩,⟨Z2859,(R Z7480 u111 111),Z2859,Z2859⟩,(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4062 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z5007,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2028 u111 111),(R Z6738 u30 30),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2917 57),Z7546,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z228,(R (R Z4349 u27 27) u91 91),Z228,Z228⟩,⟨Z1178,(R (R Z5221 u27 27) u91 91),Z1178,Z1178⟩,⟨Z2212,Z6895,Z2212,Z2212⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7771 u31 31),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z466,Z4713,Z466,Z466⟩,⟨(R (R (R Z1470 u13 13) u30 30) u31 31),(R (R Z5479 u27 27) u91 91),(R (R (R Z1470 u13 13) u30 30) u31 31),(R (R (R Z1470 u13 13) u30 30) u31 31)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7077,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3503⟩,⟨⟨(R u77 Z733 77),(R Z4863 u78 78),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1818,Z5785,Z1818,Z1818⟩,⟨(R u117 Z2745 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3782⟩⟩,⟨⟨⟨Z35,(R Z4141 u102 102),Z35,Z35⟩,⟨(R u117 Z1058 117),Z5046,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2083,(R Z6784 u31 31),Z2083,Z2083⟩,⟨(R u121 Z2943 121),(R Z7655 u31 31),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z306,Z4402,Z306,Z306⟩,⟨Z1211,Z5308,Z1211,Z1211⟩,⟨(R Z2264 u48 48),Z6938,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7801,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4750 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5530 u102 102),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2623,(R Z7132 u30 30),Z2623,Z2623⟩,Z3589⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4900 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u68 Z1859 68),(R (R Z6098 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2780 117),(R Z7425 u31 31),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4190,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,(R (R Z5097 u27 27) u91 91),Z1114,Z1114⟩,⟨Z2150,Z6823,Z2150,Z2150⟩,⟨(R u121 Z2979 121),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4510 u102 102),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),Z5381,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u109 (R u77 Z2328 77) 109),(R (R Z6991 u64 64) u128 128),(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,⟨Z3359,(R Z7837 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z577 68),(R Z4797 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1659,(R Z5654 u102 102),Z1659,Z1659⟩,⟨Z2673,(R (R Z7166 u64 64) u128 128),Z2673,Z2673⟩,Z3647⟩,⟨⟨Z899,(R (R Z4937 u27 27) u91 91),Z899,Z899⟩,⟨Z1935,Z6425,Z1935,Z1935⟩,⟨(R u53 Z2821 53),(R Z7459 u31 31),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4266 u102 102),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1151 u31 31),Z5153,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2180,(R (R (R Z6855 u31 31) u64 64) u128 128),Z2180,Z2180⟩,⟨(R u124 Z3088 124),(R Z7744 u30 30),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z384,Z4574,Z384,Z384⟩,⟨Z1330,(R (R (R Z5453 u27 27) u91 91) u102 102),Z1330,Z1330⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R (R Z7035 u64 64) u111 111) u128 128),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3424⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R Z4839 u78 78) u102 102),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R Z1764 u102 102),Z5713,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u53 Z2721 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3719⟩,⟨⟨(R Z964 u91 91),(R (R Z4965 u27 27) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1992,(R (R Z6650 u64 64) u128 128),Z1992,Z1992⟩,⟨Z2882,(R Z7486 u111 111),Z2882,Z2882⟩,(R (R (R Z3992 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4087,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),Z5012,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2040,(R Z6745 u111 111),Z2040,Z2040⟩,⟨(R u57 Z2922 57),(R (R Z7563 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z249,(R (R Z4355 u27 27) u91 91),Z249,Z249⟩,⟨Z1182,(R Z5247 u102 102),Z1182,Z1182⟩,⟨Z2224,(R Z6907 u30 30),Z2224,Z2224⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7776 u31 31),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z490,Z4732,Z490,Z490⟩,⟨(R u77 Z1476 77),(R (R Z5497 u27 27) u91 91),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2582,Z7089,Z2582,Z2582⟩,Z3530⟩,⟨⟨(R u77 Z742 77),(R Z4870 u78 78),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u4 Z1828 4),Z5807,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R (R Z7291 u64 64) u111 111) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4150,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5058 u27 27) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2112 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2951 57),Z7661,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z322,(R Z4469 u102 102),Z322,Z322⟩,⟨Z1221,(R (R Z5321 u27 27) u91 91),Z1221,Z1221⟩,⟨(R u112 Z2269 112),(R Z6943 u111 111),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7812 u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4758 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1594,Z5536,Z1594,Z1594⟩,⟨Z2645,(R Z7139 u31 31),Z2645,Z2645⟩,Z3595⟩,⟨⟨(R u65 Z845 65),(R Z4909 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1864 68),(R (R Z6166 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2786 117),(R Z7434 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4210,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1119,(R Z5103 u102 102),Z1119,Z1119⟩,⟨Z2158,Z6832,Z2158,Z2158⟩,⟨Z2999,(R Z7698 u31 31),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z352 4),Z4517,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1296,(R (R Z5425 u27 27) u91 91),Z1296,Z1296⟩,⟨Z2365,(R Z7005 u31 31),Z2365,Z2365⟩,⟨Z3378,(R Z7843 u111 111),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1694 65),(R Z5663 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2692 u60 60),(R (R Z7172 u64 64) u128 128),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3677⟩,⟨⟨Z911,Z4946,Z911,Z911⟩,⟨Z1945,Z6471,Z1945,Z1945⟩,⟨(R u117 Z2835 117),Z7466,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4297,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1158,Z5163,Z1158,Z1158⟩,⟨Z2185,Z6863,Z2185,Z2185⟩,⟨(R u124 Z3098 124),(R Z7750 u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z421 65),Z4597,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,(R (R Z5459 u27 27) u91 91),Z1337,Z1337⟩,⟨(R u112 Z2498 112),(R Z7043 u30 30),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3430⟩,⟨⟨Z670,(R (R Z4845 u78 78) u102 102),Z670,Z670⟩,⟨Z1782,Z5721,Z1782,Z1782⟩,⟨(R u53 Z2726 53),(R Z7252 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3727⟩,⟨⟨(R Z969 u91 91),Z4970,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2001,(R (R Z6686 u64 64) u128 128),Z2001,Z2001⟩,⟨Z2897,(R Z7502 u30 30),Z2897,Z2897⟩,(R Z4006 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4116,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),Z5019,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2055 u48 48),(R Z6754 u30 30),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2930 121),(R Z7620 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z4364 u27 27) u91 91),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R u32 Z1191 32),Z5259,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2236 u111 111),Z6912,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R (R Z7786 u31 31) u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z500,(R Z4737 u78 78),Z500,Z500⟩,⟨(R u77 Z1487 77),(R (R Z5502 u27 27) u91 91),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2599,(R Z7108 u30 30),Z2599,Z2599⟩,Z3536⟩,⟨⟨Z758,(R Z4875 u78 78),Z758,Z758⟩,⟨(R u4 Z1836 4),Z5855,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2756 53),Z7404,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4166,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1097 u30 30),Z5071,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6800,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2955 57),(R Z7670 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z330,(R Z4480 u102 102),Z330,Z330⟩,⟨Z1231,Z5330,Z1231,Z1231⟩,⟨(R u112 Z2275 112),Z6965,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3337,(R Z7820 u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z555 4),(R Z4766 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5545,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2659,(R (R (R Z7144 u31 31) u64 64) u128 128),Z2659,Z2659⟩,Z3615⟩,⟨⟨Z864,(R (R Z4922 u27 27) u91 91),Z864,Z864⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6302,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2807 53),(R (R Z7444 u30 30) u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4234,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1126,(R Z5127 u102 102),Z1126,Z1126⟩,⟨Z2162,(R Z6843 u30 30),Z2162,Z2162⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z7717 u64 64) u128 128),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z366 68),Z4538,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1315,(R (R Z5430 u27 27) u91 91),Z1315,Z1315⟩,⟨(R u112 (R u109 Z2375 109) 112),Z7010,(R u112 (R u109 Z2375 109) 112),(R u112 (R u109 Z2375 109) 112)⟩,⟨Z3385,(R (R Z7851 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1712,(R Z5676 u102 102),Z1712,Z1712⟩,⟨(R u124 Z2700 124),Z7194,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3686⟩,⟨⟨Z916,(R (R (R Z4954 u27 27) u91 91) u102 102),Z916,Z916⟩,⟨Z1949,(R (R Z6558 u30 30) u111 111),Z1949,Z1949⟩,⟨(R u117 Z2845 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R (R (R Z4322 u27 27) u91 91) u102 102),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1163,(R Z5196 u102 102),Z1163,Z1163⟩,⟨Z2189,(R (R Z6873 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u124 Z3102 124),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4616,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,(R (R Z5464 u27 27) u91 91),Z1394,Z1394⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),Z7049,(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,Z3465⟩,⟨⟨(R (R Z677 u13 13) u30 30),(R Z4850 u78 78),(R (R Z677 u13 13) u30 30),(R (R Z677 u13 13) u30 30)⟩,⟨Z1803,Z5742,Z1803,Z1803⟩,⟨(R u53 Z2735 53),(R Z7261 u31 31),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3754⟩,⟨⟨(R u4 Z978 4),(R Z4993 u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2007,Z6716,Z2007,Z2007⟩,⟨(R Z2906 u128 128),(R (R Z7522 u30 30) u31 31),(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R Z4013 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24765 ok24765)
