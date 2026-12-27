import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s28347 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8925921310) (lf 90117) (lf 90117)) (node (lf 8412526037914533249156) (lf 102258474139678) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 1144050659022061688) (lf 5973352521) (lf 5973352521)) (node (lf 7449927727) (lf 720654009731645454) (lf 7449927727) (lf 7449927727))) (node (node (lf 1253521) (lf 1116988373152940037) (lf 1253521) (lf 1253521)) (node (lf 1062946280693858444) (lf 11543167020) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085573265) (lf 1022435872601735188) (lf 123709085573265) (lf 123709085573265)) (node (lf 1117027413064843444) (lf 936830091722719252) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10134659219) (lf 14228750341) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 9371972905825460846638) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1022435873809694758) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 855768595756974106) (lf 3195157) (lf 3195157))) (node (node (lf 270363) (lf 16644104312) (lf 270363) (lf 270363)) (node (lf 34638307647519) (lf 1144030866067931194) (lf 34638307647519) (lf 34638307647519)) (node (lf 1062975421309026468) (lf 666609714691473420) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3277145) (lf 855785088431390776) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335431) (lf 131948911771653) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 1116994970222805022) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082829) (lf 139654083887216) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722499121) (lf 101164599672846) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11476885643) (lf 1035926879268028468) (lf 11476885643) (lf 11476885643)) (node (lf 105015105872015) (lf 136350985551916) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430150867) (lf 15234940950) (lf 14430150867) (lf 14430150867)) (node (lf 17114783959) (lf 8191048005539336503318) (lf 17114783959) (lf 17114783959))) (node (node (lf 954846693886673028) (lf 116562057609221) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104703966975552176150) (lf 13691682868) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622493337) (lf 1022431476971077688) (lf 123709622493337) (lf 123709622493337)) (node (lf 3309863) (lf 855771894291857440) (lf 3309863) (lf 3309863))) (node (node (lf 499725) (lf 1117018060974129252) (lf 499725) (lf 499725)) (node (lf 12752126112) (lf 117661972922454) (lf 12752126112) (lf 12752126112)) (node (lf 57731273498697) (lf 84671790792716) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178857) (lf 12751192124) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1351813) (lf 11543814188) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 1080981565829988382) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 1022408384273760268) (lf 43435743043599) (lf 43435743043599)) (node (lf 974899) (lf 6789077440436839301140) (lf 974899) (lf 974899))) (node (node (lf 81605370723237347941498886) (lf 117653515976709) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 132503030849709) (lf 1116988373153005614) (lf 132503030849709) (lf 132503030849709)) (node (lf 9002984002601856041108) (lf 16845586458) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089211) (lf 7674674279463350894614) (lf 2089211) (lf 2089211))) (node (node (lf 1677910037) (lf 1736711) (lf 1677910037) (lf 1677910037)) (node (lf 16711622809) (lf 116560715268150) (lf 16711622809) (lf 16711622809)) (node (lf 1576312102153994270) (lf 124807321288766) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3424567) (lf 855774093315112996) (lf 3424567) (lf 3424567))) (node (node (lf 52231030431771) (lf 810742494416699422) (lf 52231030431771) (lf 52231030431771)) (node (lf 117111747322053) (lf 1117019165116268646) (lf 117111747322053) (lf 117111747322053)) (node (lf 1941707) (lf 855760899175579660) (lf 1941707) (lf 1941707)) (node (lf 3375481) (lf 118760544075846) (lf 3375481) (lf 3375481)))) (node (node (node (lf 204805) (lf 927837189676056622) (lf 204805) (lf 204805)) (node (lf 33538393350157) (lf 1144046255204073502) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125297862) (lf 1022431474152505358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859763) (lf 8191075026037589147668) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 963872580610506757) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 1117004869451841582) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 1022418281489170468) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195139) (lf 720660606801412122) (lf 3195139) (lf 3195139))) (node (node (lf 14563877013) (lf 1026938371710943318) (lf 14563877013) (lf 14563877013)) (node (lf 4094124085) (lf 1117018059967332406) (lf 4094124085) (lf 4094124085)) (node (lf 123709957996704) (lf 15235416144) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211591) (lf 104464745218086) (lf 3211591) (lf 3211591))) (node (node (lf 11476967587) (lf 1026916379263352862) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 1117010369560117334) (lf 127008023060679) (lf 127008023060679)) (node (lf 893029) (lf 666610817155891214) (lf 893029) (lf 893029)) (lf 3473791)))) (node (node (node (node (lf 155659) (lf 13691297822) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 15032827934) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 139652339056726) (lf 14027399367) (lf 14027399367)) (node (lf 16175194343) (lf 6125057700878335901710) (lf 16175194343) (lf 16175194343))) (node (node (lf 1646745) (lf 98964972421172) (lf 1646745) (lf 1646745)) (node (lf 34637904994319) (lf 1008908582655574060) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353741) (lf 1022401787874983958) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147479) (lf 7305793440084505690132) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 1671301) (lf 10403111059) (lf 10403111059)) (node (lf 828761849185206420) (lf 9372026949020989390894) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1549304248486395928) (lf 16845684774) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3227927) (lf 104463939911706) (lf 3227927) (lf 3227927))) (node (node (lf 4093861901) (lf 126458870669414) (lf 4093861901) (lf 4093861901)) (node (lf 12819325103) (lf 15033909306) (lf 12819325103) (lf 12819325103)) (node (lf 57731273252903) (lf 81373255860236) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277151) (lf 7674701319752812838968) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597579) (lf 136348502523934) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 15034056734) (lf 3825541157) (lf 3825541157)) (node (lf 130306155323533) (lf 1080990369439416422) (lf 130306155323533) (lf 130306155323533)) (node (lf 111225344864161882050265136) (lf 9529950222) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3020038157) (lf 1116991671687872517) (lf 3020038157) (lf 3020038157)) (node (lf 8781505959783715651750) (lf 810743594062610478) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 1022408385213284378) (lf 14430134419) (lf 14430134419)) (node (lf 66527500640313) (lf 7969714098252183502870) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237015) (lf 13825531982) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 136351522422836) (lf 31339772813353) (lf 31339772813353)) (node (lf 136904298930329) (lf 124807320944700) (lf 136904298930329) (lf 136904298930329)) (node (lf 3522861) (lf 104464342564896) (lf 3522861) (lf 3522861))) (node (node (lf 52229017165851) (lf 1080990363332509798) (lf 52229017165851) (lf 52229017165851)) (node (lf 4765294659) (lf 136353670594680) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738601) (lf 720652913172807692) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457387) (lf 14496235580) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 1080958477495304236) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 16107044894) (lf 11745468587) (lf 11745468587)) (node (lf 114912858300615) (lf 1022425976460066828) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056437) (lf 5903651739295679725588) (lf 2056437) (lf 2056437))) (node (node (lf 927820697673220230) (lf 15033491510) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11879686313) (lf 954865387261345838) (lf 11879686313) (lf 11879686313)) (node (lf 48934106587207) (lf 1022418281220735008) (lf 48934106587207) (lf 48934106587207)) (node (lf 1720444884563640414) (lf 10066821142) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214797333) (lf 125358553464839) (lf 2214797333) (lf 2214797333)) (node (lf 11584834534455804051498) (lf 1144016568389681206) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 140202833862863) (lf 124807723941956) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309881) (lf 122056797306916) (lf 3309881) (lf 3309881))) (node (node (lf 52231030431759) (lf 927836086473162782) (lf 52231030431759) (lf 52231030431759)) (node (lf 7822338331541218279556) (lf 117661569302606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1958091) (lf 104463000387596) (lf 1958091) (lf 1958091)) (node (lf 3187075) (lf 13959495760) (lf 3187075) (lf 3187075)))) (node (node (node (lf 335889) (lf 116559910592558) (lf 335889) (lf 335889)) (node (lf 97318390292645) (lf 918829993038299180) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125265038) (lf 15234875406) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 991349) (lf 7010510426915794632724) (lf 991349) (lf 991349))) (node (node (lf 10805715087) (lf 1026922978548154426) (lf 10805715087) (lf 10805715087)) (node (lf 837768498751226002) (lf 123159530815534) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415255) (lf 1022431475628900388) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178761) (lf 87971265249306) (lf 3178761) (lf 3178761))) (node (node (lf 7969822190145161576596) (lf 1080981567373705302) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 499771) (lf 1144046255204073526) (lf 499771) (lf 499771)) (node (lf 843875) (lf 16846094424) (lf 843875) (lf 843875)) (node (lf 3342663) (lf 122056931524646) (lf 3342663) (lf 3342663))) (node (node (lf 8338730055520019054755) (lf 1144009971319816222) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 16107864176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177933) (lf 6124994650483552600078) (lf 16175177933) (lf 16175177933)) (lf 9060139013)))) (node (node (node (node (lf 548883) (lf 117653515780103) (lf 548883) (lf 548883)) (node (lf 88859811120685952419553286) (lf 139646432886814) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564335817) (lf 16644833400) (lf 14564335817) (lf 14564335817)) (node (lf 17114718439) (lf 7010510423617259749390) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812062219) (lf 927840488210939956) (lf 1812062219) (lf 1812062219)) (node (lf 97318524510375) (lf 9371783753541599313964) (lf 97318524510375) (lf 97318524510375)) (node (lf 132506252353681) (lf 1022418280549646358) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800631) (lf 108861583835156) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 126457528492134) (lf 14161240211) (lf 14161240211)) (node (lf 1098977826827436180) (lf 1035926877187260468) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441764505) (lf 1022435874480783408) (lf 119311441764505) (lf 119311441764505)) (node (lf 3408159) (lf 114359544709146) (lf 3408159) (lf 3408159))) (node (node (lf 4093911061) (lf 139653010219134) (lf 4093911061) (lf 4093911061)) (node (lf 139650796044462) (lf 139650460008506) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407143297191) (lf 6789077436038792790028) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391845) (lf 108863999754296) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7158066364012550996100) (lf 810742499852582956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 1080977167783411742) (lf 7046897705) (lf 7046897705)) (node (lf 8707800064226900869260) (lf 9372026979807314968678) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507124990160) (lf 8191246159524894654478) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 774698310208405636) (lf 1144013270325116980) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 9150395804158429397038) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 1130507970409906202) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775325369) (lf 738672806287671318) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84023517438318590189256710) (lf 1080977169192976462) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11511308765289750265880) (lf 8855464075059188760628) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9150562459341049888920) (lf 15234564156) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3457327) (lf 10738270240) (lf 3457327) (lf 3457327))) (node (node (lf 34636831121423) (lf 1144040758250029158) (lf 34636831121423) (lf 34636831121423)) (node (lf 13624729795) (lf 15436709990) (lf 13624729795) (lf 13624729795)) (node (lf 909421) (lf 90169349013516) (lf 909421) (lf 909421)) (node (lf 3441009) (lf 114361960628286) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1237127) (lf 1144008872412823596) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 126458870415390) (lf 11745452195) (lf 11745452195)) (node (lf 131405666967751) (lf 124803965845516) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056439) (lf 8191048004439824875540) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 131950321729590) (lf 1187857) (lf 1187857)) (node (lf 132503030833297) (lf 8412553062806469427246) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 1022425977802244128) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884494345342271550) (lf 8191246163922941165590) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 5972959257) (lf 136353669906439) (lf 5972959257) (lf 5972959257)) (node (lf 105015911276699) (lf 1736758) (lf 105015911276699) (lf 105015911276699)) (node (lf 139653010940110) (lf 1022435875957178438) (lf 139653010940110) (lf 139653010940110)) (node (lf 3473723) (lf 7010591501604692099110) (lf 3473723) (lf 3473723))) (node (node (lf 1318945) (lf 1080958476085461022) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 126457662455886) (lf 1630279) (lf 1630279)) (node (lf 2056395) (lf 122055186694156) (lf 2056395) (lf 2056395)) (lf 3416479))) (node (node (node (lf 1187975) (lf 11678048302) (lf 1187975) (lf 1187975)) (node (lf 130304007577765) (lf 6862999537914772619308) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513254010252492816) (lf 1022405086275698708) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 958517) (lf 7010555462912068419604) (lf 958517) (lf 958517))) (node (node (lf 11879456909) (lf 1080966174076698682) (lf 11879456909) (lf 11879456909)) (node (lf 31339638464533) (lf 125356003328046) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 16845668388) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293449) (lf 8191102050933888303130) (lf 3293449) (lf 3293449))) (node (node (lf 10403070090) (lf 15301640197) (lf 10403070090) (lf 10403070090)) (node (lf 499757) (lf 954876383183093818) (lf 499757) (lf 499757)) (node (lf 1859747) (lf 1859688) (lf 1859747) (lf 1859747)) (node (lf 3244369) (lf 11811651632) (lf 3244369) (lf 3244369))) (node (node (lf 88253503491431971867082756) (lf 927840484519739422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 1080989269122482276) (lf 1646665) (lf 1646665)) (node (lf 15906480301) (lf 8191029986742780477454) (lf 15906480301) (lf 15906480301)) (lf 126452897726469)))) (node (node (node (node (lf 1335429) (lf 125353251864606) (lf 1335429) (lf 1335429)) (node (lf 1035923583082487942) (lf 963872580610506782) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13893198019) (lf 136354743648356) (lf 13893198019) (lf 13893198019)) (node (lf 17114718383) (lf 7010591488410552565774) (lf 17114718383) (lf 17114718383))) (node (node (lf 13624254603) (lf 123157382996020) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221927) (lf 14228488236) (lf 131403519221927) (lf 131403519221927)) (node (lf 8855446076609906966672) (lf 1022431474689376278) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114800375) (lf 9932963860) (lf 17114800375) (lf 17114800375))) (node (node (lf 117108257235091) (lf 136353133142136) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772698647) (lf 1008908583192444980) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043081) (lf 101161714024504) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178789) (lf 91270202834976) (lf 3178789) (lf 3178789))) (node (node (lf 499745) (lf 1080989263955099748) (lf 499745) (lf 499745)) (node (lf 12416589985) (lf 9371972912422530613306) (lf 12416589985) (lf 12416589985)) (node (lf 1071983720075411622) (lf 693631312455745548) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359079) (lf 122058139484216) (lf 3359079) (lf 3359079)))) (node (node (node (lf 303109) (lf 112161729847340) (lf 303109) (lf 303109)) (node (lf 11879653541) (lf 139652204838942) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 1022399588180606988) (lf 1695823) (lf 1695823)) (node (lf 132507124760752) (lf 122055320911886) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1171471) (lf 13690650629) (lf 1171471) (lf 1171471)) (node (lf 11216124826914660876304) (lf 116559909929006) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 134704470204565) (lf 1022439171539320858) (lf 134704470204565) (lf 134704470204565)) (node (lf 1121531563521802424) (lf 7674593214670058078230) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 963853893275631750) (lf 1144027564110495822) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622837) (lf 9150620987438333214772) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418639) (lf 1022431477373730878) (lf 69825364418639) (lf 69825364418639)) (node (lf 3424565) (lf 91270471270436) (lf 3424565) (lf 3424565))) (node (node (lf 34636696870935) (lf 1144050653720461432) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459205866317692932) (lf 1080989268585611364) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 13355938164704931299370) (lf 7010555458514021908492) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3424627) (lf 108864805060676) (lf 3424627) (lf 3424627)))) (node (node (node (lf 204807) (lf 95666571755566) (lf 204807) (lf 204807)) (node (lf 12550758539) (lf 1117018059967332382) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967695) (lf 1130488178395004942) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056419) (lf 6789122476433113088020) (lf 2056419) (lf 2056419))) (node (node (lf 5435957263) (lf 139647037456438) (lf 5435957263) (lf 5435957263)) (node (lf 3691421747) (lf 116561924177966) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038389123694614) (lf 124805308022816) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1148555360443678910) (lf 114359276273686) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12416393367) (lf 14362386518) (lf 12416393367) (lf 12416393367)) (node (lf 1126004372998013082) (lf 16107044918) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025113761) (lf 16845946950) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195205) (lf 882796790993616934) (lf 3195205) (lf 3195205))) (node (node (lf 123156108083344) (lf 112161863352350) (lf 123156108083344) (lf 123156108083344)) (node (lf 98531217785703672605851654) (lf 14363033686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 5903624714399380570126) (lf 1941613) (lf 1941613)) (lf 3359103))) (node (node (node (lf 1187973) (lf 1080959575597105157) (lf 1187973) (lf 1187973)) (node (lf 1062946280693907620) (lf 1008905284120641580) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912858316945) (lf 1022418280415428628) (lf 114912858316945) (lf 114912858316945)) (node (lf 16712114357) (lf 7674674278363839266836) (lf 16712114357) (lf 16712114357))) (node (node (lf 14027202705) (lf 1144016568994218042) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025196665124454420) (lf 1144037462332391470) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571222) (lf 1022421580158320678) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244303) (lf 96767358402586) (lf 3244303) (lf 3244303))) (node (node (lf 102264984453258) (lf 15436144742) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705591) (lf 123159530913850) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304280612) (lf 7010402336126691033100) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473751) (lf 114361021104176) (lf 3473751) (lf 3473751))) (node (node (lf 125906229469349) (lf 1026919677798285342) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028807) (lf 1117019165653139558) (lf 7047028807) (lf 7047028807)) (node (lf 7584211023) (lf 693632411967373326) (lf 7584211023) (lf 7584211023)) (lf 94566925828126))))) (node (node (node (node (node (lf 155653) (lf 9060139038) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 14227521566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 15034138710) (lf 7047094345) (lf 7047094345)) (node (lf 8523735119) (lf 7010483402019495477262) (lf 8523735119) (lf 8523735119))) (node (node (lf 1384593) (lf 1116988374025961518) (lf 1384593) (lf 1384593)) (node (lf 1433647) (lf 1035922479140749356) (lf 1433647) (lf 1433647)) (node (lf 132505178595473) (lf 1022439171136667668) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023543) (lf 9932603412) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 14228750469) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025317) (lf 8855473078959908634670) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549287205854838808) (lf 1022439172344627238) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3277077) (lf 999883785980313626) (lf 3277077) (lf 3277077))) (node (node (lf 1812111373) (lf 17046741118) (lf 1812111373) (lf 1812111373)) (node (lf 69823216672815) (lf 1008923976758116410) (lf 69823216672815) (lf 69823216672815)) (node (lf 1099004218327990436) (lf 7010429357724455305228) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293529) (lf 891813885987225656) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1597575) (lf 131950321729566) (lf 1597575) (lf 1597575)) (node (lf 3825541159) (lf 1144016568389681182) (lf 3825541159) (lf 3825541159)) (node (lf 112713566560397) (lf 139654620758136) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454063665) (lf 855761998687207438) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624369291) (lf 1035926879402246196) (lf 13624369291) (lf 13624369291)) (node (lf 131403384938639) (lf 9371972904725949218860) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916739) (lf 1022405086678351898) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 84672461881366) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230218758660702340) (lf 116562058059854) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407757334) (lf 113261777895476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136903762026697) (lf 1022439173552586808) (lf 136903762026697) (lf 136903762026697)) (node (lf 3375405) (lf 999887084515196960) (lf 3375405) (lf 3375405))) (node (node (lf 18144022454295) (lf 1144039658134208517) (lf 18144022454295) (lf 18144022454295)) (node (lf 104465954111648) (lf 1736908) (lf 104465954111648) (lf 104465954111648)) (node (lf 66528037642343) (lf 720652910220017676) (lf 66528037642343) (lf 66528037642343)) (node (lf 3228009) (lf 13153894460) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1613957) (lf 1026915281966759980) (lf 1613957) (lf 1613957)) (node (lf 3154485291) (lf 1835038) (lf 3154485291) (lf 3154485291)) (node (lf 52232104501263) (lf 1022418279878557708) (lf 52232104501263) (lf 52232104501263)) (node (lf 679987) (lf 7010438369321756573716) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590043142) (lf 117656670355510) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11879702697) (lf 1144009971319881774) (lf 11879702697) (lf 11879702697)) (node (lf 1098995421161226388) (lf 1022407286104293408) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056379) (lf 101165136543766) (lf 2056379) (lf 2056379))) (node (node (lf 2214797335) (lf 15034122373) (lf 2214797335) (lf 2214797335)) (node (lf 1116994424494424216) (lf 12482723894) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1576329145188204574) (lf 16845881406) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3473719) (lf 936838887815741476) (lf 3473719) (lf 3473719))) (node (node (lf 34636696838159) (lf 94561624227870) (lf 34636696838159) (lf 34636696838159)) (node (lf 125907840344261) (lf 1144040762880540774) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941675) (lf 999876089398919180) (lf 1941675) (lf 1941675)) (node (lf 3408249) (lf 122059079008326) (lf 3408249) (lf 3408249)))) (node (node (node (lf 335877) (lf 927837189810274350) (lf 335877) (lf 335877)) (node (lf 33538124849165) (lf 1144050653250650142) (lf 33538124849165) (lf 33538124849165)) (node (lf 8191291231262545068174) (lf 1022435872199081998) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1728691) (lf 87970862596116) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 963872583899070522) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 954876382377787438) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 124805576097828) (lf 122610110881943) (lf 122610110881943)) (node (lf 3416479) (lf 7010483408616565243930) (lf 3416479) (lf 3416479))) (node (node (lf 12416458905) (lf 1035945570965700694) (lf 12416458905) (lf 12416458905)) (node (lf 4094124085) (lf 1144039658134208566) (lf 4094124085) (lf 4094124085)) (node (lf 1013431976446263456) (lf 1022439175700070488) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227975) (lf 108862791794726) (lf 3227975) (lf 3227975))) (node (node (lf 12013838499) (lf 1035923578652311582) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 1835220) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693613) (lf 81373390077966) (lf 7315693613) (lf 7315693613)) (lf 3506559)))) (node (node (node (node (lf 286731) (lf 113258757996574) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 125351036895262) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 8486529212276024311894) (lf 14564270279) (lf 14564270279)) (node (lf 17114734831) (lf 738668411193950222) (lf 17114734831) (lf 17114734831))) (node (node (lf 1646761) (lf 837768495663366196) (lf 1646761) (lf 1646761)) (node (lf 34637770711055) (lf 8412553061706957799468) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085556881) (lf 1022405086409916438) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 882786897804951572) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1671303) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319140) (lf 9372062977818008420398) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709622509781) (lf 124806381404208) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277079) (lf 107762474844186) (lf 3277079) (lf 3277079))) (node (node (lf 221197) (lf 126458870685798) (lf 221197) (lf 221197)) (node (lf 17114325179) (lf 126456320278586) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798918) (lf 5682272791614206427148) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3318163) (lf 104465953177656) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 139646903238686) (lf 1335443) (lf 1335443)) (node (lf 7046766629) (lf 963883575726948382) (lf 7046766629) (lf 7046766629)) (node (lf 130305886822541) (lf 9371981942711529554020) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510795824) (lf 8191210130727875624974) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9887652990688889487364) (lf 1116991672560844852) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781442908838841073806) (lf 6862999539014284247086) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 963886882651390098) (lf 1022413882771505178) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 13872496543863466164312) (lf 8191075027137100775446) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 30238650343447) (lf 1026933973664432206) (lf 30238650343447) (lf 30238650343447)) (node (lf 66524279136309) (lf 139650057355316) (lf 66524279136309) (lf 66524279136309)) (node (lf 9150593986187843240136) (lf 124807857881148) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3359023) (lf 114359947362336) (lf 3359023) (lf 3359023))) (node (node (lf 18144022421519) (lf 1080990363466727526) (lf 18144022421519) (lf 18144022421519)) (node (lf 13356277955) (lf 14362968150) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642281) (lf 87970325725196) (lf 66528037642281) (lf 66528037642281)) (node (lf 3285391) (lf 14898937916) (lf 3285391) (lf 3285391)))) (node (node (node (lf 319495) (lf 1116987273641295877) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 16643981342) (lf 11611234467) (lf 11611234467)) (node (lf 122609573945547) (lf 1022431474018287628) (lf 122609573945547) (lf 122609573945547)) (node (lf 2007267) (lf 6789095454835348815892) (lf 2007267) (lf 2007267))) (node (node (lf 7600842263877932630150) (lf 125353251864630) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132503030833321) (lf 7896044228741662457902) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106587159) (lf 124805307662368) (lf 48934106587159) (lf 48934106587159)) (node (lf 1720444884563640382) (lf 7674701301061115166742) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3825410069) (lf 126458065363046) (lf 3825410069) (lf 3825410069)) (node (lf 11584834534455804051482) (lf 1671222) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 140202699579599) (lf 15235317828) (lf 140202699579599) (lf 140202699579599)) (node (lf 3359035) (lf 11006705700) (lf 3359035) (lf 3359035))) (node (node (lf 86441664369572614550798358) (lf 11543085086) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8412634141899923931268) (lf 1008923978100293710) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958059) (lf 108861046964236) (lf 1958059) (lf 1958059)) (node (lf 3219847) (lf 122060286967896) (lf 3219847) (lf 3219847)))) (node (node (node (lf 598033) (lf 963865983540641797) (lf 598033) (lf 598033)) (node (lf 97318390292621) (lf 95669054717996) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092016033906830) (lf 16845488142) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121131109) (lf 7231871355800711905300) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456911) (lf 1026922978682372154) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 1080980470479323182) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1022439172210409508) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 90170288537626) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 1144031962022789206) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 1144050653250650166) (lf 4094074925) (lf 4094074925)) (node (lf 1876195) (lf 124809468772446) (lf 1876195) (lf 1876195)) (node (lf 3457359) (lf 11140923430) (lf 3457359) (lf 3457359))) (node (node (lf 1351717) (lf 98959670804510) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 16644735096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177901) (lf 675618013457858574) (lf 16175177901) (lf 16175177901)) (lf 113258757996549)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804573214) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 783718705347707014) (lf 112162668757022) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893214411) (lf 17047486590) (lf 13893214411) (lf 13893214411)) (node (lf 16040911055) (lf 7305658328797149446158) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 116560313229364) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 13691617324) (lf 97318524510351) (lf 97318524510351)) (node (lf 8855446076609906966728) (lf 124804636573718) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7986798679) (lf 8191291198819703324692) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 126457528508518) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296204436) (lf 1144013269854765108) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709622509769) (lf 124806381764656) (lf 123709622509769) (lf 123709622509769)) (node (lf 3490079) (lf 118757591285786) (lf 3490079) (lf 3490079))) (node (node (lf 270357) (lf 1035953267547095140) (lf 270357) (lf 270357)) (node (lf 12819308721) (lf 1026943872825851962) (lf 12819308721) (lf 12819308721)) (node (lf 135805189808295) (lf 7010438364923710062604) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424613) (lf 8191291218610912624696) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1089541) (lf 94566925910060) (lf 1089541) (lf 1089541)) (node (lf 11342766245) (lf 1117005965339246622) (lf 11342766245) (lf 11342766245)) (node (lf 1062963875027697804) (lf 9372063008604333998182) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507124990128) (lf 108861181181966) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 918813498284261508) (lf 1144013270459334708) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62125695688749) (lf 9371756733043346669614) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704738771141) (lf 1022425977399590938) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641107641) (lf 90170020102166) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 84023517546404981246148614) (lf 1080977169327194190) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511308765289616048152) (lf 9150611980239078457396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9150593986187843141784) (lf 1859644) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3178801) (lf 747687702123823140) (lf 3178801) (lf 3178801))) (node (node (lf 52229017165839) (lf 1144046255204073477) (lf 52229017165839) (lf 52229017165839)) (node (lf 14161600707) (lf 16107798640) (lf 14161600707) (lf 14161600707)) (node (lf 892971) (lf 747674507984289804) (lf 892971) (lf 892971)) (node (lf 3457393) (lf 118760007204926) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1368199) (lf 810743599364210734) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 131956428636190) (lf 12550791339) (lf 12550791339)) (node (lf 114912858267791) (lf 15234859020) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023651) (lf 693635713455046676) (lf 2023651) (lf 2023651))) (node (node (lf 1140973581) (lf 136347495350277) (lf 1140973581) (lf 1140973581)) (node (lf 16174686377) (lf 8855274920576303972398) (lf 16174686377) (lf 16174686377)) (node (lf 47834326425623) (lf 1022435873407041568) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310257855) (lf 891795196571336726) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5973155865) (lf 139652204838917) (lf 5973155865) (lf 5973155865)) (node (lf 105015911211163) (lf 131955623329846) (lf 105015911211163) (lf 105015911211163)) (node (lf 139652943757518) (lf 1022439174492110918) (lf 139652943757518) (lf 139652943757518)) (node (lf 3522875) (lf 7674674288259443916838) (lf 3522875) (lf 3522875))) (node (node (lf 1297054836638023696) (lf 810743593928343582) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 56630151028807) (lf 131955220676686) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056363) (lf 9396092940) (lf 2056363) (lf 2056363)) (lf 3441021))) (node (node (node (lf 1253511) (lf 123156980342830) (lf 1253511) (lf 1253511)) (node (lf 130304007577741) (lf 918833291573231660) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513271052884049936) (lf 1022407285298987028) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 7852564533) (lf 96766955749396) (lf 7852564533) (lf 7852564533))) (node (node (lf 14026940557) (lf 1116994970222804997) (lf 14026940557) (lf 14026940557)) (node (lf 33538661720085) (lf 131953073193006) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116066455) (lf 1022413883576811558) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326217) (lf 91269800181786) (lf 3326217) (lf 3326217))) (node (node (lf 12483518610) (lf 15301910628) (lf 12483518610) (lf 12483518610)) (node (lf 1564735) (lf 8855364999165921312826) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 2056296) (lf 1876069) (lf 1876069)) (node (lf 3260753) (lf 104465416306736) (lf 3260753) (lf 3260753))) (node (node (lf 99517413499043) (lf 963869282075574302) (lf 99517413499043) (lf 99517413499043)) (node (lf 4899528773) (lf 1117018066141511780) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 82472901722126) (lf 1957999) (lf 1957999)) (lf 131950455947269)))) (node (node (node (node (lf 1597573) (lf 125353386082334) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 12482723870) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893197963) (lf 131956831289446) (lf 13893197963) (lf 13893197963)) (node (lf 16040714415) (lf 7305739393590442262542) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403045515) (lf 1026919680013271092) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155279) (lf 1117009267364134956) (lf 105015240155279) (lf 105015240155279)) (node (lf 8855446076609906933904) (lf 1022435872735952918) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712130791) (lf 5903651740395191353366) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136283283) (lf 136353133158520) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 8412553066105004310580) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043033) (lf 124806918275128) (lf 136903762043033) (lf 136903762043033)) (node (lf 3162407) (lf 96767761055776) (lf 3162407) (lf 3162407))) (node (node (lf 4093812749) (lf 1117018059967332357) (lf 4093812749) (lf 4093812749)) (node (lf 104465954111648) (lf 9372026955618059157562) (lf 104465954111648) (lf 104465954111648)) (node (lf 9076870067985174806694) (lf 7010456379322219577356) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408231) (lf 936853181466918972) (lf 3408231) (lf 3408231)))) (node (node (node (lf 565253) (lf 116559776358444) (lf 565253) (lf 565253)) (node (lf 12416524453) (lf 14362001438) (lf 12416524453) (lf 12416524453)) (node (lf 52232238784583) (lf 1022401787203895308) (lf 52232238784583) (lf 52232238784583)) (node (lf 132506990543024) (lf 9530310670) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 43433863667727) (lf 13691297846) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524526761) (lf 11677384750) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098997070630109380) (lf 1130525562596212762) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1121531563521802424) (lf 91269531746326) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 963853893275631750) (lf 117661972340822) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 136901614280873) (lf 9371981916323250487348) (lf 136901614280873) (lf 136901614280873)) (node (lf 52232641437727) (lf 1022435875420307518) (lf 52232641437727) (lf 52232641437727)) (node (lf 3473717) (lf 96768029491236) (lf 3473717) (lf 3473717))) (node (node (lf 52228882915351) (lf 1144050653250650119) (lf 52228882915351) (lf 52228882915351)) (node (lf 11953940559313576148996) (lf 1117018065604640868) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958125) (lf 96766418878476) (lf 1958125) (lf 1958125)) (node (lf 3473779) (lf 118760409858116) (lf 3473779) (lf 3473779)))) (node (node (node (lf 335879) (lf 837765197128482862) (lf 335879) (lf 335879)) (node (lf 1417261) (lf 1144039658134208542) (lf 1417261) (lf 1417261)) (node (lf 122609439694991) (lf 1022405085873045518) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056403) (lf 720657308266528788) (lf 2056403) (lf 2056403))) (node (node (lf 2214731789) (lf 112162669371450) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 13691633710) (lf 3959857203) (lf 3959857203)) (node (lf 122610110882003) (lf 15235022880) (lf 122610110882003) (lf 122610110882003)) (node (lf 1148555360443547838) (lf 118757322850326) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14563877015) (lf 14362402902) (lf 14563877015) (lf 14563877015)) (node (lf 1126002723126591642) (lf 16643981366) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709622460577) (lf 1022435876628267088) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227973) (lf 11140562982) (lf 3227973) (lf 3227973))) (node (node (lf 1335331) (lf 116559909863454) (lf 1335331) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 1026938377012543574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194661) (lf 6124985643284297842702) (lf 7584194661) (lf 7584194661)) (lf 3383707))) (node (node (node (lf 1253509) (lf 1080959577006932014) (lf 1253509) (lf 1253509)) (node (lf 8707655931444491223180) (lf 9371756731943835041836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573321) (lf 124804502355988) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443547861) (lf 7969822183543728963604) (lf 16443547861) (lf 16443547861))) (node (node (lf 1204243) (lf 113263388508165) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 8486529190285791756334) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 1022424878693253158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260687) (lf 828746997858500634) (lf 3260687) (lf 3260687))) (node (node (lf 2214813717) (lf 16107217008) (lf 2214813717) (lf 2214813717)) (node (lf 34638576082975) (lf 1026937275756085306) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076771388835266596) (lf 78074720927756) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178841) (lf 118759067680816) (lf 3178841) (lf 3178841))) (node (node (lf 125906229502117) (lf 1035926877187244062) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416069) (lf 1144040763417411686) (lf 5436416069) (lf 5436416069)) (node (lf 7584210991) (lf 7010456380421731205134) (lf 7584210991) (lf 7584210991)) (lf 95666437472286))))) (node (node (node (node (node (lf 155655) (lf 102263507337246) (lf 155655) (lf 155655)) (node (lf 8412526040113757855876) (lf 117653515976734) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047159881) (lf 131955757547606) (lf 7047159881) (lf 7047159881)) (node (lf 8523735087) (lf 8191075022739054264334) (lf 8523735087) (lf 8523735087))) (node (node (lf 1646737) (lf 1144009971790233646) (lf 1646737) (lf 1646737)) (node (lf 34637904994343) (lf 954865387127128108) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085556937) (lf 124804502716436) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523817079) (lf 8191210134026410508308) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 117661435486294) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 9150620984139798331438) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691900403601495359512) (lf 124805710676006) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3162391) (lf 10335256602) (lf 3162391) (lf 3162391))) (node (node (lf 4093861909) (lf 17046757502) (lf 4093861909) (lf 4093861909)) (node (lf 69823216672799) (lf 8855401027962940342330) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003074083391570215076) (lf 8191020978444014092300) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342681) (lf 936849882932019256) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1204363) (lf 136347495153669) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 113263388508190) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323589) (lf 1035953273654001764) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510992464) (lf 999877188910546958) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7453250302387237781643) (lf 1080962875541815348) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 9371981911925203976236) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 1130491477735243802) (lf 14295916691) (lf 14295916691)) (node (lf 1144050661371723990) (lf 720658407778156566) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 954862087049461892) (lf 963883579015348302) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730988573316399126) (lf 14228553780) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136903762026649) (lf 15235219512) (lf 136903762026649) (lf 136903762026649)) (node (lf 3440941) (lf 10737909792) (lf 3440941) (lf 3440941))) (node (node (lf 18144022454287) (lf 1144039658604183652) (lf 18144022454287) (lf 18144022454287)) (node (lf 12349472928) (lf 125358554316900) (lf 12349472928) (lf 12349472928)) (node (lf 66527500754985) (lf 7010483400919983849484) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260777) (lf 13288128572) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1105927) (lf 1035922481221517356) (lf 1105927) (lf 1105927)) (node (lf 3959791659) (lf 15301640222) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929432590) (lf 124803965485068) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13651122103079349665842) (lf 8191029990041315360788) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 113811198697611) (lf 1089590) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879702673) (lf 918836590242381870) (lf 11879702673) (lf 11879702673)) (node (lf 1098997070629994644) (lf 1022408385615937568) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 208914994790460) (lf 855766396733718550) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 3825410071) (lf 125358553464837) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 123157785034806) (lf 1531963) (lf 1531963)) (node (lf 123710025162959) (lf 1022425980218163268) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211577) (lf 11006345252) (lf 3211577) (lf 3211577))) (node (node (lf 52228882882575) (lf 837764092583575582) (lf 52228882882575) (lf 52228882882575)) (node (lf 125908377215173) (lf 1144050658485190776) (lf 125908377215173) (lf 125908377215173)) (node (lf 1958115) (lf 9395732492) (lf 1958115) (lf 1958115)) (node (lf 3424633) (lf 13288407110) (lf 3424633) (lf 3424633)))) (node (node (node (lf 598021) (lf 116559909863429) (lf 598021) (lf 598021)) (node (lf 90673421238059478307651620) (lf 6641611587432091074604) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781587041621250719886) (lf 1130525561790906382) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9224480056518695862450) (lf 7674584206371291693076) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436219409) (lf 12483354682) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 9371873826633658515502) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 1022421580024102948) (lf 135804250415303) (lf 135804250415303)) (node (lf 3482023) (lf 8191075029336124031002) (lf 3482023) (lf 3482023))) (node (node (lf 14563942553) (lf 1080981565829988357) (lf 14563942553) (lf 14563942553)) (node (lf 4094124077) (lf 1117019159478976566) (lf 4094124077) (lf 4094124077)) (node (lf 123709555343520) (lf 124809066119256) (lf 123709555343520) (lf 123709555343520)) (node (lf 3260743) (lf 114360350015526) (lf 3260743) (lf 3260743))) (node (node (lf 11476983971) (lf 1080959575597105182) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 15302557796) (lf 127008023109831) (lf 127008023109831)) (node (lf 892973) (lf 5682272792713718054926) (lf 892973) (lf 892973)) (lf 3539327)))) (node (node (node (node (lf 548875) (lf 14228168734) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 126450682740766) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 15436873830) (lf 14027399365) (lf 14027399365)) (node (lf 16175194319) (lf 90169483231246) (lf 16175194319) (lf 16175194319))) (node (node (lf 7379454317793767374980) (lf 112162266054661) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169894) (lf 8855274919476792344620) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178579089) (lf 1022408384944848918) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800679) (lf 107762072190996) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 125358016864356) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319124) (lf 837768490630168628) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311441764553) (lf 1022425978875985968) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293463) (lf 8191246166121964421146) (lf 3293463) (lf 3293463))) (node (node (lf 499739) (lf 131956428808304) (lf 499739) (lf 499739)) (node (lf 17114325167) (lf 131953878499386) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798886) (lf 5903633720499123699724) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3514795) (lf 7674737348549831868472) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 139647037456414) (lf 1597587) (lf 1597587)) (node (lf 3825606697) (lf 13825064990) (lf 3825606697) (lf 3825606697)) (node (lf 1062963875027697860) (lf 9372026978707803340900) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507191877809) (lf 104463134605326) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 112711552835723) (lf 1116991671687872519) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651726) (lf 98967723868206) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311307530437) (lf 124804905009178) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872496543863466164280) (lf 87970996813846) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 47832447049751) (lf 1026933973798649934) (lf 47832447049751) (lf 47832447049751)) (node (lf 11511025036863824265240) (lf 1080987067951743028) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8265118743802991411352) (lf 124808529051708) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3408175) (lf 118757993938976) (lf 3408175) (lf 3408175))) (node (node (lf 34636831121431) (lf 1117019160351539302) (lf 34636831121431) (lf 34636831121431)) (node (lf 13624713411) (lf 1035945575730430038) (lf 13624713411) (lf 13624713411)) (node (lf 108807751456828358694338600) (lf 6125057699778824273932) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375473) (lf 852028) (lf 3375473) (lf 3375473)))) (node (node (node (lf 581639) (lf 1116987274514333740) (lf 581639) (lf 581639)) (node (lf 12550774955) (lf 17046683678) (lf 12550774955) (lf 12550774955)) (node (lf 114912858300559) (lf 1022435872064864268) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007251) (lf 693635710502256660) (lf 2007251) (lf 2007251))) (node (node (lf 927837190414786694) (lf 126452763508790) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879686289) (lf 102266258800686) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 1022421579755667488) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884563509310) (lf 8191210135125922136086) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5972893717) (lf 131955623501936) (lf 5972893717) (lf 5972893717)) (node (lf 11584834533905444192282) (lf 13825065014) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123160269340878) (lf 16845930564) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391803) (lf 96768163708966) (lf 3391803) (lf 3391803))) (node (node (lf 86441664369572614550798350) (lf 123156845395998) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8412670170696942895236) (lf 15034073166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859787) (lf 114358605185036) (lf 1859787) (lf 1859787)) (node (lf 3375485) (lf 14496366680) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79791760605869320014184452) (lf 963865986695086126) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 9371729710346070769708) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1022399588717477908) (lf 1712209) (lf 1712209)) (node (lf 8121131061) (lf 7305658332095684329492) (lf 8121131061) (lf 8121131061))) (node (node (lf 14026940559) (lf 1035930177802911802) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286629) (lf 1117009267498352686) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653068487) (lf 124805576458276) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227913) (lf 747682204565684250) (lf 3227913) (lf 3227913))) (node (node (lf 3959676955) (lf 1144031962157006934) (lf 3959676955) (lf 3959676955)) (node (lf 4094074925) (lf 116561924276282) (lf 4094074925) (lf 4094074925)) (node (lf 1892579) (lf 15235530846) (lf 1892579) (lf 1892579)) (node (lf 3178833) (lf 101166881374256) (lf 3178833) (lf 3178833))) (node (node (lf 55528357437477) (lf 837768490630152222) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489772093574) (lf 17047388286) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15906676941) (lf 7010438366023221690382) (lf 15906676941) (lf 15906676941)) (lf 14228185093)))) (node (node (node (node (lf 1138821) (lf 1089566) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 927843783054671902) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980291) (lf 126459138850916) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 91268994875406) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 963869282075574277) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155303) (lf 123158993928236) (lf 105015240155303) (lf 105015240155303)) (node (lf 8265082710607389065360) (lf 1130507970141470742) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7986798647) (lf 114359142055956) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182836929063844724740) (lf 131955086631024) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 7600896326860307644468) (lf 34638441930791) (lf 34638441930791)) (node (lf 136904298930391) (lf 15235153968) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522847) (lf 122056126218266) (lf 3522847) (lf 3522847))) (node (node (lf 4093911053) (lf 1035953267681312868) (lf 4093911053) (lf 4093911053)) (node (lf 12819308705) (lf 1080987068354396218) (lf 12819308705) (lf 12819308705)) (node (lf 1108016365720846534) (lf 82472767504396) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457381) (lf 114361557975096) (lf 3457381) (lf 3457381)))) (node (node (node (lf 106501) (lf 94567060127788) (lf 106501) (lf 106501)) (node (lf 11879653543) (lf 1144027563506122782) (lf 11879653543) (lf 11879653543)) (node (lf 1062962225558880396) (lf 1022395190134030348) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1085498367919390896) (lf 114358739402766) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 918828891447050372) (lf 102263507337270) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215841098488869093392) (lf 837765192095285294) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307415701) (lf 1022431474957811738) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905708437720) (lf 747680005542428694) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 118207768879251) (lf 1117005965339246597) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622761) (lf 9371972909123995729972) (lf 12416622761) (lf 12416622761)) (node (lf 9150593986187708924056) (lf 2056252) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3309873) (lf 7010510435711887654948) (lf 3309873) (lf 3309873))) (node (node (lf 52231030448159) (lf 1144046255673950320) (lf 52231030448159) (lf 52231030448159)) (node (lf 8338874188302428700867) (lf 16644669560) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909355) (lf 7010510422517748121612) (lf 909355) (lf 909355)) (node (lf 3482023) (lf 122058542137406) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1630343) (lf 95661135872005) (lf 1630343) (lf 1630343)) (node (lf 11745452171) (lf 139653010145310) (lf 11745452171) (lf 11745452171)) (node (lf 131406606508239) (lf 1022399588314824718) (lf 131406606508239) (lf 131406606508239)) (node (lf 2023635) (lf 84672327663636) (lf 2023635) (lf 2023635))) (node (node (lf 2214731791) (lf 136348368306230) (lf 2214731791) (lf 2214731791)) (node (lf 16174686353) (lf 9150422825756193669166) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 1022439171941974048) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203773386943) (lf 108861718052886) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10268893333) (lf 139652204896382) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078634) (lf 1117010363385823286) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025179345) (lf 124807858159686) (lf 123710025179345) (lf 123710025179345)) (node (lf 3350935) (lf 101166210285606) (lf 3350935) (lf 3350935))) (node (node (lf 15100813465) (lf 95661135872030) (lf 15100813465) (lf 15100813465)) (node (lf 56630687948871) (lf 136353267253326) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 5534689832924518449166) (lf 1663147) (lf 1663147)) (lf 3473789))) (node (node (node (lf 1384583) (lf 1026916381478387758) (lf 1384583) (lf 1384583)) (node (lf 130303739076749) (lf 7896017206044386557996) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573325) (lf 1022408384810631188) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712114405) (lf 828743699323617300) (lf 16712114405) (lf 16712114405))) (node (node (lf 11879587985) (lf 1116994971095728186) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 136351119769646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571270) (lf 1022418281623388198) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195149) (lf 792718200839471130) (lf 3195149) (lf 3195149))) (node (node (lf 12483518602) (lf 15301927012) (lf 12483518602) (lf 12483518602)) (node (lf 34638576148527) (lf 9150512904345811009594) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731139018789) (lf 5903597691702104670220) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342673) (lf 107763951239216) (lf 3342673) (lf 3342673))) (node (node (lf 99517413531813) (lf 12080021534) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 1144039663905783908) (lf 5436416071) (lf 5436416071)) (node (lf 7584211047) (lf 5903651735997144842254) (lf 7584211047) (lf 7584211047)) (lf 136348368306183)))) (node (node (node (node (lf 1138823) (lf 126452763508766) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 123157785034782) (lf 1384489) (lf 1384489)) (node (lf 927853687049044106) (lf 139653412798566) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9372026984762097385646) (lf 7674674275065304383502) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11476787339) (lf 1026919677798285319) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221903) (lf 125355869110316) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855446076609772716176) (lf 1022439171270885398) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16712130775) (lf 693636810013884438) (lf 16712130775) (lf 16712130775))) (node (node (lf 117110136316053) (lf 139651667968005) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855654) (lf 8855274923874838855732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622493385) (lf 1022421581366280248) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227943) (lf 7969822190140798730272) (lf 3227943) (lf 3227943))) (node (node (lf 172045) (lf 1117018060839911524) (lf 172045) (lf 172045)) (node (lf 12752191664) (lf 9372062984415078187066) (lf 12752191664) (lf 12752191664)) (node (lf 62129454243941) (lf 8191048000041778364428) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424615) (lf 972881979022753852) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1155205) (lf 963864884028997637) (lf 1155205) (lf 1155205)) (node (lf 12416589993) (lf 123159664312350) (lf 12416589993) (lf 12416589993)) (node (lf 44535523106831) (lf 1022405085738827788) (lf 44535523106831) (lf 44535523106831)) (node (lf 974965) (lf 5903633724897170210836) (lf 974965) (lf 974965))) (node (node (lf 81604190059559036492267526) (lf 14227521541) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879702701) (lf 123156979695662) (lf 11879702701) (lf 11879702701)) (node (lf 972894631594852500) (lf 124804905369626) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136905708208312) (lf 96767089967126) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 117657945956486) (lf 1736709) (lf 117657945956486) (lf 117657945956486)) (node (lf 136901614280857) (lf 9150666023434607001652) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825364418591) (lf 1022439173955239998) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522869) (lf 7674674287159932289060) (lf 3522869) (lf 3522869))) (node (node (lf 34636696870927) (lf 1144050653854679160) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459221259681832964) (lf 1144039663368912996) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1941731) (lf 828739301277106188) (lf 1941731) (lf 1941731)) (node (lf 3539315) (lf 122058944790596) (lf 3539315) (lf 3539315)))) (node (node (node (lf 598023) (lf 837765197262700590) (lf 598023) (lf 598023)) (node (lf 33538393350181) (lf 1080990361923141662) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609439662223) (lf 1022413881966198798) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056371) (lf 7010483405318030360596) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 927843786745823290) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 123158993944622) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 16845635616) (lf 119311441748167) (lf 119311441748167)) (node (lf 1148555359906676926) (lf 122055857782806) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10805780629) (lf 123159664697430) (lf 10805780629) (lf 10805780629)) (node (lf 9224227823600260169882) (lf 17046683702) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709958062288) (lf 1022439175163199568) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260741) (lf 7231979452087373643814) (lf 3260741) (lf 3260741))) (node (node (lf 2617548835) (lf 11677319198) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 1035945576267300950) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 925805) (lf 7010429358823966933006) (lf 925805) (lf 925805)) (lf 3408255))) (node (node (node (lf 1384581) (lf 1080959575597105159) (lf 1384581) (lf 1384581)) (node (lf 1062946280693907596) (lf 837764092583657516) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178595529) (lf 1022425976996937748) (lf 132505178595529) (lf 132505178595529)) (node (lf 16443547829) (lf 101165002326036) (lf 16443547829) (lf 16443547829))) (node (node (lf 1543675923) (lf 113263388958798) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 8855464071760653877294) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061472918) (lf 1022425978204897318) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293455) (lf 8191183115727181119514) (lf 3293455) (lf 3293455))) (node (node (lf 2214813709) (lf 16107233392) (lf 2214813709) (lf 2214813709)) (node (lf 69823216705583) (lf 1080980471284629562) (lf 69823216705583) (lf 69823216705583)) (node (lf 1099008066820260036) (lf 5682263784414951669772) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211609) (lf 122057602613296) (lf 3211609) (lf 3211609))) (node (node (lf 6641602578041397330052) (lf 1080962874132037662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286981) (lf 1117024663211278448) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 8191048001141289992206) (lf 8523735143) (lf 8523735143)) (lf 95666571690014))))) (node (node (node (node (node (lf 548871) (lf 102263641554974) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 442398) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 136353804124246) (lf 13490512069) (lf 13490512069)) (node (lf 7449731119) (lf 87970459942926) (lf 7449731119) (lf 7449731119))) (node (node (lf 1384601) (lf 1144009971924451374) (lf 1384601) (lf 1384601)) (node (lf 26941189316623) (lf 7896044227642150830124) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178579145) (lf 15234924564) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121147495) (lf 104463537258516) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 1671173) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 9371981913024715604014) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691900403601495359512) (lf 15235072038) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3211543) (lf 8191210137324945391642) (lf 3211543) (lf 3211543))) (node (node (lf 221205) (lf 125359359058020) (lf 221205) (lf 221205)) (node (lf 69823216607263) (lf 9150548933142830039098) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892455) (lf 666609717644263436) (lf 1892455) (lf 1892455)) (node (lf 3244383) (lf 12348522552) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1335435) (lf 136348368306206) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 1671198) (lf 3288670245) (lf 3288670245)) (node (lf 114912724033677) (lf 1080989269927788644) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992432) (lf 78072305385486) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1155085) (lf 1080962875676033076) (lf 1155085) (lf 1155085)) (node (lf 7010555477762724118670) (lf 9372026947921477763116) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 1022407285701640218) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 7010483406417541988374) (lf 2039929) (lf 2039929))) (node (node (lf 954862087250813060) (lf 13825515598) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1515577) (lf 131953475846196) (lf 1515577) (lf 1515577)) (node (lf 136904298930377) (lf 16845832248) (lf 136904298930377) (lf 136904298930377)) (node (lf 3457325) (lf 8191210140623480274976) (lf 3457325) (lf 3457325))) (node (node (lf 34636831121435) (lf 1144039658738401380) (lf 34636831121435) (lf 34636831121435)) (node (lf 1597507) (lf 126458065944678) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 8191075021639542636556) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391851) (lf 13959299132) (lf 3391851) (lf 3391851)))) (node (node (node (lf 122887) (lf 1035922481355735084) (lf 122887) (lf 122887)) (node (lf 3959808043) (lf 15435874334) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644899552838074382) (lf 1022421578413490188) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023669) (lf 82473304375316) (lf 2023669) (lf 2023669))) (node (node (lf 783705509597364358) (lf 15033475126) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16174686383) (lf 7600896323561772761134) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 1022413883174158368) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 999881586957058070) (lf 2089087) (lf 2089087))) (node (node (lf 5972893719) (lf 125358553735268) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399003) (lf 1116994970222805046) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202833862871) (lf 1022431477776384068) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277113) (lf 104464611000356) (lf 3277113) (lf 3277113))) (node (node (lf 52231030431767) (lf 112161729118238) (lf 52231030431767) (lf 52231030431767)) (node (lf 125908377247941) (lf 14228766798) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056431) (lf 8191210129628363997196) (lf 2056431) (lf 2056431)) (node (lf 3449251) (lf 122059750096976) (lf 3449251) (lf 3449251)))) (node (node (node (lf 204817) (lf 116559910576174) (lf 204817) (lf 204817)) (node (lf 90673421238057828838834188) (lf 6862972516317008347180) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092566125297806) (lf 124804100063246) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 6789149498030877360148) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 123157785649210) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 14228504622) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 1022425978070679588) (lf 119311441649815) (lf 119311441649815)) (node (lf 3383707) (lf 720660609754202138) (lf 3383707) (lf 3383707))) (node (node (lf 14564139161) (lf 1080981567239487574) (lf 14564139161) (lf 14564139161)) (node (lf 4094124077) (lf 1144040757645852726) (lf 4094124077) (lf 4094124077)) (node (lf 827491) (lf 15235481688) (lf 827491) (lf 827491)) (node (lf 3293511) (lf 118758396592166) (lf 3293511) (lf 3293511))) (node (node (lf 12013854883) (lf 1116988373152940062) (lf 12013854883) (lf 12013854883)) (node (lf 7896134315035445444742) (lf 15436775526) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175177957) (lf 5903633721598635327502) (lf 16175177957) (lf 16175177957)) (lf 98965106622469)))) (node (node (node (node (lf 286739) (lf 117653515780101) (lf 286739) (lf 286739)) (node (lf 88859811120682653817520134) (lf 136347495350302) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 16107962480) (lf 14564270277) (lf 14564270277)) (node (lf 16175194287) (lf 747675607495917582) (lf 16175194287) (lf 16175194287))) (node (node (lf 1006739467) (lf 112162266718260) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 9150422824656682041388) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132506252353737) (lf 1022413882503069718) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523800663) (lf 8191246162823429537812) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 125358016880740) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 116560312582196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043093) (lf 1022431476434206768) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326231) (lf 8191291202118238208026) (lf 3326231) (lf 3326231))) (node (node (lf 2214764557) (lf 139653010202750) (lf 2214764557) (lf 2214764557)) (node (lf 140200551866543) (lf 136351925076026) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563297027211302) (lf 6124994649384040972300) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375461) (lf 8191246182614638837816) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597603) (lf 783720902088310828) (lf 1597603) (lf 1597603)) (node (lf 7046832169) (lf 1026933971449659422) (lf 7046832169) (lf 7046832169)) (node (lf 936861435992506508) (lf 9372063007504822370404) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507057660081) (lf 107761669537806) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 112711552868493) (lf 1144013269854748677) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715618958) (lf 8855247898978539700270) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307530389) (lf 1022421579353014298) (lf 119311307530389) (lf 119311307530389)) (node (lf 13872496543863466033208) (lf 6125057705276382412822) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 84022336846697872777953286) (lf 1080977167783411717) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 94300641405253634983526424) (lf 8486529193584326639668) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9150593986187843240088) (lf 124809468690492) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3440943) (lf 122056528871456) (lf 3440943) (lf 3440943))) (node (node (lf 52229017165847) (lf 1144040758115811430) (lf 52229017165847) (lf 52229017165847)) (node (lf 14161584323) (lf 1835212) (lf 14161584323) (lf 14161584323)) (node (lf 108807751488355205353373736) (lf 7231862344203410636812) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408241) (lf 108864402407486) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1171591) (lf 1144008872278605868) (lf 1171591) (lf 1171591)) (node (lf 11611234443) (lf 125359358771230) (lf 11611234443) (lf 11611234443)) (node (lf 122609573945543) (lf 1022439170599796748) (lf 122609573945543) (lf 122609573945543)) (node (lf 2007219) (lf 7010456383720266088468) (lf 2007219) (lf 2007219))) (node (node (lf 927837190347636870) (lf 126452897726518) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16174686381) (lf 1008908582789791790) (lf 16174686381) (lf 16174686381)) (node (lf 52232775720983) (lf 1022424878290599968) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884026638398) (lf 104463671476246) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 3825475609) (lf 136353669906437) (lf 3825475609) (lf 3825475609)) (node (lf 105015911276715) (lf 1144027563506122806) (lf 105015911276715) (lf 105015911276715)) (node (lf 139653010940118) (lf 1022431477910601798) (lf 139653010940118) (lf 139653010940118)) (node (lf 3440955) (lf 828753594928267302) (lf 3440955) (lf 3440955))) (node (node (lf 86441664369572064459407374) (lf 1035922479140667422) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670172895966150788) (lf 125358150811726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859755) (lf 118756651761676) (lf 1859755) (lf 1859755)) (node (lf 3391869) (lf 14899019870) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1106053) (lf 963865986829303854) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 810742494550982700) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434513) (lf 1022401787740766228) (lf 62127843434513) (lf 62127843434513)) (node (lf 958565) (lf 91269397528596) (lf 958565) (lf 958565))) (node (node (lf 10805715085) (lf 1035930177937129530) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286613) (lf 15033810990) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976533143) (lf 15235055652) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260681) (lf 7010510430214329516058) (lf 3260681) (lf 3260681))) (node (node (lf 102264984453258) (lf 1835141) (lf 102264984453258) (lf 102264984453258)) (node (lf 499765) (lf 123158994042938) (lf 499765) (lf 499765)) (node (lf 1859779) (lf 16846143582) (lf 1859779) (lf 1859779)) (node (lf 3211601) (lf 855780690384879664) (lf 3211601) (lf 3211601))) (node (node (lf 55528894341157) (lf 112162266054686) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 1035953272848695396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676909) (lf 7305586271203111387150) (lf 15906676909) (lf 15906676909)) (lf 125353386082309)))) (node (node (node (node (lf 1204357) (lf 1105950) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 116560715268126) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 131956697071716) (lf 13758980235) (lf 13758980235)) (node (lf 17114718415) (lf 96766553096206) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476770955) (lf 12080685108) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 1080976072298594348) (lf 97318524477583) (lf 97318524477583)) (node (lf 8855378520966094717072) (lf 1022425977131155478) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7986667575) (lf 122055723565076) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516071190675) (lf 136353133035525) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638441930775) (lf 102266661453876) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709622509721) (lf 16845766704) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244321) (lf 10335617050) (lf 3244321) (lf 3244321))) (node (node (lf 270349) (lf 1080989263820882020) (lf 270349) (lf 270349)) (node (lf 12819243169) (lf 1144037463137697850) (lf 12819243169) (lf 12819243169)) (node (lf 1108016365720846502) (lf 5903651734897633214476) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539301) (lf 118759604551736) (lf 3539301) (lf 3539301)))) (node (node (node (lf 172037) (lf 837764097616855084) (lf 172037) (lf 172037)) (node (lf 12416524455) (lf 1736734) (lf 12416524455) (lf 12416524455)) (node (lf 1062963875027648652) (lf 1022398488668962828) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1085498367919390896) (lf 118756785979406) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 918828891648401540) (lf 102263641554998) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11216124826914795094032) (lf 927837185984872494) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134704738771093) (lf 1022435873004388378) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905708437688) (lf 7305658333195195957270) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 83573018345606) (lf 1117005965339246599) (lf 83573018345606) (lf 83573018345606)) (node (lf 12416622745) (lf 8855473082258443518004) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 1022425979815510078) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 7305658340891777351716) (lf 3375413) (lf 3375413))) (node (node (lf 17044242358287) (lf 1144050653250650117) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 1035953272311824484) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 7231871351402665394188) (lf 614443) (lf 614443)) (node (lf 3359091) (lf 12751536190) (lf 3359091) (lf 3359091)))) (node (node (node (lf 139271) (lf 95666437537838) (lf 139271) (lf 139271)) (node (lf 12550758563) (lf 1035953265466703902) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945487) (lf 1022401787338113038) (lf 122609573945487) (lf 122609573945487)) (node (lf 2023603) (lf 6125039689778361270292) (lf 2023603) (lf 2023603))) (node (node (lf 3288473615) (lf 139646903238710) (lf 3288473615) (lf 3288473615)) (node (lf 8855234388183685070992) (lf 9371783754641110941742) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215052822) (lf 1130525562998865952) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1148555360443678942) (lf 8191291199919214952470) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10805780631) (lf 14362001413) (lf 10805780631) (lf 10805780631)) (node (lf 1126004372998078618) (lf 1835062) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025179297) (lf 15235334214) (lf 123710025179297) (lf 123710025179297)) (node (lf 3547567) (lf 855775192826740774) (lf 3547567) (lf 3547567))) (node (node (lf 15100813457) (lf 837765192095219742) (lf 15100813457) (lf 15100813457)) (node (lf 98530627489893313900199942) (lf 139651802185806) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023323630321834) (lf 5682263785514463297550) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539325))) (node (node (node (lf 1646727) (lf 1035923580733145134) (lf 1646727) (lf 1646727)) (node (lf 792728653582860428) (lf 98967589650476) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178595533) (lf 1022413882368851988) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712114389) (lf 7010591491709087449108) (lf 16712114389) (lf 16712114389))) (node (node (lf 14027071633) (lf 1144016568860000314) (lf 14027071633) (lf 14027071633)) (node (lf 93091568007182266614972436) (lf 139649654702126) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8191327264458147414166) (lf 124805710315558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162383) (lf 7010555466210603302938) (lf 3162383) (lf 3162383))) (node (node (lf 102264984453258) (lf 15435874309) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638576148511) (lf 14228602938) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678076773038304280644) (lf 6124958620587021942796) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424599) (lf 108863462883376) (lf 3424599) (lf 3424599))) (node (node (lf 125905692598437) (lf 123157382332446) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286983) (lf 1080990368634110054) (lf 5973286983) (lf 5973286983)) (node (lf 8523751535) (lf 6125012664882062114830) (lf 8523751535) (lf 8523751535)) (lf 139647037456389)))) (node (node (node (node (lf 1204359) (lf 126452897726494) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 1080966172666970142) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082885) (lf 136355548954736) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 8191183109130111352846) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 1026919680147488820) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904783) (lf 131952938975276) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 124804636934166) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 7010456384819777716246) (lf 17114783975) (lf 17114783975))) (node (node (lf 810731505810817156) (lf 139651668025470) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 9371783757939645825076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136904298930389) (lf 1022425979412856888) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260711) (lf 101165807632416) (lf 3260711) (lf 3260711))) (node (node (lf 499733) (lf 1117018059967332359) (lf 499733) (lf 499733)) (node (lf 12752191648) (lf 13826097230) (lf 12752191648) (lf 12752191648)) (node (lf 66527500755045) (lf 693631315408535564) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457383) (lf 104460584468540) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1220741) (lf 963864887317676076) (lf 1220741) (lf 1220741)) (node (lf 828759099802173604) (lf 1035945568885194782) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 52232238784527) (lf 1022407284762116108) (lf 52232238784527) (lf 52232238784527)) (node (lf 958515) (lf 6124994653782087483412) (lf 958515) (lf 958515))) (node (node (lf 81605370651179753903570950) (lf 14228168758) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524526737) (lf 1035923578652377134) (lf 97318524526737) (lf 97318524526737)) (node (lf 1098997070630109332) (lf 15234973722) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905573990584) (lf 828744798835245078) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 117657878806662) (lf 1736837) (lf 117657878806662) (lf 117657878806662)) (node (lf 16711622825) (lf 9372026952319524274228) (lf 16711622825) (lf 16711622825)) (node (lf 69825364353055) (lf 1130525565012131902) (lf 69825364353055) (lf 69825364353055)) (node (lf 3408183) (lf 101166076067876) (lf 3408183) (lf 3408183))) (node (node (lf 52228882915343) (lf 783720896249823262) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747289283) (lf 1080990368097239142) (lf 117111747289283) (lf 117111747289283)) (node (lf 2056429) (lf 101164465455116) (lf 2056429) (lf 2056429)) (node (lf 3252619) (lf 114362497499206) (lf 3252619) (lf 3252619)))) (node (node (node (lf 139269) (lf 112161864065070) (lf 139269) (lf 139269)) (node (lf 26941055082509) (lf 1117019159478976542) (lf 26941055082509) (lf 26941055082509)) (node (lf 131406606491791) (lf 124804099702798) (lf 131406606491791) (lf 131406606491791)) (node (lf 1859795) (lf 7969714097152671875092) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 116560715882554) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 1026932876904267822) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 1022408385884373028) (lf 122610110881991) (lf 122610110881991)) (node (lf 9408965512754617893054) (lf 10067181590) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12416393365) (lf 123159664713814) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504365) (lf 139653010145334) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709958062240) (lf 124808529248336) (lf 123709958062240) (lf 123709958062240)) (node (lf 3342661) (lf 7674701309857208188966) (lf 3342661) (lf 3342661))) (node (node (lf 11208532131) (lf 123156979630110) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 1080981572541087830) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584194605) (lf 8191020979543525720078) (lf 7584194605) (lf 7584194605)) (lf 3441023))) (node (node (node (lf 1646725) (lf 1080959577141149742) (lf 1646725) (lf 1646725)) (node (lf 1062944631225090188) (lf 116559775711276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353743) (lf 1022431474555158548) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443416757) (lf 855765297222090772) (lf 16443416757) (lf 16443416757))) (node (node (lf 1812127763) (lf 113263388975182) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 9150611976940543574062) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 1022431475763118118) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326223) (lf 101165404979226) (lf 3326223) (lf 3326223))) (node (node (lf 4093911067) (lf 16644087928) (lf 4093911067) (lf 4093911067)) (node (lf 69823216705567) (lf 1117009268303659066) (lf 69823216705567) (lf 69823216705567)) (node (lf 1099008066820260004) (lf 5903624713299868942348) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227993) (lf 11812012080) (lf 3227993) (lf 3227993))) (node (node (lf 8412490009117514285188) (lf 1144013269854748702) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 1144046260975550576) (lf 7047028805) (lf 7047028805)) (node (lf 7449927759) (lf 84671925010446) (lf 7449927759) (lf 7449927759)) (lf 98964972404766))))))
set_option maxRecDepth 524288 in
private def p28347 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21b48448872903b01043fd90d71039163e33785e10d220dcc8548041105e20c4422860504123ccc36282d90ace1f543e987b50f8e1e7c3a0858f0b1a0c741e8857505e239aa86fc66f0bc21b1286ec1c50da1436e037807d0032084c02088851162269446b884f135e43661b681ef21af082479950a98ada42a286ac2cf049a09ea869c6991d11434609687c70e820c7a391c72304ca433e15886328e771cec393c7b50e4d433628f84bca19700f40218489086d43260c18ca2a18f00fc02086791fd94316306847f08d13f6e1238fda9d6f04b41ea8eb6a1531a6c85450c385620a32860c60d08fe18da81ac6090c65190636290350c811dae3da876a9b4736646d181831dc136660bd818f1b311b9e373874a89bb137433250bf8ab6076285ec2e90cc942ee1238375069142e601f8041216942de1048f388e4b1e4c3e38724a16b0ce418450b3859e0a02858c58d119e0d22857c5cb0c6d42b68198750a157087c6824e8b8c1a11fc3184e898c161b62735c03f008639ac74485891d15110612185e303de1102854c6090b2d429e34e85150d693cde30782c70c6516e616790a688831a3430183830412382479b84410b7115f62b5857ca14f00f402082808afb19d42be47958f6a1e52852c51f0981428e2fe858a8ddb1efc376806ca1431dec382c7c90e09427e294808c913f058c44f47018f961c0284ec3631511426653d836315211bf639a878b0df9425e26a84431249356607e81309a9b2f3429c8c029a13056c09b4cf187d611aa58dc5291517124404648ef8f8e1d02475c7c70f7219123bfc7bf0efd1bde3e486f6919f41ec3a846f58f961bd2451c165113f03d40464021913e23ac2e386330c62008402080431ae633c42ba8d4c908f0d9c1b18830804303e432486510d6e08f484b86c10cb2171c361808d2026008402a859706720b3c1c98a8b163623bc4d888a3119e211c0f7836306f23d0258dcd731a1216246ac489f91d6196432885c70c92425c44f86330c6215f435b857f047a03e4021808d00422a2e11e8339059e07f244fc89f11d719442e386490c62104435a489fa13223ac3618d3505aa227a475d0990ba6171c36186371a6a227c079827d06720da45458b1a913f0ce444f8ff711d20d8c44d489f91d60d8c44f509b81ee023284cc6510c921ada84bc6510c921ad40b386b695170db4545497592ea25cc04650959fba1cfa849c5090ddf01b43778780a1231dfc3df8770a11f0b4404649a7934a269c046508d81da0232845c167011905d616383a282e705d40128172a113145427c44c585aa0b4c04644bd897a1934262508787660eac25d50858d821a7c30886d8a0e31a5c8385061a0c21b623bbc7c70eed420e7de85751e91420607c808c8ea71d5c3a9507f857a0aa283ec2bd055941ee3da879ea06f0de481b507985ba0ddc1a446418fb21d2c3658641069141de24c87cca07315a481c50758d1a17f4364507381d60322838c12d064941be1ea858aa0db026c0b8506b8302064c7275069878e10d2833c41308594196377806c8f071e0c3a4c78b0e91418e2f48630a0c3195c1aa505f8bee1b2282ec60f0c6d416e30586d68f9f1a8436b46e38dc61f3a373c6e70f9a1b1282cc6c304a60e241ac5057878e10b282ac64f0cc612fa829c08501120762828c60b0db9413e34886cc8a5f042409f452b8a560224297504d8946129401844fd8d861a841c586da89ef13f432a84f6a097181434883830d95412620d84190061411e34685fd0d9541162b4858ea08715b42b88214a083105c20a8030a07f00b40b8503b8f3a1f7a3d4c56f0ae200c23d3c68f0a721b223cdc7cf0fa21eba395c5df2076189c39587db0f591d362b585ef202d1cb681a87d88b7315a42dc87a70dc61cb43cd87dd051e163c22186d08dcb15a43a687510dc61b94396879b0f520a3c2c784410b7140f6397879d8f8e1e7281dc24305660a3281cc3d50b1d40c63689031051940de16e8348a06b1f6c3e650338f6a1cc2818c7310f6a1f8209cc0cf019a00940408138a05f084c30a8216a05b014c10986151ffd40ae198806d0e8e1bbe3d586eea0530eac1f44313808208cc0ef820086130c243278312852b014c11a82950425041e08381050cc9409e16f8354a04b00fc33b8679024d11462048451092d408e32b866309e9408626d84e10cc9407e01f815f011940760ef81fe876301541d8841307cd406e11a823304f1406620384090859405e361824d0bad405630984130bad402e029900aa027014c11b808ca023040c08f500f845a0cb2806c10302be047a805c217005e0faa804c409089e126a803cf310c463caa802c56d0d821a7c332500382060c0408f5001816202cc2f88278816300f40584fff8466014c0ef82169ffb0a547fdc053046a0862388c6c10d323fe21a6c4850119073e1a681cf0e9a1f443884ff98c320e3436c4ff7867e0d040464ff58d220e143684ff3820204927f8c0810a5912663ed874a8927124c04284989fdf1b0c12683589fdb0b7c1884feb8ad615f27f4c7090f7e1be27f3c3390619072e09681ca9fcb07ec7f1c56b078e16127f0c6710bca0db436246cf8d9a1b3c31e85b10d893f7e3ee8fdd8fa21d327edc2db06913f6613c839306153f5e37b87c90ed93f561d584070cea19dc1e64fd38fb61f627e8c3b107dd) (ReplayFast.packedGroup 6 0x14c10d43eb80aa0faa1f7c05507dd0fa602a83e887cf01541f343ed80aa0fb27e8c0551fa11b6e36086da8db31b0436c46dd8d821b7236bc6c10dad1b7e36086de8433014c10c41ff808207fa1aec6c306b902d601e80b4816700f405941e98ae207a21dac56f0769049601f8124824300fc090411f807e047a065c04f0195033e02780ce8b3715b42cd4ff3807e3fca09dc051027504fe028813e827b014409e40cd809e0332063c04f018d032602780c8816f00f405b4123807e048a09bc051026d40ae01f81268aff15ac2bf45838ad6160a2ccc56d0b31165e2b685968b2b15b42ca41fd808207f2102c0410409080602082008407010410143cb80860f2a1e4c04307910f3e02183ce879b010c1e643558d860d521abc6c306ad0d66361835886b71b0c1ad45818ad616022c2c56b0b0936b60278dac9fab179c2be4f5d80a6410a7a3c0431fa936c6130825d1b613cd61c581729d6f104c2194eb1818e0274757c09f0bad3a4e7798f19034a3852747ce3b034a3c5a735c2090b463daa72bc5cf04b2095c3328e09894e12a40184db78bfa16326d6c0ed089a33c26c7c64b0ca61ad2678c09f019126be02780530555269633a86b49313178c0f7826492c7015427b48fd8ae2173c100827a91ef19dc29286b8911738b41438f6090331a7433b850f0d711f66014841b19e11afe33b90a48d7b1af432386be8f7315943cfc527213d1d2e20984668e833a4c6ef843d1d1d1cde00e801f02e11cc630684770c6d1c8e33b85230d6901be79b806e8dcf3f4c3c7406f807e010485a806e8dcb0df41ba88d68b7320cc4178375106d163e2b486010d2a258a220c845106620bc41b85690c021a541048247216101be010858f008615f440c844121a601bc429889b111622c42f082418cde091c24f406f80421104869858f1032010c2be867100de1794120887511d22694121849f86fa1f62120c0210b1e2064220806f21a607bc24f824110b622141bc873684831b9c120449f8042163c40c844100de215c01090d30dca090602081ef1e8d01be021857d0b7219c4869858f007a01bc00c804100fa178424f821321521c8c417885b110a21dc167827b06f217f412086408e47163c4c486e786ea0e0c47b449f90ae434c2c7849f0dcb22d41be88d6893f178433890d30b1e00f4020879f0dce1814167827b048219042c788b4888300842c78819008615f4037801900fa0dcc3a0821321521104429889b111622842f0824705ba0d2410486950c021d4437287b5093e2242220c06f00fa0064010858f10321d0410990a906e6010c2be89af0bca110443a88e91326090c7ed82090d2a18043a886e50f6a24ac24fc7310c1a433c14644418042163c40c8741135e0b64338806f00fa006410990a906e600fc02185670882216c43b824506921a543a787c70f72127a220c0210b1e20643a089af03de006400a85e500de01f410990a906e601e401e801b0082010c03f82431b1e3f6c3a587db0e461724305860d01960fa421a891111fa110448f4d8f83de42a402090b711d916e62dc8842935f0dcc4c4c58f0b721b9a4b1c2090b1920761048eb6903300f402090b3108e222c1b688368fb3181432047bd829640aa3dbc03f00864332373c671008615f4417883710863f6c2f086e68e831d04463479f8b72213a2c7d0c700de01f400c82132152010401e90d5008615f42c790d30f3e1edc3de836d10a622c4450838304123cd41318db48f7b00fc020882f109e20c4422838304123cd41798e688f6f01bc03e8019042600f402080430f6e1f6434887bd10a6226c450860504860e0c2b382091eba3cd46da857504be163481e828c8f7b01bc03e801904261ef443a8993070608247ab47bd83de0b64338869100de01f400c821300821cdc1c187bd05ea0c5479c47bd8ace00fc021873d0eae1ef424fc645093e219c33b84c28fb3010444288b1134a26bc0f782091e6a0e0441547b7807e00f4417884f108a0e0c1048db5033a39a23cfc041007a4354465888910ae20cc2f081ef04860db43cf826510ae01bc03e80190426010439b82851e711e7e39487570fae3f823a0d0cb11751cde0208f468b1f01bc03e801900f6084c8548041007a4354021857d00f2005c00a83730716031c09b90db118a1a442c7873706da214c3ff88a10c0a090c10487411d5e38246d681c504c240c23a0c2430c0a097413190311b1e07146bb4737802a01e403780c7007e010441788310ff221141048f3905da0bcc7338ddb1c7e0e540d58e568b1f010c2be807d003201bc020803d21aa084c854838b21b60dcc2c788751136210c40c899304860b641048fe10c0a1a443ea87d30f9a1ed43e387db0e621d043ec828f21ba0c922c7c0430afa01f400c806f00f6010401e90d5042642a41c590db0d22005c09b83730bc219bc2c7873710a6228430282091e661e7c3da87d50d891e7e1218567007a010c398879f051a163412f85751b6d1cde348837300820b640f7881d1e6639ac43b86050e6e1a7475889628e6f19bc2b390890e6e1f6c3db87d90c8a1b4424f85370a7a2622844c677129526264b19089131139ae16c869106e601042fe82091cd61a744368eb1825a3ac2735c66f0ace435c39b87db0f6e1f6432286d1093e14dc29e8e6a8e6f1cdc17a83270d6d435e33b88669cd7)) (q (ReplayFast.packedGroup 6 0x56411b83428de31bc41058283018d482e2e185d508654826015802702ed1cd633e85848e1f1cd4387446987520ee2231c46308d1481e30886dea40b021c2995203810214ca3edc7db1f994806079849aa3ff47a424e51fd825e003c10551fb8cee47e634c86b68e97185c3a551f78c8e195425f51f58b76172421951778be245da8f9c1650a6547c63118fcea3df042468451ed82160d6a8f5c5c10baa09e28f4c4210852175a8f3c229007201240a29064896712b42598664a3cb114c06551e380460232322d07b0c8947860878664a3bf0bfc08f51dd8466084a8edc4b502414766273813aa3af040c09051d58df61e228e9c0950165474605081708183023c06051cf8126039c06451cd8d96472e7ef8348a393025c07980b2a38f08e410051c58eea1ab28e1c091017d47062008d5ea37f354468085891ac946f670484f8a377195c33184f88b73101c2dc51b98eea1f7a0f8c1dd03e146de13781fea36b3fac87e85b8a367010c01e8430a3631a7436182df0cf20d6c2e78664a35f058481551ad82ca14b404281d8a3570b9c1ad51a981de02da8d3c157027946961ca8f86a34703a406651a18c26175a8cfc09502e1467630286d0a33706dc7015199845641928cbc35706b2195c2e586d8a32b094c1ae51938d0a1b32898c38f22614646084813aa31f0b6418f518d8b960d728c5c67f0cc946260408120a30f07ac2bc51858c261a8c1f28594a30707bc3398578a09f0e148275181870e1b328bfc3631fb545f607a81d8a2f7092413e517984920ab28bbc2490bad45d634c851f0d6945ce0fd83109caf0b7c72b9026a2e341242eb50db8cfa436a8b7ce5706b545b628a915ca2671b6c36e8657226545ae2f691698cfa3faa8b3c6990db545960498030a243186489051558716455436e51638d36455a8b0c3892289457e1c482bd0741457634e9156a2b7180c7fa51598d32455e33c83390d7145562e59026a2a7055409b515185be0d6a8a7c1fb0afd453681d858ea2970b7c1ab514984b20d627f2c67b1fc9451e0fd8584a28b094c8135143875613027f3c6791fcd45062ea827ca27f056c09e513d86de0da458e513b8826153289cc237043144de041808703b144d6323864f0db244ce2e58354a263186412987baa25f058c896c1d901060d0a895c4a1097d44a61df84baa24f020424e434b82da0d2a892c2df0619448e0ab8136a2430e3436f511f83f617bc2c2511d8716445a88dc24d06a9446616f8664a22f0934813511584ae444e12c904ca223025c058510f83e609e2886c69f0c221b5a873c38921cd0ba601382e8a2173e442688ec2a2131cb4362510787560f9a882c6c520ee0d2a881c0bb1c41440625084baa1ff068c767475587721d5403647c18f1a1f0287ec5ed07863faa87dc327061543e604d80c6a1ef19dc29186b8a1eb040409b50f38dc61f0a878c10921df056409b50ed83ae3fda875c66b0b3e1ab2128c2ad055e094410b47218e421baa874c15f023d439e1298354a1cb026c06750e3820e047a796cf311e5a1aa478f50e18dd61c8415b50dd88ea158286dc1fb06151f663ec8fcea1af0f1c250850b0cf612ea86ac4750826415e2f69056a1a7026c06450cf88ea104c23050cd8c32432e34c86d6a18f147c35e50b7858a0b0c04650b3871a42c630c86dca14b17b433d83c71fd5428e3508ff8a13f03b406650898c2e1f3a839c0f703b141be26f8532a0c3185c2a486d6a007381c0d68df2a0030b34164808c9d6300b409b4db7821204da15cc6eb0e420ae26ccc4f709ea12a409b4d5989a23b7a58dc69911fb185c36b489f81d60332231c5c908c51f6e7b385891f811f667cc86a91f9516e61d583ea888316e422047d1809e3ac23e5c56b11f91f2600e87d88f8f123c58d472b85661caa3e2c03d20011efe349906e8f771b0483047b58ad236da3d9c1911b311eae0248d588f4b15a485147a38bd642ca3ccc5eb21a91e4e11e889e8273014409c4127807a049a2bbc15f2005159e2b385768b1715a42c541f1807207c21dcc03b07710eee01d83ba815700d40554133809204ca098c049026104be024812e822b00dc08a40bd808e02f2060c047018102fe02380be8187011c061420d80960832107c04b041d082e025820a877b00ec1de4211809608421ecc04d07b10f6e02683da87af01341eb43dd809a0f722c6c5690b191e463e887908f1b1f6c3cc475d8f561d7238fc7ab0e3d1e2e3d587a48df71eac37d47738f561dca3b2c7ab0ec91d8e3df87a28eb71efc3ad471d8f7e1c72384c7bf0e111d5e3df87628e7b1d5c39e47298eae1ca238ac7570e291c4e3c687128f0b1ed43d947758f8e1f1239cc7c70e711d7e3e387928eab1d543af47698eaa1e123acc7550ee91cd63aa87688e431e2c39a471b8f161c82009c7cb00251bce3e587588de31f2438d46458f761912036c6f300d91bae378806c8dd31bac03646e18dd201b2009c6e1002515e62b385788af7159c2bd4cf1809e33c2684c0511a11416e36090d29d131b047445051809e41ca398c5e90e61410e2f490caa07b1b0482850318d82416a3e7c6c10f9d40b6119902ca05f014c817502980aa40a2297c0510a5d1e9e30187a6a04f1b0c813501d84664072806c03f2019404601f90109ff31b047fc421380a6084a10ac0530429085e02982168437) (ReplayFast.packedGroup 6 0x38846348c6b009a38cc02c859303a6043471d858700ba016c35485ad0f161e0418383bb027513ce002804b1c2a48347108c6918d6013471980590b26074c0868e3b062638342798e370d5222b493882f1023e378a279c04b1c2a31a4635804d1c6601642c981d3021a0c120e9c04d1c66012c70a80591c76164c00281d318d631a432786770cf648341898e211c1a13cc71b84b3096e38bc44e8de283cf17bc7f54059809638540268e3318d631a402c82170056079c2c884eb201604ea2c8c04d1c66012c70a8059042e00ac1828e371ffe383400281d30cee48347108e3b09e719ec33b899f0d5238bc45684b905e2378a182c15b23b101660258e151ffe38340268e330116021c02c8e3709ce0fac016813a80b3012c70a82371c4238ec04380050a021aa435e88ad05e2378c02bc101023d00160268e3318d231ac0e980050cfe13cc0868137009638546348c6b009a38cc0e9867f000a13ac0f384e7010e055c10b80571c0d0016002830502b2056c7108e370d5238ea002c1d305d6001402c8305023a0eec6f1877d0e020452182c30503a619fc0258e15009a38cc6358c690e2d0eee02c805d02b6142471b4307809a38cc02c805d098e139c2828e36860b0c140268e330816101c04481d30cfe130425084a502750c1604481d30cfe01347198c6b18d204041828e2105fa24da182c1d3009a38cc205808b0112021433f87f483a7074c0268e330b22139c71b8951060a38bc7a3926b0cfa49e471d4305860a378c0268e330b22139c71b84c70096385418383bb0ae60c4c70685751c750c1e003800500b2017417581150e061d741dc430592a20134719859109ce38dc0e98ff3060e0c1433c867d1c1a38849358e2f1c76267e3548575133d49ae1d583cc92a30134719859109ce38dc263804b1c2a0f842038fff1c7638bc70685750777001c02c805d0a060eec4a4c75d0f0116462c88089027916469398e371c76164409d81591c421af4935459183a60134719802d07d6164493c867d079a38bc4a889490d5215d471083031c1949e60258e15241a3884935c6a912a116460268e33009638542c886470cf23d1c33a926b1c5e49e47065273809a38cc0258e151c76074c0ad840b027614c408086791e8e1acc33a8de31c5e38841898e0d113b0bc42ba889c83a7012c70a804d1c6631ac63481d302b6139c2058717827600b4086859307d5074e6348c6b009a38cc0e98e0702ae1c5c27989bb821a04da3fac04b1c2a01347198c6b18d21fd410b802b03ce24de275813a8feb38dc0258e15009a38cc0288c6b18d2164c9398e3b021a1aa409d87f507c20232275c4eb09e619920e9c04b1c2a01347198c6b18d21c5c27584f30cca04340f38057042e021c09b4057809a38cc2778e3918d231ac279810d098e38dc0258e1507ca49cc8868e3b00ae1aa48778e2080af015c02c805d1376141c49b877f0a7e074a38bc04b1c2a0134719927b0b2649f20e9c71703a549f66348c6b021a04fa93dc04b1c2a013471985b91c5e3ffc70685831c7649e62ba8948a0170224043900aa4ef08dc10b52758202055409d52738b261ad2938c15502b2378c1788e20a4df077c0fe526d81e202c2935c3130b2d49a6172825706a9499e2f8827ea4cb0584808521f8cd6487a931c6992455498607b80f90741497e2f4848d24bb03bc219525b81d243e292cc38b2079495e31c925587321af2929c13709ed494634886caa49f1a8c72b524d80560802925c5e10b3e29a2924c56d0d46462a923c60b2455462e250918a8d9344243645245a48a1af429385290c77131431cc63b0b7618e2922c4910aaa123c921cff70d7949062f484890c611efe2b487bea47f152436e523d8d421b6a91dc02b042548e61c59084a46f056409e5235810204da919c38b22cd48c62f7827ca45f169c355522d85da15e280ac56d202948ae1c586d89fc719ec7f147c38f861aaa914c6ab0f82162a913c7750f61489630587cea44746e4365521d8a9244328a3c5491635444e32a86b4a1f709141a4506784f209fc16680b29fcb198c909911306b52b4623a906694d717c47f24a6794ce437c1b8836f06d22b9c5668a6b155a2bbc57a8ac58a3e0ce435e4a6b8cde17742fb85a70d0a2ab453582df0cfe446c53483730d95072e1c281ca94d31f843ef87950eea15e435681eb21f5299e5738a69228e0dc41b7836915562b44533867f03f617bc2c283c71589486632b830aa28f177436286670cd219c45568aef15b62bd457883c70a3e12ec32a91569fb348643f04a698bba29a4362866715e23f645734adf85be2b7a7eccadb078e4872534c37106de2ab45788a69228e2b9a56fcfed0616057c0904a698cfa0b7c5348adf223609342f78fd8a28f19f41e385ed228e29aa3c8c7910f5d47168e287dea4431284299521f8b4e159a558c6690ce22ac23e1c7910f85461e3ca9186a43b17b47f5521b8b3a159a90cc7850c4d2b7e56f81fb14d1485e33883630d89453e2f7914ea37b2b2455cc3791571395e3618e56a17f03dc85f41358056009409a91bca343041c90843b187d60f9c1d891a08d63056435986b102760436086810b0cc945de04980e7016202cc8e780c70826186c8bb521582de4584063443781fa0452217c4370b8210ba909c2e504ae0d6a908c15d0241483e2c4820ca41b))) (q (q (ReplayFast.packedGroup 6 0x1efa060c0d301813d1e11c91b68f6b14fc8ad47ab8d1a1ed23d2c1410f551cce34687a4824f05740934577807e15da15bc0d7056e3d1c399532f81ce4cba94fc093253d49ae0ae91d6800b011c0025207880e49aa80dc0e72035447e34f9206a20f19f488f502d880e441a010c5bf0041077e0ef902ca053101c814501d808240729a0c24506f20d2299fc69f0b294c36171930ca67b442492851cd8d3240c23ddc38b0f7516c62d885b32399422e11e908aa67708e40fe533981e602da99bc67b0b054cd62088530a667102422783eca66312c425c8664a65f024c8e7932d8c36031a198c6a9066145a60fe916903fd4cae33a857e854709541518eaea65303b422b90d2a64f170423353258a2a13da991c61b08c9478e244849123c60f22990c43f08e14c7e2f58634a63b04848158025257207d40584007800e0ee298dc0f125ed4c6607590f8a62f3f5c23853158b96175423553138b76172c13c5311814602842eb530f81ee127296ec0f325b94c361708030a61717c42eb51dd83be4772984c60d0826426e2f485d6a12b055c84d432585ba0c9484a8348929325241dc51198d864462983c2e105c64122982c293260703ac3e853018c9a195435c4c0988120fa25ebca4d181214ec5eb5203897a12ec33f90109fd34a8c07f8fe8855f021490142a7855e172c15352ff84920af402c827c8e2b3eac0cf8e9683971c540e54ff585be3f9a38ac7150fca3fd2976d2ed08594bf61c591348fc714f43f147138ade15ac1e641cd8e26073290dc5db24354bee07490d28fc7413c0e587138e261f8a97cc0ef25ef025405852f58bba485a979c6690d914bc605692ef849e0292976c5f1016210ba975c3fb075210ec9604507a0ca1e0428352a987ce4aa41f551e1822247827f1c5ed1fc54ba613685d6a5cf077410552e5a3d202ca971c01f002e0584208808ca54b102c0464c2981224a92613cc2718514b8607492b8a5bf11748e752dd884e02ca140c45701da032213bc2770b860a0296dc13325b31c3c1ed4fe99fd204ba96bc16525354b5601280b09293252428152d383fa079c10052d181de02ca967c0ef01614756207852c8a87036421f80bf23aa150a966c619210a49dc15452998d42152c94c52cb8e921c32964c08f01a602fa963c5e70c654b1604980e701654b0e1d492c189aa0f5a3b6c4710ee21db43ad86f70772003405f482d820204ea415c82d1056023295fc6170db94af6208855b0a654aee04a87c4a573005c00f808ca56f005400e808ca55f4abc0904303820e048217dc30305f6199295ac3f5087611c2959c41101ee1252958c11f255f409408352ad809a0ea43aa52ab85f60802954c6130b2d4a9e04b80990bad4a8627192a08f0714243c18332a4df08cc93752a5887a02fa951c1b723850f661d4858907b1476e08191daa543056c8c8529f81ce02c294ec4a109fd4a6e01e80ef0119113622684590bad1d861f983a907ae0ee43798760a533185c36f52978cd21b12844c54b21110ebe1d783ce9d17179c745429385260a742eb529589a204c2375c6eb0e920cb2107c71b041d466601c8147009210148cc4ff1810a3fc2949c23b0afd4a4622e90d2a51f126c24a85e908694a3601d83fd20c935f604880bc8f671ecc6be817f1b014a2e2688c9ea4fb026c3d44307a4f20c1a6a4c5cf1a91338663d8ce11a360bcc63c50ab81aa31826a4c27f250609f25f7c5a317dd2ea62b68d4917512f062ce8bc09a93169c2cf8bbe966715ac2b68b2f1666168c5984d479a8e35241fd8d5e99db49f48558cec83e30bcc0f84d138b9e15b42b88d12a513039c04980c69887346c0ca8c42a50f010401e827ea4ff173c330856b0ae2192c13e8279077649fa942d0650d521d1c19952838ad615c48e3528181ca035c630527f861a080259ec1550202048259ccb3d167131ee93f8c7b05da31ca93fc2ef05e2338a93ec22b044a337a6a3c40307fe351a93dd27b032205fc637527b98f605ec6564c4b81b6038c6255279803a01c4059527386023832913cc6b0241406e04980ca9a27406c10b4d05a44e189a679ccf31a2608846824cf3845e089467947f588161fd2938c70b0261483663e84d118d932762e285cd08da118464e8c9708762fe62668bc897e705748154ba98ad615b45fe8ba797e616745fc4ba597522e9c2cf8ba4a14304c48508502a3b3040c0924b3d8b3a2cf28a7cb310b3e2cda805c0d320c93fce80880730775015e0aa80569e8f1bdc05e4e0d8ad615c42c84ccf984e30942d38c28984f167c2d18c2698d700940594bdd8aea333a5edc1430261267e0598951804a047a49bc56b0ada2f742cf8bda915b194c32f856d0ade13ec27c844f07d122766b88d670d5234923fac56d0ade137c1f5477d881a0f2a3aec31919150eee01f83ba8e2f057c8154701881a03cc213849c8ddf064c0cb8c3689e7060427946b1842e0aa22d6c7210569164e18982a88b2308ec10045059aa6358c2688c9c89e732f40c98197190a31441ddc103060f02543d443058bee1a1436541d38cfa453a002c049000a37ca02ec6ef0a05016e19887830a0901662dd85c3055900166358c69009a012c7198e1500b2164c0e980050d6a1adc27386b0800b31a4635804b1c2a013471980590b26074c0868005060a38da002c4f30ae600140258e15241a) (ReplayFast.packedGroup 6 0x78c90f524b8cde492a534c66b14d1502e15e940aa88717a431954418b3e30b2467d0bb119e4f3a9eac2dd27aa42ea4f4c37713d150fe2448636a87b103c298543b825a3b3a811c089204550e60f2821aa86f12243059362a86b08e41d24b318b46167c5985433a54e0b3c93650238102125a1a5c2dd06ee0d2a4ddc6c10d42199427f902302b626eaa18c335203d42ee16e90baa85f151c912542d848e0d22a15c3ab079550a633d81e6a84f183423254258bee18928b8c60d22e1508e0a390a0a82319fc25d84bf07825042a10c4bf098614741e5541f859e1822a0ec2cf0bd643029ffc36927fd506e2e48434a83319ac16e832b03de43ec1af939d0e9d4cf6336933ca82f05b45245415a2b648bc1db85010975504e0d081991b4948be335922e8af319ac2bc53798bd2122420793792481504608e808ca81f0edc261540d8a1615142ae54098bd60b3c13b93132811502e1248278a81309e48e49362a80f04b475053f789124fdaa02c4f90d4640a2a01d02909815006285855ea7ff1a2c33485b0a7fb168c3df50458c1a41129f6c489174516d630185390da116c616e83790b621b142da93eca7f7092415553f9810602041a153f78bd241729fac55f266a15829f9c5eb1e6d0a561d28295073d1826244863887c31a8c30483e10b294fc61638390a463093491853ef8d4613e28c7c32b231d4fb62d891088b6b1f342da8499206d1cae2d182090e554fae0b69104a2070cac88153e9821604fa9f3c5eb0c654f962e482aaa7c717dc95645798b4e15e29cec73905e946ce2f48043007a4e748d953e18b764f8283ec61920f94f868fa8435081a126a9efc08105ad4f7616f831102062b7a9edc16303b14f661b693a0a7af010c01e8434a7ab08243a788ef0639411623b90628ef341143bc53d386da44229e8cfff05511f0e2d387c322b54f3e104858ca79b1a1482f53cb858e1cc2392c72513114b4604a92d0a7930e1c365505d858e41729e3d31102dd4f169898632a7871b6436d86170a994f0616382a6a77f172c13e53bd8bce3faa9ddc59f0f554ee62f5827ca76f0af413e91cf22f1127e1b382450bca127a612c5a718494ed61bd9340a76703a406453b19f523eb43548f86a75f1a8433253ad848a41da9d5c041007e0c429d4c6570dbd300e29e8c02a74f181436553a58bee177488440ab9486304c29f8bcc811f023c06980aaa693183c9a444a789f213dc25383e8a7473eac71481c51d914e8605d8e28a36701fc021803d00f24a3c8d9539f8bd211dc75b539d88ee104c2184e3da62238f26cbc19b1b2d0f8e1f18594a7371a8427a539981d21f425e1c59f178513ae02a8e0909d6044a8b9c43322e610d29cbc4050a0d3b4e2ce8ed295472a8c2ce8aa48e3f1a6c2ca459b80a601542cd427b8baa09ea105c20b0e3e1c2a9c2c5f5270916362fa85a30d0e16329cac5a30d0e1ab285ec02d005e42f29c9c3cd085d4e460128120a68f08dc1534d058bb6169c682934683d30b840f4538f8c221a7c2cb538d8c2e4e0a0f4c24b03d109fe2e085d504fd4e0e2099382a717010401e82769ce300a47385173890a0f3277bc4751d6d39c601681789c7b47840bc4e258cfa45ca6dcce711dee060c6dc4e019c023a940e28f22875b0eb420e4da79b4e3b1c0d98dea9b4f06bc0d58e249b1b38f473081c51bb135d66d38d75038a36329c4c15f23ad4e1e12691508f8308243e053858b46189a9c1c47508cd4e061298358a6ff4a9c0595067a0ce025413f47918f22189a9bec0f1016d4dee2dd93798b9210b29bbc40f07994dd634d8596a07f00a481f537380da1d64238412382c2048a1f1c05507c600c29b8c0f325ed4dbe236842e8f5b1e343d6461b85520a9c30d90d2a6db168c615536b814602542195369a3c205c29b3c27d258a0a9a9b2d0231a1213fa3e0c6870bea168c2c687c10d59411683d9044a30f025405a43058b4e19ac2ed8fd9060a0ac43f0918704f14d8e167931ea6c3091c16e8209063a0a349afd0330e8548663239218a21f092c8874a0386f20dfc50145798f2a1e142bc825d0c4d4d7671092371be54d6e04e835aa6b306947145357a46e04f40aa830ca6ab17843378578a0f30ecc94a41e983e607a21a6c48b069941de362907720f14d4e2f59351849a09e29a7d34524253f662fb85db060a169c7ec534d8d321b629a5c59f0b1d4d2612485eb0bad1cb6362872d209d4d1e33985a726790736302853f0176073436851c78be2499c8e3827ca68b009c0158170a68716ec32386d8a21344243654a8b891e2a2a9a0d21720ee45fa87dc2db06be43ea99fc2bd059e2baa5f7c5a717dd4cf6195868b0d591e0e0a9878280b7054c02d51ff81e647fa8b7c6c322dd4ab62ee933ca3c7010c8f1494987fa252293fc3f32559444e2de927e9a2716f468944ad895a444a198c15306614c8620093209fd306dc7f445438122150a979c68525e5072e29e81ca826b01ec09a51538202454a8dac5ed23691f2e2de87ca8e5717ec39552f185ba4d0294ac611267d49462fb9250a12b014484a4c2981b230a21ecc3ff07b1087e0a3929483e3087c0f84307807a0c1a85fc15d217d483e112920ea1d71a1c87552bd88ae427a959c16525794aae20b92f0a43f08ec95551db82c2476a8dbc55b2565456e2ed921e9a9316f46a447bf8bfe)) (q (ReplayFast.packedGroup 6 0x192c32986b517ea35c24b6c5bd0b8a18cc31880f905a6192c79b86530d6a197ca4f84c112da121c5de8d7092db339c80f805512d9527e2de85c50c6218cc07c82d31e6e339c32f856b0ada15bc325840d079612fc822901f07d225b2a4ed4411ae1526ea4d8d4e9a8b35146685441985e15ac2b68c1f288230c28e0d1c1080a100c6ad51c1a3823592a4dcd5f0b1233fa6a2ccc50b1233624d8c9b11ae1339e2b6857124ed2fee6a2857519cd2fd62b5856d17f62fd24d8cd070b12355a46cc8d9136208244434cef9ae2352c2ba8cee8e7730b439d8b3e991b0e642b2496d8ada014446c89b1110e22b4104896d1a0232342688cfc91f30dc41b48a90916722cc33988f8a1934adc0584bc3a192063c0be8c6e977b15ac2b68bc31779426684c8c8986da0d9c58f4aeb95d61ab262bcc8918ae06ac65150c9a19231c2847c56b1fc20db43e68ce3093207bc87d8b9899f7109c1e54cc38ad615c40208239211e07fa273c56d0ade139c1f54c0199be15d467d4bc5896a4db25e1cbc3178926f64d8859f13792fee5fd859f18012f765ee8cc2a8b715ac2b6945aa93317ec2fa8b06a8b72cd42ce8b3a8acf1ec43af865f0c9619bca2d8566985f15b46174aa38ad615b4551536d881e1c4a617cc2f0b4e16746194c2f8ad615b49b68c2ea92f188c68a4989847207fa39dc1ef154d19ce16d8673048a07bc4c4873b05e952562e6865f0ad616f42b7864b081a103c21984bf079d524e2cf8d70a4fb042493e54918822126aa47c5c30b9618ca72bc6792756395aa46c5470db5522ea448ee9031636aaa44c181032e3682a43d4871cc6065c6c454878326521a846c4112119521e0ce8daaa90b179494b53278b764c9aa41c50f0d69520623a8462a8ff38d42218fbea8fb3f1c7e1843d1c7151ee30b841308d551e62ce8b8a8b37184434f859a9d1f3a3c798547788161044230547586de4d2a9ebc23704254f26028805509fd4d9632b9364a6bf11d421752a58be22b420e6c387039940de26684d11db9114605980b70bd64a9a224c40908a2125c22485d695b3015495247bd8baa170c9eb4727a7f20e6a17cc3871f690a3e838935f051d073e16e81ce84cb1f747ee87df0e721f8439387950bc6091416d835f0ce607bc8c1903704ca0bd456c82f90af60ffc11787bca15b180485653c58c0a18f26f5c0bb1bd54eee0c78dc0a293031c87c9148a6bb06947155353a34e0e8a8e5c40907d505d61c681748da304b419245ff8d2617fa320c68d0da118fe34a93d48c7b190431e863f239518f6365863d0c814bc61b392f0a697177436250ad86ea42ec10490ad051941fe124907ea67f0b9412b835ca3573b240d58e28a07307bc67245ff8bfe40e286dc12523b246aa3ddc60b0f7541fe30c907e9c4b4e1c16f8e2521b629ac9c4524f812a00c2879c679008200fc187467f8cf20b7c9d5924e8cfb388476181ab1e3d19e632386791ff219fc573867f146e43cc33f8b77048e19f42f0867f0cce2d441b490768ef31a241ea85ff0ef148a605d812d26b943ce97e86798cfe19e45f6501586d24faa5b6c5d508592bae87992968ef3167c91446798cf21de433e867f16da2ba45a88a3720962bac3f0907b269646145f34b6d96da19fc5734bf78c0a4f225b6c6790cfe2db45b8d3ff16a12db633f916116ed2bae29f8bc695d328dc29e8bd895b3099c06e826494073f1c2ad8f2e90d312242b247798cfe19f433c86850ef20da4501477995b219e433e88690cfe2a14574877916f92ba62f093cd0bee169c3f087950f0a456c9aa86250c4e0edc0f5846d05622db4564d1eb142f17c4216477990d219fc5bc8a1715b22a142f582cf278a43040eb8b7127e62b2406680bb1c7215643bc4ad98cfa1784434867f0cce2b6450b83710e5a2d0256cc6790cfa1a1433f83671407437c3e68fd314061b32434c6790cfa19fc8b09475222e09341b98bf715d221a456c8aeb267e17ac9a9827d278a1de40fa81d5091e4a6a56cc3050be22b625fbc67d0cf21a14a3a911706e61b343ee86e321be1f8483d938702d6093433f901517ee28dca3b8bc697ef19e433e85f1060a19fc325864926122fdc5a982092775405633f8ba297ef19e433e867f0c9619242f88305202a4c245fb54758cfe51d454c547783320732a3ad1610cf219f42f0867f15ce18141b892f2a3731a149e691b9245d16c61b385b0a78b193432586490c8e17ac16783a505f64f12a39c5010ac951c6560837915a91de6167863889b31de426c46798cf219fc5f5546f8b3a297aa36c59d0f7d073e09681cea8d703e424b54698d2216c233ec67d0cfe2f92a33c38d1d11471630c86d897fb05143754bf18d0a47149e64bef97e22ff42cf8bf6974f2fbc5d354658a3e518e33b86b8a8c3185c230545f88c2517620583eaa8b70edc25d5459859e4ee2a2bd1a91b4105e604d8178a8ab38e40d58edca8a71a3c82f545182ca0234205841108c547f6250850f09f1079611a81e50522084a223c76b088d1c76384871d23f9513e09e81370d3a0432a26c15d2021512e173835c822b1c0c08a544989ca118a23bc41308ee10b2a23c0250102047a9ced39d0fa55116a11800300b950fe2f4943ea6430364990433184620cc22a1c1bf0a8504d603981348b6b1a3c2da51b3a08646ca8c1c5e3230545d633b9174a43f) (ReplayFast.packedGroup 6 0x12fa347c56b0ade103467d43078172352c2e285cd0ada0c1c3bf8b69177a025496e846720522c1c3298bbd110e197c2b68d4b0b8a173405c809525ba119c81484ff01de02cc5e88b9b0d1e1b5c1014b9b9906067c697468f8d1e1b1c2b68d4b205214149b685010b8a15ac5cd8bcf0a3e19bc8318bd50f862f4a5e8c5c50b9a02e42338bc8977b321c0ce8c529737080c329865f0ada40a427f8d4c960f2c1c6ae843d1aa514162828b9b099a133c64b4b9b9aa2135464d4b9982ae46425b4c30718e2067c665488780a20424443477f860e352c32f856b0ade192c3bf840d0e260f2c25f842716d22e1e638819d18792da62aa8b6781ee2cd60b281d88eff0c1c6a5865f0ad6192c66d877f0fea12fc903477f8efe2d9c8298b350e252d9e32f864b0aae12fc3898077292a221c0848ca08eff2cd4389936d07e2355c6b080d9087a11c43b8877f1ace051c5b1c4d10a052cd632f856b0ade192c59a83cb097e17342de855702ca10cc59dc0ef03b12cd632f864b0acf103c25f43079a96159c59a83070ad615bc59d8b6307952cee5e280b90b8a173420384650ca6171432f81732456154c8a984fa860f2cd40818b63060e2cea5b1c1030b7a4dac0b84b358ad615bc20683cb084e2cd459dcc4f034234ba59acb350ab2336a59aca5b16692c260ae81d88acf159c39b83ba8acf352c5e2856b0b7a15b42b78b09081a1c4c1e58b3b1dee1224814846d0ad615b45b18bd317a22f3c2ed85f50b3a159c3124b638886355a59dc56d167640a45e6844314b6334259dc40d0ad615bc1e58537178a02e432985c50b9a197c2b6846b08f216e427c815503b22cd661e81a119952c2629b85cd1a9602e42e285bd0ada119c2199029173e2c1e21f84431a9d2c06329865f154f014402a84fa954b0c6c42c4aa3809e4592548c161082214ca536cb8b170e0f545ba4a5b82ba41ca4dec56b0ada333a080c1010f5125b69c880b08653013c19448d98ada15bc8e548af81d20762443c5710ade00f49274851846a0a5c7ae475d853643e2339c6610c960c3494144e78b3e167460f42a189ce068c0d28c54840719cc692875d04060c542b68571054221423cdc6270f364d2a150c2a11ae11e4618d8c908407080c3aec6730ca6192c35b856d16ce15ac5b1949316d51cee2b68571046a085a2d0c75d1991139e64581b718b50ca601f85710ade026c0818030856f05b452642a18ce6194c2de864b1e6e1adca20420384061cec3c88d290ce6198432582a119260adc8a9830c856f0adc59542a1856e19cc68d86610ad615b42b8864b00920c640a28cf7042e086c1508ffd1ffe087462f8d0b061634c406b88af166a516c2d090e0856f19cc68d856d0ae20bac19484e719ee085c10d82a11ffa3ffc0438c5f1a16338469890f519260adc8088cac856f15ac04881b7056e167452d44e78ce6346c19582eb0ad615c418c8c9309ce04dc0438155040231ea273c2eb0ce6346c329856b0ae2192c0808c7b040234c404585891a56139c35d8c228f231e441018661110e439c459c36f06d22c7a443c36f15651e4610186730cc2192c18588870f220da4459837114d922ce33090e706e22a423c8c56d0c9619cc330830b1ffe07ac18690f30b8a173c2de85710ade07d43c8827d22260d6c45982ab012600c408d8369170122ce1b48ad68f2315ac2b682b1057a0b3c5808b09160e1784a4c8790910f15b47ff85c50b9e15ac2b88075009e221c0ff82bd05551d763ae8cc48f231e449aa473b8ada3072101c56d0ae20a0c10d8d0704061cec104856d0506236433985cf0cc20e941ad925b1166342c1438c5e916719cc330856d0c960dbc1b88b3b154a0c2c0fa911284071cec14186730ca6173c330856d0c9622cc46c820904060e5c1ad89bd12da1adc5fa49bd9a3633240c88c43077631e24b6c56d0cc2173c1ad86730c960c641958b3b224a454c1dd8c931916065461c48b38ada15c4428473b916615b42b8828304361cec68342038ada15ac61585cf0cc215c4813911b16762a94101903891670da469948518436341a39dcb8b04122b5a339cd7119ce17142e7856b0b7a15b4551867310a218cca208c3116d20ce41048e0d19be09e439d48518ce62a8c19385cf0cc215b4158839306aa26f44288c3116d22e6c34a860106ea4d82428c23d12da059c1a186610b9e0e4c1aa82b10b7a0c9c2e2856b0c620b3c16a806f082213144d38851191222ca4dec23d12da059c2e286610ad616f42b6864b06724eaca20863105aa104426289bd134d19ce551896d02ce171433085bd0c962e6411e867306724eaca2086311e6e0b542088887011919ce33085cf07260d5411e82b112da059c193856b06862ef46168b0917362cfc15e83630ce62a9a5dec5bd12da17143188f3705aa01bc20888871fed2e6655185bd0b8a173c2b585710c665104584833f06722ef41008b3f173609e41b1873b19c52a8e2de8ce70b8a173c2b585710c3e30bc19f83390402516c5cc8b07177a30cc154827906e6423c5514c33857a42625cccc2f0672516c2b8856b067e08042e786610ada30cc1c983551a660d8ca3c8b98a13342646994c338b9e16f413c8aa318660db46854c3385662a8a583c56b0ada2c1c584859d160125b6329864b0d6a25b4a4e4bf598662dac1048b0a977b1984873496d92da)))) (q (q (q (ReplayFast.packedGroup 6 0x30ec0ee803f02aa31141ad8b8b068e311c14d9275257a13d4627908d035208e452b81f18aea30fa0eec0db020230ec0bd8c36820302e4071820d1666013c4288d2d19fe04040ee85710ad63d1c67483bb18fe07c412d931a83bb038c1068c1c8203038c1068571017215ac7a38ce91666214467f81dd012601a406887190202326437886df063234e41c98d20820300f4443810124f51b7e03480d106361bc2106c0d518d20834279c4530421083605c820d008a013c1dd865f2652221c01e88510ae215ac7a386530ada13fc279819318da320c6398c7518fa15d42c484d518150f6602283b717f6162460042118ada15bc604420d8126083482880b8841b083401e80930422327c65e810102f63212108c571017215ac7a380930872115c22987a901a20f640d4821087b3214402286530b8a173c330856d1952329c65983d903ba1fbc2c487670dbe0d746578b8b0e36080c1be920e842315c405c856b1e8e024c21c845708a61984329885100d2034402283b70b8a173c2b687ef0dbe0d7410180c705061fc4600857517f60f6467285890ece2e2c38d837904211fc62b58a448fdf0a6c06347a98172214406880450ad615b46818ceb1972354c6b587a90aea162452b47a9834e031c14d8d3c841b08340d181af239e115c65c420d8172024c027803d0f5203ec428806700d60344022820d019610e422b84530fe2340c67e83a909aa1fbc09847f18cbe1984094811301f602e403380d10fe22f6c097850506324b8c11e8d2309aa347a3f8c06b0e161d940c0804519724b0c659420d8ae202e42b58f470126013c01e87a90cbe1984094811310a201a4141829b0fe21c340c0871b1952329c10692e68fe303ec05c8851009e019c0688bdb025e131c46c87f106360c6469b8d1d043e08f40af908d1a751fc607d8cf919fa0c5c10f8cf51a0208f4971420d8ae215ac7a3803d00d2034418d831919ca34740ee823d02be08340468d410812162469b420b841604ba3f7c70b0eca0f5a05cc0e11a29011605c81931a9601145e28c868ebb0fd4832475987f24192389c56b0ae233cc7a38cec8d1f03ac3ae45a981d6434a022c0b9032e314c05c8d4b0d1e011407181991a5901166a5865f0c96011425f871300ee15ac90380b9008613cc93d865f0c9612fc329888709f616942d48193241916a60c98c808b4b194c32589370d6a2f82022cd4b0d1e02e42e285cd17ea0ca444383bb00aa2c04232804518ce2c345e88924808b01544438bd523821fcc59c80450eb21da42398d5b1a9e2d8c64c4045808a15ac2d4859f0b4a1fbc03645a9808a15ac2b689950fe216a40364b398ad615b42d385a313291fce02a888717aa47043f987590ed214246ad8c631aa210f423847f38b9a171402a846500a601144438bd5238216f42b68c2b0c6a33cc03687eb0fe61fc459c949a9857221c5ea856b0ae23d1c676806d033200e46714c238302308a080c051020130a67a3830a97eb02e45fa8c23833232b260ec18119692fe620084712122140a5fac18101712f560a8814319352e6e268805c9673188c62e843d1a192cce07190aa961b35949458d548f2333d43c88d1c847f086c11f4b078ada2ccc59c84e70b4e2cda37fc0ff0372508a1e7c0ff28450c1e1b28b0c817302e466d8d4b17ea15ac2b7830720a61bfc5ea83ca860f0c1c63485c501d20f3c9628093253e418c06382bd1b1e17142e78b9b160e307c44e83951a260aa2583d4971ae10f3e2de864b0b9a197c2b5856f08660f3c583942097eb352c20687130cbe0c1c32584bf0d1e31a4583c329160d2f562e685bd01ee4972183c30708c3156c5b34307978a0c1c9b685c50b9a16f42b6843317ea155c28585b908c22f525fac0ef16692ce62b68b39166526f64de8c1097ab473c6344bd19abe10f46aa42418bc60d9c1204bcf8ab2296a5e6c55903b11bfe37f81d89797156c59a45678a8e0762183c65f0ad615bc32583cf0ace0f2a05cc3070172328c0c68cca81730c1c05c8b06977b35c4a4b8d6096d317142de8630960f2c1c0c6818b18892c1e61d81a119591bfe021865f0ad615bc044808700e602040b28713177a0f2a1eec55920e502e605c8d4b0b8a17342b5856d0ade03bc34783dd2052101c2dc8467079615143fa8bcb03b10f7618383dd160e32ca1eec3070dfe352c2e6868f0b8a02e42328b6907ba155c5e643dd8b9a1a3c2e280b908ca2da45cf83dd17352f2e021865f0112021c0398713177b50445de43dd87ea03642e6868f0b8a02e423286530b9e15b42b88bcb0e26022c2388d8f0ee22f543ab889d07320e5436c82ad0aa6085426389b107b92f2e077865f0b9e192c1e084bf02ba363c5ea889d24e60e643e28025256e0cd408f4bbd8cbe192c1e084bf02ba4ae408f46ff9a961a3c5b48bcf17a22f145e5865f0ca613d42e685c50172119437f8d4f1aa22ef47eb93208dff1bfc5fc8d5a8dff06fc06c8c290dfe1d6495a4bcb8cbe194c27a85cd0b8a02e42328cb7196613342ae8bca97a3352c5e7868f16d22f44637819f19592f460df818718fe31f406c83f5262e30a25e7ccb9179e061c6414bcf9972354c3478d5d07ea0364329865f16d22f1427a8d63262e2ef606c92a324ea32725b4c68f16d235825cdc68f1ac12da62b68439205210f46ab4b07831a34aa3bfc65f0c96) (ReplayFast.packedGroup 6 0x1cce3e68fd30f221ccc45f904f10191cce190803f008615c635f865528c90f4619083d10f6e25ba266c849215221121e8c8bf0ae219bc3c887cd09320f4444992f122c2237a1e8c7d30e7207bc16c836b05e90c863c888ad12fe19a446c8321117e4ffc46f916111263f841b681ef06560b649ce4321915a251c266889b0f9a3f4c3e9877511de0f443c8897f0cd222b402080430b061604323864d0b76179c34288bf1296224c4a6859706560b649e682070d5e14dc19085010252133c27c893a899b22b402080430cf2160c4a343d191b217943c8897f0cd21a14456803f00820f443ef87dd0eea1b8c7f086c506ce1ccc26686ad064e0c2444943d187a2226e4bf866911b21eae2f283710d891cce44d916111d10f464bf88ad07a2251c266c0410086168c2c085e712990f463e987750faa41ec3c8897f208e41d429b807b0cd21a1400b86ad0d561ccc3d5850107a2133418a92531185236645685718ae220ea462c03f0086128428584c0915b25bc3c8803f007a010402188c512323f8c456899c918b25bc3c88041008623142d58673a66e24322d5c6c700f601e401f803d0066006c020804300fa01fc7f184bd085e410c282846d0aaa11d44cb896107ce19cc6e88a031f9e3a5c7de8fc30292036c2d5927e918b25bc3c8803f007a01040218909115b12f421785050aaa11d42d090831f9d227619582d905e9225e2d18992910f19a417982f115d51fce03d803f008601fc3f9485180f601e4020804300fa01fc2d39337134d1fce25e922109851fc602080430cf6179c2c24791927e260c3c88ff88fdf06fc0db8eaa8f5338140dd8de68f4b198c2614791807e010c3b3c6470caa130a39dcee323363a9a392c8e720c2237238dcd811cb605f47264719829e39ea378c5e10bca210a35dc8c5112e0cac4bf4673934e14e449545a5a3060d7c39245a192b214e44934571857a4e2a282c03f0086142c25e44ff89fe204c29c880a89ff14f429f892489eb205c29f892889e7101ca1543d9806a011c8054329850e0ad2107c083010e2544058420da35e19e418141dd895e12dc33240698b4e17dc2f0868520be1f849798bf10f2a48b2007c32900d2003c10681dd0ab2156c2828045076e192c32f84bb0ca61ae427d889d17c1083619480d1166a055602283b70cbe192c25d8be28203007c08f405b8d52016a007c653065201a40078101008a0edc325865f0ab612ec0ee84fb0ca617142ac86d704062ba46b64101808a0edc32f85cf0b7a192c1cc827924e6130c5f1400f8652058c034800f01a201141db865f0c9602c400e80250202130c25d811f082250c2080cbe3001e01a499c80d10162007494f8329007a12143c98c6901ae3452034c069008a0edc2e6865f0b7a192c21684c3174501a60078329020216f42e68045076e03440348025085a02ca034c15d0cc215ac2b8864b00d2047c614815482030ca4007810100d20e640aad28118ba03646874101a4e60ca400780d10b9e00941cc87c480d300f42b8856f1545003e62980dd041a13d4279815511b2003c6868c8f01ba344426880b9198e034458480dd01a63174068804518ee060c65587610872434a007c4f309ea055446c8c5301a602e40688045076e15ac2b68101001e1cec1cc8c8b18b6334c66c8cc51a8a334418d84d1199a302c14d8bdd21f249cc5e1400f8202314c06980b9001e21441cc8c5a801f040427984f502aa236405c806700d601a402283d90732334c6628d4519a20ea426883db25b61d9c007820e87b3040405c83991915040627984f502aa236405c80d10e7613fc08086530c961aec2d08cc882031cec329864b0d76055446c8101113a15ac2b68b6116ca2d541ec8b0c8b4315b46698cd91a8a1aa45b241018ce6194c32586bb02aa236444e8b550202141227fc73b0b4213fc65083191a0d13fe39d83970f210556329865f02aa13ea279c4f318a513d610680d1166a0ca605c8cda841b314c06e80d301be02e402283b70b9a16f42b6820d065213cc2ad88d90aaa322c62d8cc719a2335442884d51a8a10d45d644f381be3582194cd610ca6197c2ad855518b613cc27f420d98a6037c329865f041a13ec27c854504223582106cc5301ba034c05c8045076e197c325820d09ea1bc438c85a50652322a38cc56d19a6318c688855910a214148df8bac8de301141db86df8b9a16f421a45a581ba034c05c856d0b4a316c6638cd110a213446a28bac8b4b01141db865f0c960ca62ac8505065113d61068c5301be01141db85cd0b7a10c464c8d4f1ab6134402283b70cbe192c194c4bb1741083662980d301be01ac02283b70cbe15b42b7864b11b20fbc64c8c611ab6357c22e8d5d099e07c465a8329098216920eec55b03b907c626780ff0376508a0eec8d902ab1024456410182ba2f3205cc06b01a2011406d80d5017204046258c3510a2314462084f318920ea42c481551872077461d80ff034607c41ed870f17b507c62798c49008a0edc2e684d509a2313c62684570aaa104494741dd808a13cc62483a906524ca461b8c4f035e135496c87a482ab036c08080b91896314406a8c3510a231042798c490b120774027927d02a90776022856b0ada01040f8899282ab040406d80b901aa30d44288c41189631442798c490b12013c02286530cbe173c330856b0ada)) (q (ReplayFast.packedGroup 6 0x1a243554673806601bc4da84cd05eb19c4a3a413b806604ec4c78033027600f4021935f123d04ee19082f502761b9444142f582761aec33982b1099a0acc2ee82f50c2e1c949a642f58bba185c17a88f5276a209a17ad2632716213209dc7c1099a19cc158832100f6005c3cc87fb07164e2c94c882f027621b41b68fe10fa61ce4266866d0d4e0c8403d803d00fa0d0c42b82d9065604b417a825f1b211e6635d8015064201e406387c10ce60ac4159838b27161fe435384cd064201ec00c807d04260d0c419832b07021e623f8c5dd27691f0635d85dd099a19b419087f105b21f0442d87fb06c60ddc9f547c18bba1fc4195866d0f821e44476869f20c2239a3f8c32110ae22d49da88008f7b17743c8c37526811aee3c8806f0d76307c190887b0ce610e4266807b00f2005400c807d018e208c10988d106860b64195868b0f320e2c478836322fe4f543a790d110891e6670c82871ea11e46037832110f6208c1c088d08d7701bc8a3898c8ce7133403783210ce61aec43d838b11a223c41b185ab13521a7c830898c8d77133433986bb0dca1774392c37326821a6421c838b0e491b968a388488d7717743398373099a19c419086bb0dca0e2c3fd885710b60b641b193ea8dcb17741b9867126820c8400c807d0716084c45a832b0f824e3c5c546bb86e60c844419341071623d2339c617247e4a6440a895d00f6005c09d832110e6231c1c0943a8aeb1a549b044cd913213341908853006622c403c8015003201f483080cb112211043ff8215114202ec44482091c29133603788a50642214c01988b1003201f434f8699042a22844558e6b1111127e34c906100fe006c22083e900f6005c2a3851524a5110600d807f093d07be0198321110a167c9c7887680df19cc03785e9111e01bc2dd803d00821e8c0f78033108e0db441b9263109d07be03785e911760b6403e83210032084c854806f0b76010c7ea803d00821e8c30f803303de213c41784cd1086498c10484411e6615d47ac41ef80fa0c8400c821300de16ec0218fd5006601ec03c803d008201fc0f789a7101a21d4931820911d236cc799825f0b5519ce01e80410f4601ec03e867306862224418837100fa0c8400c821300f6005c7c38f5b063204dc764467380fa01ec1a18017002a05c41b786bb007e00f46de8e7503063bea333c32b1f0d18f67b88dbb04c63cea2d5c2472159168644b85a70b3e26a22c2c01b00fe487424fc6110d3e44342a383e70b2909fe0ce8dba84830104021858283df07bc0208f44806700cc2d08667048216ac2c2827f093e0acc31e88b484ff16142d580330b42199c190827f10b51616019832110ce16ac12085dd0ce622d41b485848ce700cc2d08667048217dc01e8041070618f495682b104ee20dc9ff88471099199e333866f0ae2251a31ec5a1048217742fb803d0086412c3f0878526de18aa2d5c5a10b560c8445686730dca214c1b6863c8dcb09042d085ab115a19cc01985dd0bee22fc449869107062362339c033107518f6019832110ce224c338824126961f347e98033209622fa2d5c03d0082093493345a18066240a2c2c37d0f2100ce4b7803f007a00cc00d8041008601fc2c288c5097a16842d5842f08da11d42aa8a0307ce3f3c7a48dd11d2e3ef40a48fc30456036c93f45ab807e010c25e85010b0a23142d087b70482010448c91b90ce5161633d86770cf2090401f803d0082010c25e85050a0216142d085ab123222ac3de8fe124ce21322d5c67b237216ac48645a1807a010c484935f0b41161612087d30eea25fc342922f12e509fe2c2885684830c8401e8041048218f4372827f10be223c41c87f106fa1e623f8c9030fe224342f0832110be00f402093410f331e6446d427f84fe2102424c32110e509fe01e804104fe46ca372c63d048201044a68915114a21247f185f1132e1784372832110f60e0c46846e5864221ec9a088f1049a4a1a31ec2410c7a1b923c8c247278918f601f803d00821e8c184863d10651b96120803f00822344184863d86721e42120c3210082230c120894d10f624547f189970cde127c45688f08483248c3f88321115a090443a885b10ae19bc2c242418fe2179436386050486090482188e70dca0d9c31e4241921a090446d49238cf20c8443389030ae2251c33788ad093e237a461c5e50642248c34888c310f622941c1860511b319c49e948c380fa0c8400c82130082010c46190a91faa01bc2f4885f111e243486c891091870c8402080431186249c46c8fe105b20cac1b687d30f9a1ce47e982f5209607bc433933710e9249e48c90431821248e468896f2086242246cc88f20862262461c6690ce222aa423c03f008242d442348ad807e010444dc6791fd921164988967230a26a2406c0431faa42a44c947918cf200fc01e80410f224ffc7f688370f4623c23c8c03d0082307c3d1884c8e6719d42b845b18aaa10ba2c2c6910b6115c602080430bda16121e8c5f70c4d0c8619083d10086010499b897286430f4419080410086251c33a858287a300f402083d112de15c486f89030f7a499c1b8883a8ae31edc19043d192de0f441938321007e010c2b883d1064e1ccc29b87cd1fa61e4445f8691108a1b2c1c2880c908b0c843c885f30bee180c2fe894d1246252c854847f0c6218e42e0829708cd) (ReplayFast.packedGroup 6 0x225c1b88266912f091412188f322c22202449c5ef049a4e1c0fd8e2520cd22461a086bc8af700e401d866f0af504be0dc8145062e04bc965900e911f040c0b74015802a2b6231dc0150c75222600a9450910f0054a084885802a45c21f1c01507c513ae00a84ea869b00541a64883802a2a2a43dc015212921de00a930690eb00549864873802a422a436c0152485219e00a924490c3005488a485f802a3f9242dc01522dd215e00a8e0890a7005485b4851802a43b23e5c0150f95213e00a90008f7300543dc479f802a1e7a426c01511451e4e00a87928f8f00543e344c5802a1312424c0152091211e00a9040908b00548264843802a404a018c0150061023600a808c90831b0c0b9483b828e2e6a41cc6570d6d16d610485b4857300d413082b8906f4864282483384fa093c126816e84bf371412f8f44906351c41c1837d168d20be32f940f008917fe36093ae8b6b17fc81d85b4904f005420890809047400c0e181b11d5904be0a2812e902b051c268843d17f1178e21f81c508e23f5c96441cf86ee073a2bcc5e30af11bc608186f08dc3013437043d782ca0f5a106c1610419203616f8e568ef3198c9b2466b8cd61de209dc65b0275169612285a48c7f055c0ec44ad86ea18fa1d7c4ad075d202616f807a900b1a84a464801871a41fa392c38d0e491ffe33c91248ff719e488c43118cf20c42186c67906191a0633c86808bb312842ec47f982be058435e47f38cf2492a3f8c67914d11f0e12493b68f8309249b347b7a62205c23d1c5c927c11e6633c93568f2319e49ee47658cd61f0a3aec48f23c51cd601d927e8e6719e456f44ad8c9a12b2392c24920f91c86081906c8de30574808916102dd1b9e137931a8dc3038c3ae400d838a050407e84d5001a49c22d9c5b31e523cbc0e48e068b6716cc7da81b11c7116ce0da81b31c590b6e3718fdd05b6485c2d983488d8b0da41a546bba79a1b9c8ad41e38942143c0f146ad8b76170423246738c1e417416385c3135d0ca61108721065113ee323864d09f5176602a80510a1e1a7427d45a19da210f476b4585836206b46f8458188ea433c231932f23e915d68bb846488bf042491a90f888b7117c22d85d6861f19e418744e389c644fa0acc159026e04f4278810c8ae3227c22f9302819b10d4219840d01da126a064c0151fed02766d680cd0192126c24a809d0c1e426a1ebd0530a6507760b081dd041902fe6df8dd30d52373a006c6fb0eca02fc00683d683f304840168083011607e498e93928a7f00d406986e0893f4b7425e4441828e0172190d339016609cc953430b8d860b7c92442418cd22faa0f7c5390a7e28ea0f1c677097d04ee0b084af0419032e34e8677290501fe15e9179054e077c989407d9d06063c6e2407b8cf20c2a03cc0ed23c9010e52a8a0906f22872020c147026100fe13b827d03c2080201ec01521161ada019c5e72655006e33c839306120c3411c81e303fd006601d83fb0ea9005601f8369007e0104193803d0066437c3e987cd0eea126400a801b21d6010c00c858511ad006601f803d21be1f3424c801b0fa61dd4020832700fa0c8400c82130cde42ec34581ef0d59010e19088772176233200dc01b0642220c85d88d4802b005400d86790fe6250a01fc0cb002a19e401f80432756198c26188de80830054020803f061100f606580150cf20104021803d0b0623a201ec01500660c8403d8079007e00f400c8041008601f403f849f0276441c4d3938b0426232c18487a305620dd41938997271e17ec2ba89928277127c00a80410086110409d873510860d9c46590bb0ea61f5c94b801b133904ee120813b10850906220801b0481141633c86b684830d9c24f8321003201f410985050f5e09042b890bb0ea61f5c3628669027626722b8c8cb0bce2342120c0150cf200cc03d807900fa01fc30f85fb0566189c12089a7133a4e3c2d045059fba1b8c85d86c50cd22352266c54907cd127e00a8679064221d42b8885e8883005402080430bb21cd4378413b8082010c00a86790b05032e456801480df182ca21401ba172005200bc06f1c75005628284cd064200fc02086bb002e421409d801b002a217c43b85dd0196220c3438e99110e3d2a09dc0410086160c9a18580802b006403e83210a0a005c8428215002a01be7db828b1ed5006e2828017210a1aec03785a10036032c4d6859d1339032e00b87250a09006e488859d12190056190801500f204ec06584cd007e01047058de105e6389a00bc01700fa01ec282801b06861e641c5801500f20c8409d80cb099a110446e88f522062012220c6bb0bba005c3cc87910999005e03e807b0a0a006c1a184cd0f320b6400b813707160dcc35d801500f20c8409d80cb11062ac43fd885b0bba0cac1b191051c4206dc761401b8642006c439850507161aec266844110121fc446d444180f201fc09d806f0036126c339401b8f32141403d8017026e0e2c35d813b0882127c00d87b70f81006e09d807f00360fa4190886110be21dc3fd886d0e660f540968ed310e91f0626687bd11bd1e66282838b0d761334190885710021fc445a4725807a010c9a686e58b76506a35dc06f12f514160198505131d19ce01e8043085d1416019806f136a133433987d30eea25543388033007e010c3db8505097a26e44b5850110a2))) (q (q (ReplayFast.packedGroup 6 0xc6419743f9923e3f241fc8fbe923f100c1fa8fc4923b08e411e830892333ba470381b71d59245e71a81ab1db1245606a8e349223168c612490d887240b23cdc5dd0cd21e6a484c1451c8d241e7888f2b03463b62155c2551d5e0aaa481c055080e0232480c0471bdd23ee07e813287670ecc261483b809220ea3accedf035638ea3a2c1b303563912199c04d0eb1001e01d83330e8a1d1c379800720c923d6202928491e70a141448dda91e313bc09f412f81fe04ba23bc5e908ed15f62f7857c8eab00ec3aa48ed82ca475239ec3350e7923a633c82ff0cc9239e7aa82211ed9238611a8212865b4b2c19647b38e3606543d948df830a06246bf471b9b461c6a46ece9f1dc606ac6fd48db91b606f40d381b91bcd236e39d81a5034637b2004c28700111fbe3d487ef034606a46f8400d888600323d4c8db0fde1ea246dcdf51d36071477248d987ea10ec00648cd8886233231ed47d087e10ec719425f8c7a36c412f48b19bc63a4474b84431cfa378c72a8e471cde051445848d78672519246ac3bf00610a3e104853b07aa0a3a469c1a11b5523460c38e628f8f152495f478b8f16123c24887c701920b4c1d14743849215ac2f785d68b6f4534825450d8942143426044478206467a147c0bb0c0e41c414787430b6e111a466c0d30019141e20282310d52141a465c3f52581231e3278663097523160a6815102a63962461c5c70ba21192460c5cd0b8a1192050c09b01420ab245fc42701e610340ae92dd267249e4046802903ee1df245ec1650a5922ee5ac832b183d1fbe0d287ee9173021c9ef418f9c9e3b8c0c78d9a916b060c0be8e5c91630c647f448ad8a9e153430b934c85d3478417448ab9d2e3c54454c17b1e5d229652188a382da2e223cbc797182522864508d85030e3672450c18b033a394244cc4130c26119244bc37d15711206102833f0d790ba6174817688f7120423d808c8f2f300c52147778eee3694790819b1cb91dde3cb81910eed225678a8fab03123742432c33924320c2410691568087010c1bf8864912329ec1c289c0911b021404582d691031a748fe48739df23c443118f1690cb21945af486d838221ae0e38ea290cb0ddc5cb485590aa2aa41c389ea90ab0e0c1c289d2909700ec01c80351b5d20f641e8b9716be0dd457c483d907a2b3c1c18b44907b0df41bc8abc904b1fdc5a483871401208656b89d7070a2ad240ec37913d11fe61c08a228fef0df41ba837b14211fb627a8bd68fcf35345eb47bd853e36b42eb47a195560e1c4f64797a77639fa3c6c2e103fd18ee0ea878d0a4e156c31d478d83ae21b424792568f171244247886c8f03199425d83b700891dde72e81951b051dae195868b0d5d1c7604491268df308f411d8276879301ec170821285b7109c1e4426d81e609b4105d2a725c902f6074929080170d8c16d400984421c7437c80bd0012002c105476390e64d1a3afc161096a47523aec37d23391cf61ce868d847201ea320c25307120ab22fec69b0cea1ada2dac69b0e4516be2fe8640882b10541da457b823e00ac0fe4539816a02dc01291888a130dc441e44d78cee147c222c6990d710bde19d901e84cf03cc24b41239b2a373c2688dca80cb103424b406181e20b5a000c57b04ce000403080651346254c852891c80cb25dc01d8045006e1b048a387110d3245d417b86750d6a1adc2938515067244e41f68065088a203c43588c107020824091838b1cd1111601b892110ca22f41ea82091cd90bde8ba89448247230444a87bd11c10196083812280c70f5429d8e3080c301848ba894522ea1a64388914712ee19d435a86b70a52149c28a913f067e44e41f680631faa179c305875d0c61018e497887910422d6440e896480c3268c3fb89b300c62472000c267000225c403088fb214a2482031c6750c1243f42628529112101862bd826712e2018428f893c80c3018c48087ed0cea018435e4063a1aa241a000c26712e2000445e90a51171018687e8728800325dc2bd875f07aa17f434687a70fc241ec2c587df0eee1ce429c873d0cea099c01a80370b6a0004030806312021fb42f690fd236a3fac6e58e91084e1fe47df86231eee214c4324063807200dc28f90a50d7a0c9c19c888d0ce20bda030c06500c616bc3c5878100c204b441040018af625dc1ea85fd0d1a1e9c3f0907b0b1610e4133800100be019403180350c3e3f542f38f370b5e16e43d08dcb0dee406c22280bd1c65111629c868d088a46043da8854888b14e41ea85fd0d1a017c03280630fc21f7c3b5907b0eee162c2d787630f161dc43c08061025a215405d84730889018603080650a12135a2dac3830b691d7e4ab873d8a2a1a744d2457b84ce266c4a790a5122d099e1338907127a00ec02285e10cde15ec3c687970e7a1d7a3c7c7290d791e3633b851f01120f0425d84bd0cb619548ab92b08ebf147c01c80370d7a0c9c19c87290fce1fa417bc2d905ed1ca61a0833f10a20d342b24267922e25dc2f0857b0ebe1f4c3cb87290f1e1e34133884b104a22a444b888111a6163ca0f84e6912f4fdc17a8c1e904b17842bd875f0fa6437c44b88251101225e8b08896904b25dc2f0857b0f1e3f4c3cb87290ebe1f4c133884b0f1a209444bc36911e5209688b838b11a620944db858f0f6a139c822893484cf00d401c8fe11152) (ReplayFast.packedGroup 6 0x405c0b946898d6614ac2d490a502b64a842808ab5076e103c4db88230d111d664a589110eb228a256fc40f085d1ac635986b1290d28363ac8f308b5316a40b9815a9297244479846b18aae0f5a2d4cbaf0aae0e2c2a4815b25424d142d48823144d16a684290d30b524394041861904a61ac2359c15b02e6056c4bf80951296147c2aa86990d822b7c3598a0d082e4da256fc69925fa1ada56ec1991d052b0e0cf8f24941b26b44a5497f929615544bf91f5135b147c5d1497f82b6498c0b9492781aa036c6bd491786323b52310c5dd135a188448b44aba0f212aa172c2e50061188631089269297056c34c8f3527850a3e1c0828e922f245c7954923a35a19dc561415b941a056c2a485570aaa248c4a586d315be1b0456e84b5096e12bc852842f1336473c360866524ea257417e82e1123225fc14a938e95bf1b0428f8add882e083256ccf1f1d5a0c6478c49b980461e7a4a5c15b124605842aa85570a9228344a589b9239e10bc4f1c4b5287926e693a873b210a05844dc85312056103c8b5897e93731cec84289a7a14a25fe49b894d9e2e0604798494b8d821a6428f934d0b8a0832128d08504a1248e0ad855711a11fd60a0814b1d851c064e0836713d9056e0ad8be28aeb17d42fd89e288532a4425a842e82b728342a686170d8215d436989231372056c0b08a91096a12dc49f897f133645dc217415b924626e41578a0d0a9a104c30b86c10c3e1fd4208894b0a66056c4d38701085220bc3d2894d094a044a4d3c92307ae1c6a3fac575134e1fd44f8c6c122ee4a2414d8bbc8feb269c49183d70aea28342a684130c2e1b0430f87f508ca24fc0b3838d074a22e4135930a934f248c1eb898d055e15d4506854d0826187c4aa8a3310e626a40be89e8924715d43698a0d0d82248c4f88a5b15ae149433b89a6929b47fc953911104962532150c2a118ad2b5e6118cda93e312d429286770d82266c4d3ca030d6d248e2928a0d0a9a248c23c81d911a3269c46849238aea28342a68ad7124523464688ee892471c4429186770da6104c30b871b2512119402a892313e12b5e33b85750da62b0e1ca86b695733c140d08da09547060c0c28dc48aeb28342a684130c2e1b0484293c30ca61a6489f90a51546058454884b5127e15d42174aa387ae272449b8aa2956b4dec3b386d89563394c0cd8d9e955317c413e4aa39d323cc40bd8f1695173b7c75e86231db129ce3118fb680133de47b28f951db238d406b8145001129a618d83191f1529667678ebb062a3b0a52bc33900f5241e4838a2894ab4a2448c4a4f836e3c12519c38d05ad28365068ba2945f38d478881b71db128365d7851d0a42155c506948b142b49e4427937c941b0e9491b948b258a24645134a0b8a3e2eba504c29b113d280e95882fd03b9248e078803c920f26a443981a3120e248c3118ede93e326a4439817f02f63a0a4e4c9c91dd23ab40dc8f2893df24dc7e449e99b76374c3118dcc93b3194c9e149c993923c240d68ea29393069c87f49b980ee01cc29949b5936a39ca4dbc55723e526d674c86231d2926ce0d28e2c935b27bc509934113b1246648c89ad1bfe06ac75149af863627524d6c1a5034637ca491c9231df117f62fe8ffe9353401c78d49a7832606640c08e4c92ff1fd4232897f03b925163fd895c90934d1439b81711092251220bd36d1335029620b80a493472ed42d18bb0933b05cc38d499b8b7a1734216478d8f1a0c3246ac84711aa25323c6c78d0611265e43a830c932705848eb43eb8c2e51dc1f5404d809201324c7c07700e614c2187c2e1061d237e04280810a6110c6a4884308f67059c1a1471b8f661c6c46f8d971c91263604592049307053c39a497f90ee25723fac7f5118124ee05680af25d91676506859d14150bb618482ed127627aa4bdc26b04e6175a4bbc5bd0b9e09f24b9c161020e477c0ee4971a5da02ca4b7c5c1228125ae2dd93be92cf169c2d18bb692cb102c1f64961881e0f2a4aec16121c5255e3d4893712ad256688f861927a1255e6d4818b1dcd25562f8843292a73afc7c0831b1e9d09d613a92e884f7170413d49518c3e2cc42d38b2e929f0d8c4e2494d806221141da4901a5a619ec10042ed85da240474082f11e850bb648082ef05da3992480cf3d1cf20bcc7c2404d809a24024a5c4df055e40221f5c3eb28c1251e231840b0831251604d84669287059c11d8342926f24dc52c85a314ad24fe205906e905f192c417493b92763e2476583191ebd24ee49d8ec1062a3ae249dc31706363d4a2d2ca33142a28bc4f889c90b4e169246ecd05149d1cee46e873a926f169ca3747a58c9e1e9249aca1506c627c2310c62116de2b7415993b514e524be2e18b6c91b715bc85e4829911a22e4299466b8b364294335481b809224ba20cc61708ce118c20c83ea8887110c7c6466b903e204c414880b0cd6206a128c61904a11cee39d88db1bea070c74d4689982228f43448c110eca293a37bc1a3035a06bc783453fa62200c2060c53f0dee0302498c4f307560ec2497c04b008e37a2495c053046a0232493cf1b1c2e06ac75e49239e36068c75e4823904638b479481ab1d9d05360a5814d1f2d23d611888f48e33231438c491192223042490cff90db61b642dd8570922b038c48a48dd91b623740d881ad1bc9247e40e8ac2865f)) (q (ReplayFast.packedGroup 6 0x2daa2d4c831161508fe4b3823e8a574b14952929e855316ec2e182a8857f2a4c1598ada85770afc15d808c885310a40c681991dc910a679181811e05106e8ee821b05c201ea0bbc10324ca0b7c0bb42e98472056a157d31b290d099e4eb881d13a908162ed85df1539056e3c68204824f3fbc8888358814b099c7748ead03763cba006c0ed21f10006093800102b6029485982e911fa194c30b8b1b221a1b0494482af128e1044548847500190ba6052815b257e0e2c0b981272915099e17481a303523b7211fcbc11775049e052815b16364434859841a814b056c0008161014a08fc29593f5014a00040b0823f0a62103c99a88df024e056c13385b1072e10a2133c0a5047e1a245d1423f800208fc0ad92750b52099c223910d014a42948e786b284cf08fc0ad800124ea049c2d491cf096a187c88680a51196099a2d4c23f000212d409380a502b6058495985a90a3a0e5c2148a148b53058459d4429a6f61b7211fc23f000212d430f815b221a02940938161105a10a446590a50dca1b74466838b02e61aca214c23f000212d430f815b221a02940938429119a099e3ac90b3105108fe00084b5014a4acc093815b221a0e5c8998173085e268c78b89a30316374a093c0a502b600040b0823f0a564fd4052800102c208fc99a815b221a18f48eb887304ce14c420786c7024e45ac8e785a88c7b099c052800102c208fc4ec45b198d64842133cba3047f18f4000844704ce18f4052800102b6443411f91cf24ea16c2359c94d096624da2d8c4b3134d099e0ad863d047e187c2d8841104cd08fe31e91cf000212d4052815b221a058436392b3167642cc28e823f214a4dec36e838b02e621cc2d4c6b30b5227ba11fc0ef016646a40138025256e047c19a81f5047d1bb604a888e8d671acc7e785431c751ace311866b831a3dc231ec001096a02940ad910d24ea42cc31e86e5214a10bc36e92b3213e0e2c0b9948912ad18f60ad8001014a058433592b3221a18f44d1894c8cd7056c0008161095e18f6808915502e516c62b08bae895f27a40c5887285db0d9c2d540a5814a056c86585c522ce1a6400086c10726083425b86b6814b056c86586c100021a642e280a5131a058459d92af14065192052c00124ea056c0b080a505da12bc8eb45a586720e92257d0cb0b9616ec36085c50d3209f48b390cd21ca0dcc25a84b7095e147c372866512960d442d842ed8002056c86585c50d321b04106815b2196029400092750c3e12d428f86e50926241a052c15b219600042e286990d82083428f815b22ce1a644914001a27e0002026c1b3035e37ca006d177009900060ad800d00022342026c7c901650006000815b072e443495f89650dba17242dd9167256602940b2850107ae0134216840f0a620e5c36e85c920ae16ec21683b722661b6c0b983990cae0c3488690b31ff61a0c95f916705624a241fc866b2536213c10e82390b4a28bc17645a58c7a1acc2d28e3910da38b2335c66b13021bb4517404d82ca285428e8ba28003056c000800d91da05ca000c001256625fa000c04d02ca029407781d902b6187c58d892d219617248b38699072a16ec216910d0d4e00044b290b325120032026c0a502b61a648b3839501de05940ec94651745003602685270a3e26d435b83f90fea003433a88b1079a08744dc4a338c7a51fca3e4a0b94162b747314a0b83262b0a4e3c23b0f8924b6208855b240100361fc8e351f7e3b647e38f7901ae0032458c63d26e61d9606c80e51c2d1bb631e876512591ace31e80d9116200dc02688b108e21dc43fa86ec80131acc00442af855e03cc2b0497f936a061c43948ed871644ca344c16525662b7c29840a5a90e1a240ad80a5256647d436e8397122d1a2689f815b221a029485986890836282c95f441b8c2e4acc4a380e9018e00a420d945e8d13056c4bf910d0c3e23b446689650d1125fe4bf89c714170e2c4ce49f19d5a3cbc0e28e06938f25fc1d0499d82e623424bfc0a52566245e4da819d13d123b6208946a919b2824858889e8eb350a43ac48cb8ac21474a3547ef81ba037c7bc47a38f461b6a03ec07d1e491ea601683ca8d131a2431e8b9e8f471b7432b918c8d130fe476c8dcd1d2a3efc7e388cd1c690d964e383651425188611482231e7110c648b8f62819b10ec46540a582b62c6c8b3838b014a187c86580cd133a17242dd86211fe223b421846218ab647d22d8c61f092618822d4ce35037e3f1a259c7a90fde0ba675181af1e2903365d180a582b6432c58d86990d82187c28f8a0b09660ba416f81730b92172c2dd84350f4603341df8071014a21d2174c15b2196282c36086990cee12cc2e291670b520d4417445a982b6459c8fd83950e350ba636082e88967171425986e482b7056c3448103233e16a4344816112fe16c44ecc531266a2b7a2d8c4b50b6210a24dbc411085d26360b08a030749252e3fd81728d673b647b283191f291ac68d58f248d13056c36086b10d124ca48e7854922ee27c44ec46898d12252c2aa855702b61ac404a926d0d65252e0ad86b1012a05cc0b8810f127f0e2c88d46b39352064c4da46898d621acc0ad861f0a5620bc2d4913b0d121044900861712964dc2344c6890daa16a489d86b30a5620bc4c682af02b6187c2a68465081624fc4db8167129628cc1d2494b8be2) (ReplayFast.packedGroup 6 0x2f8a558c3f707fa3ee2539cab1030a06246c3442392a60c5c18a8eb4824b40ac092808125a90eb621183ac92bb13844ae493b918a44aa105c0f3041504d634e8057110204d2144ce411cce0c6c73b4047808e0a24870411389520b9c089452b885e4dec2959382918b191c32684f88fe710bc423893a8a3701243f945199dc6061c72e44dd89ca1372229c43d178d052e076845282930524462814a89370dbc539445388a6126a0a5cf1d0296053c72f436b8a361464046436186c20dac53e4afb8b46169c57d4c318942500c9cd4c2f8802017209ad02b024a46bc09a449b8812126a194c0d7065130b677d81871ce930ae73e8eff030636fa613cc271e0930a60ae90e2807f17c401f4c2795463a0a612c409261d30064b28c008ed719b43b54bf597ea2e32539c36914e52aae1b783691555307614380c294f70dc41b78a7a982719d487e457d878a15f2605cee30316369205ac0b5288e02da601c77d0ab9300684383ee94eb0dbc1b88a7497ff12242f4843297f7183ca1f4a7786e20dbc53b46158c2a0ab2393c2cd0e4d2fe6a43926529152dc65b88bea97eb4ffc5ac471f9b92067474343df8c260f7c38f479b8caa1302355c6690d551a1e42785a48c4b1a149d3458d898a40d22c5d01907d911be000855e87a7177433485a30d0e4d2c3cd87d50fa641ec3c287750b1a162c31293950d5608841e9846f02a601725f8c69b11ad2f863ee86e314cd2c5e1b48b168f5b1eb49c24861a04e21843fd4bdda0221dda5edc6570d712f562519128979b036498b91c2978b3ea476484cf1f5524464888fac973b194c5ce4bc38c1e0b1c96349458d86251250ec0c9074922d630782c1263d1d761be875d1fb5063e50e8dc482f7063c45a8da502f6360a5e0c0f104de43225decf0503023c92060c047018117062e085c90c612cb61b78b2c9777193432a86b6976f3c0473f81831b8124466088911184d1b963728f72876751742dc83b2850b0a146dc4b319dc206ec7524a9395262cc47934bb196c23b8c0e38e9a975b4f5c14a4ba1844608b47a64b9f924e034c7034977859e4f9a474c97711d209da5cec64b0cc2197c3c04b9b8112020424d4b6ba70245223a1cb6b16ca06e46f845938e8609242c941e183c226221a7d213069e09640898030929f253c78a4b6d9b5a18bc316930496d706f45b2494f9d2e06147d54701929e1c02549cb3115252d967158f07036e3b324abc5e912ad20961c0882496c72d8c0d3935c96c73c1c0d88dfc96632cc437b8ea1036a3a7a5b0c1bb03823a9a5a4cee91c0e06f47944b31834e068c7664b2f9f6a06b476e494f86da253a1dfc7451bbd05560aa87970a9e10a4598854f175e0efc33c934f17c62cbc0818b55013614bc5a44b55908a44a40184b2f8cf212f43ff889b097e0f041e38335066e218442281ff109e025455443bf975e2cc42a7934f17c60efca438103108e47445aa8a79165d2d562f89069238d0efe223809516624d3c5f18baf0a9e12f41df803102121b0c8bb8b49809a290a599c24d28b106ae7158ecd03563c9a598c79702e6153c2144b2f9e46065c6e14aeb81fa508a3f8c7df0eea1f843ca85a70fe2198ca0a4a7986de0dc453c4a8986e20da45444adf86d20dbc58c4add9822304c5c493ff16ad28760cb8f248087010c5cb8a1d070a2d1256dcadb06da427256dcb1906ce29e2174c26f05d12b0e07c8ac2956b03cc55a933895870c844bd8ab5a22247a2549cee503723aaa548c6550975234e0cc88d2923f03cc8e947f9904a1fdc48387f89043247c41048f582a623d21dac40d08120ed2539c37114e128560cb8f20867b1784364433b867a0cea17bc2f721d1121e24684870119280e125803093e338140e18eaa93df4ffc5ff49d98b82172431b48f39e0e3a140c18dc691ab02b446a463da3d218da142c8f30c7a0a141448d768c7b18f46bc48f391e6060c4ec8285051237da4eccdfb050e3bba479c8f31cd20a1c6ee49b99bc60a1c7374689a8921a2204ec0ed013926de305931e934f3b5476f85891d7514fe9048e71021214fa4d1cdf3050e3aea4cac161081e12d429a498d882218e24bfc40f136d0ffe02283ff07e635521a4c04f00aa118a168d42d069209144df42cb85960b4404649678bd218da4abd1f50c690cee19d808c8ebb3f7c3ae494d936226524a3ccf105250a7614e889e925b0c5c73e4923837e380a483c81d07062082445c88b050a0a2470a48fd838e07246f948fb9d0e37240c18f0891bf237c47d81b9037a37ca47dcdff03863a8a46fce2d1d9e06dc78443db87520fcc1ed48cd882633c2465c8b1197606cc62c48b1834a06a4632404d809a27c2447ccc10382350a026c04d28a921b6084919e8e33369c700441ba272106a0a4c1490e3120761ba881c886f050421b45b181de16c2418c549271920b60a088fa9053057459d42db881a0b6a09dc6550275110602484408fe7051ca2244eb805613aa194c04b06511f2634387f28033037c00c40698cda01a21f1c6a307c51d6666e8cc1035235ba37ecf191d7606ac70a437f870e0dfc41046e594e63ec2359c0f709350ad62178bae8187035c06186fd05691a2623184dd0b9a1714233427b8be209ec21a463d850e36d22efcfc723e23df22edce87030e3c22261c055006221141d584c28b5320c42d48b9d06ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15bc2908cc3125601141db856b0ada1e022b7c4730c964fb429cc045076e17342de856d0ade08fc5688c5f047e122c02283b7082215ac2b68539105e14841a6821d017249cc4218781936233bc60a423f847e35c205cc0b9008a355c4c18d2488e7192c2b6856f08e65174285878088e701141db899b0b8a16f42398cd90c6208fe101856d0ad608fc5dc84e7177d11ce05c85c50b7a18c402283b71a8e266c101856b0ada35c46b0823f040601142b5856d08e62ee45df877109ce1d6c2348d548f0301141db8c508eff080c2b5856d17491bbe32c8b9d0a71192e32c8b9d0b9a15ac2de856f0c961afc8b983bb15ad1afe32c8b9d17451a1e23f85528c97159432c8b9d27da192a330c05100aa080c5808905161a15ac3308b3917522682330cb0104060154028856b0ada25a44cc89ab09ce2c32325c77f0a7335c4214c2030ad615b45d382030ad615b45f7410180e6040220bc045076e15ac2b68cef12990a8619c8ada8407080c6c782a102ca41cc29c42a1831e105c6c78ad707760a842ec899285432b5c33082a10b4a1b9c52b42a1882e080c2e28ff3054210a486587968543105c29c820300ae153422b82a08a73080c02283b713362eba20bcc5d040701141db85cd0b7a080c6c7851f086a2e8a101c045076e17346c7851f0a52080c0908025082e03bc2ad8970882f363c28f8529040614e44c98ba1235e149c325841701e61a1c4b6464b967a4b142598a368407363c35f82030a72149c329864b0ac203cc39b80c90d6d1afe6c7851f008a0edc2ad8c50840714e445585390a3e145402283b70b8a16f48658203174607bc5688bc68a731e0429c86ef116514e661b8045076e1afc6c7851f0aaa46bc4c9899b0a711afe02283b70cbe1afc6c7855518a3266c5d14539a70e14e261bc1730f022b5a377c6590dde30dc28f8b9c986f194c325899312cf4e2435c47818aae192c3298045076e15644cd865f0cc219643c08ba2893b01dc038849c812f063c04b860b0d82259c07884510bd250ca4b3cc37012e182c4b38bae986f025c360860b031e03cca2184509743007c0398120812f2e1c0c7803f0b9e2b7416f938706b6172c04b8ab524da30d25c3ca13031d2d260b991d1204d261e60889870b3e262a596d413142a3702187d1dd061e084a02cc0591e6d04be7898edb1f663e5c0978f7a960f296418b8c4686f70e041bd8b4493fb172c2e184c50c6210349de414f829e27f2473c025027d1e6e08194868c6b211425f45cf9982060466e403f8f362cb433085cf007e0d6c47393710b8a16f498d8635160d239e59688e7160f34cc6b8836f160d239e2e2897683632e8447341a7969206c40d38dfe965b1eec3cd803f0d8645dc62c89528f7700fc361879b170e414c96880ef187e1eec61b879b25f200fc59d816518b651346088be320aa446c9d88397165a313e0cf89b4986f11548f447bb807e1e6c5c380ef187e4b4436187bb261215425c3c79b1427111c50548b398a6336c0be8cbe8f3730f43cd803f11660574839815d023e0b9c509835a94d338ec43981b71515284e9058bae941f03d416b474d92d609dc4b7874d040127f60a281531d51267e4cf868b0d22298a4cfca0f0d0a2842225c60d0bae112c31b48b38f36522a377c6ef170d1f2e07b90088f430dbc1b889c08f3731040c7c8d3031d1ace7b08a691d9d079e32781e7243d0df6459837d155512b645d89fc891b06844f4445588aa1aca23cc36f06d227b2232c369142510ce7118ec5036e3c021bec37d06de1e8213dc083010e267a01fc03f04f60e644ce823d189d09ee4e3803f04f60a7e07a8b0884f70e7c01f8173072e234401f839702e6522c02b803f072e05cc13d929f18a909ee01f8397057a4a2462b403f84f600fc14f8173225e1c6a13dc03f02be44b414f8c508103182c3068550807f0a7c01f808102e630da12fc9e514ba12b450f4081886609ec01f829f074a03dc04080830af6126c7b88fad04be3e9c3118a9e88670a7c13d8baf091a255a13dcc61053e30f201fcbaf053e00fc2f883a512de03dc219403f84f60a7c01f424b8c8e1e6a01fc5f1074a09f489b8b3503b2093c125803f00e62f8c42284c084f7119414f8c61010602043e5902b023e11e401584a5020a15342ff84b90cf609ea232c9c70a9e154414f846488f317c423c8eb698c30a7c5848c5182e6522a232c3a512d609dc4b7913717e605740ec9073023e03a4232802b09da080462885ef0ba609f262fd01907d131764178be298b703bc9ed4c599052015c62a42a18542290a14fc173053e20a44a949c782e6254a14fc17311a20e841d290e902be009462b80e725120a7c4e3834298af015c0b98c559232290a628c1050056352413b93311201313e0af8342989b25ac4b784649473276c51c838306fa280213dc20104f513e6250929d002a13e2357c68524461aba199c2250665251625b89449897078c5f149098fea2422624c03700763a32623c31b1ea930b6616818d033e392a621cf1f03323e1a620d44d187b30f40d0819f1b11254e4a9818d033e395261fc24d222130f66e2819d1d05254e78281871d05108e21189531d8a0c647ab4c3b894223148a184f689830f1c33d84c095432a841598af48327064c78d4c3991163dcc7a6828b1c2d30de24d8c26986b170c8574c339032) (ReplayFast.packedGroup 6 0xf2651083c9143d20c611a883087930ac44eb85dd0f5a2e2c9c7823523ba0f244f6832b08f23e1a3d6c7ad279d298e1cb9153116f14bc468485d82e6246240fc89f08ba1652403c1a31de51dfe1c6838b072e014402780530b36207c5c5885d100e1dfc45b481f86d20e341cb82b114c6013c028881f0d621ff2549cec906323d6a531c80300a20e5c02786b0903f166c02780510b561ac440f4a4191ee43dc26246ab8a021aaa51cc39f074a0dcc861496380a2258a511c69d0a9d132626984c91db5132e7e084cb1da92876086813e9413468c2b2493b871622b491949238bca4eb2368c69d0cee12843324693848e1a4c10486d0906347741e448218732208a3c7c8210fee29822e3c1a1033235d22dcc15d02ae24ea2c0c475281a104c23a8831085e160486a8a050b7214dc57b842f07820edc4388af115e61aec57a851f0f1d16e623a8831085e157486e8467096a496c4a945818a92518490e90890b71119e86a84750826160423393272032171c2e5892326f5139e50484e71606169c5824831a51220c45028af31576277457b8a1197c2190a504caff15f62bf2502c60d2481280e33c869d0d6f0ce435b49ef849e280a212c4251cc237640df8e48884b10946ef81a51ca110960d981a91bad107e212841f0bad145e289851709890ade15b8b90938b520499690ce937b08dc30d49bb873e1a3c1d243eb818e00a404f83ea9363477403d47bb8f7602923fbc7f7184120863fb88211481209629d8bd2904314f45244735971a30145e98c1b0e6a2bca3fbc53d18091efe7da8f29035e3b3a2b7c8210fee20945114417952615bc20b46ef8dde2f5a2b1c47f0ac51afe5168a3b0f7e291a330c661070e1afa3b1c37f147111ce2398491091e1d8c50e44a79b3210246048eb1094d17ee2fc85fb15c526ae345918e93431a7442b87fa93372dc45bb45e38bc6307a458cd9b035a362a2b1c5490ac51e8e1c587a28f7743e4026478b8f1622c466b46ef83de1bba152d09f054a1ef2007c00f0f75082e007820a9333003c9cc4097801e025a225c00f0895137600784dc928b003c4a2495d801e25724c5c00f1851261e00790e290c3003c4304983801e2db24bdc00f158525ce007897a929b003c55a494b801e4f1a29fc00f0a7d18f6007863c928f003c9bf4931801e252a491c00f12612486007892084eb003c13a491b801e25ca155c00f05551ef600787bc90cb003c432426d801e09b20acc00f02b115c600785708643003c190445b801e116a04ec00f013917fe00785fe8277003c09d41dd801e0772106c00f0419114600784508893003c2244913801e513a487c00f1c79242600789ba910b003c44244eb801e13aa465c00f26910a8e00782a28ff7003c3fd48c1801e4a9a226c00f08990a4e00782929167003c95848ab801e4782181c00f06050bee00782fa9087003c8c5410d801e043241dc00f22ed20be00791a08763003c1d84815801e47a23e8c00f0fa1041e00781068f83003c81047b7801e1eda2ebc00f0bad199600786648f331774a12478b919632920b4c45502d11e0619a83371105197e32f8c1e8eff082437e476387261af2318c5c30b9618c23a1c36906e22a3a321c38524a10abe32182ae8e6b0b7414747139c32384418c8dec8def0dc41b489c48ddf2f2429e8a2c8dbf14bc4114169823a05a235fc38515751986503838313b9197e5fa8c208cb304b47644135a2da04d2329c00f0d861fec87143bf877e3632325c89f001e03ac4a346338d2228122f1cb5313de2df22e6c09b24290dfe363837e8b8b170c8b445bd923228244e4459f966206a40d78e9c882f2a4c20b8bb10dee3a7a2c5c9ff14c60cac508456f836a2ec22b6c7f7140106f62b681bd038206d40e48df4837b15b45b18ee5037a38122b6c56d0ade248c771456f835206cc6fd456d96c63c9a2b5c64f17b5069e1b981a68a5711d429545399fa2162a26cc16b0e8511ce31d878a865f022c1974455a7d21e62220c55908a910a61938908882f06a45b043ad814e2e7a022c145008909a604c83ac83c309a40f043ff898e48a20fcc08703f10eee2678440865f01d43b142af8d26136211fc0df0bc5084606c881484070fdc41d414385521f0205cc2af11a10116111832e801f02e40a1800f02ca0114839414396d2011410189bd1ae102e632c8b9d17c6011605c800f008a0edc4cd855b09121bba05cc00f0b8a16f435f855b0c6208fa007c56d017208440298055001e35144c5400f8422080c05c800f0ada15ac4c3400f84220144007805500a601141db8c9f1aaa050c1dd86df0e261cd21ddc21100e2007405983fe8423336c02283b704221b7c20b83bb1845105e05c8c5c87ff06640cb8c4484232ebc05cc203008a0edc329865f0422014c02a853907fe15549e4898f105e10a436f8cdb0e2602e493984168853084429c83ff0aaa167c2e280550b9a013c235865f0ca64f240288c9f18ce355484b8d6a87ff0ffc244856e87ff19645ce805500a6014402283b708e61b7c389842907fe003c022803b1aca327c41d8d548a73084402283b7133614e42cfc2030ad615b448d89130b3e243a2b7c05500a219645ce8b01120a1dfc5864539809e01544608045076e266c6338bd111fd11ce32c8b9d0cc1084666d85c50c9611cc20885bd0a72124423f86330422)) (q (ReplayFast.packedGroup 6 0x1c04105836d14820f24360938f052a079401780270bae15340a488690839082e10280c10da61dfc1c98a41035217a410585471451082e00d80c100ca0e341b9838b0726298c16785e70416279c4df89d328322782105c5e905ba1c04168875120660ac412385ab0416081c14686071449082e9c7820b06bf0b7451f8a5f139e27ec34b832b0cda43ec1af8ebf1a323e0c3a784d311d5082e9c782b112ca1c042d593b114bd081636981a90182006c032877f07260e341cb8373041610c452482dd05620004a318205111a10d42a6445d9c2a0c646f94435800215942368409081a4a54a148575126e177431487b10f3a1afa102c0010562213c2a6856508da03e424b892b271e42942ba8205126e18a43d78fdd06d20b42218c0c10a8e290a105c6d3072623dc10583c90a2219e408e912a8793151c01f420b871a1b4c1c988f70daa06a4060838b072e29240008169007e000445c8565204617c44ce86c10232252ca45826b04150db616e82d10ea61f5c1b685ab14be52144e7436d93ce52144df41a98efe0e5c0d4836d0292158a1b6c1a90182411451441a9818229241cb81a90182290a112d1cd181d073e2a39400834b2304058414fa2a623420a4c5210a3a1312075c0bb039d030600d8369071a0e2c1cb80eb2112227c7928e29034a0302075c38d072e3c940a4868f1e0a068c76480eb11ce031a0a4cf2526b23c1429786b0818305cc782406580360e341cb8065059e2d5c0a4889f140e2aec5408225169901965ab8b590182006c1c683970d820dcc0d4889f00ca00043508547221a053c33c8243009a281a121c10d1a11053e2ee843116b601348f78e8f0b462afc9a08b1080cb0e341cb8b590352227c060801b07260e2c1b9855f0daa1b4c2a3856501f22d6c0328679048610c444688b9027a24ac9c7933306d901965ad80f9113e1b0450e8065111a22e449593b1271e0d9c5419333156a270a032ca1d140e227c00280f90b7a19f43589209121e053c1b18bad0be209c4139946b00ca18844258f2d07e2249c3754243872e15942368b590352177400d838d05620dcc33c82430cf617ec31587af00162c92121c373071a006c0608b590cf210c41cb85650abe151c36986d50352227c1c9838b048651ac8118409027a16547fe83c8886317744ea934113d50f265ad836d956a4ec41b18b108487159434086790d82090c40a91c72412522a121c5f10baa09ac21a84b9290d03063bf839301822d645ab84310d7908961b393a0835342242a4846e80370e2c00d8b42829311fc2a4856080370e4c1c6838b0036052411281a91172090c8a3889f0d7a1454218813d170a287c5698a8d163a2dcc096836d1bd5090e1e4889f08ba090c40c8b7888bb287c5698a8d163a4f645b943c9a1120f22218c515000106a60a4801b0efe0e4c1c582cd059206a416482cd07920dac35e43c9972a090e00086bc844b006c34c83930a0906a63cf86bc82931dfc00d839301831a6452091cd10ce2f8a00dc38d07160e5c060801b171606a40a441b3a2a624620d4d10d012e1a7c305910d103e22dc42e41498716288400d8b8b01820b3c1c9838d029220c49c7414993da1c04333401b81820b3c1c6838b0b0e3ff400d89d704121bdc7ad401b81820b541c6838b072e0524a17801b159604b40d487bb227e157a0d4c38d07162b2c2c383970a9222dc56385bd07aa39c41f78ed4803705242c38ffd0182182c3bf8393071a0e2c1cb86c1041206a42a4889f00362e3a0a4c5871ffa0304167838d0716052456a8a8f04120dc47ad41498292161c7fe80c1059e0e4c1c6838b072e2b3c10486011e323d5419581b3048628e4397879d0b1e1aa47b3913f0dfa3aec347880683672a1c538812d08aa3aea0a4c0c1072e025c912401b8b0e3ff41678393072e08247aa8e931c2a1bf419580bb22a614fc58a85e7003503061c9838d07160e5c15883c911e23ff45c580c102921a540d4820915aa2b4c2d185dd0bea189c3d8855f0eea1aaa0d4cf191ed206a40d98ef3137638520a4c2b1172a3044567813f8bba1eb2060c38b11e22e2c7fe8397071a0e4c1e480c1111a22e409f9089113e089427184ef1b6e0522112c5bd141a19f437e8e710b120c641f48ed4827f0e2c1cb838d07260f244788ffd0182223409f88b9027a08943479289291508962188b8a827f2e2c2a38549116e227c1f68a6d0e6a000455a40c18daa0e2c4788ffd072e0e341c983c9018204fc2a385490aca000439a413f872e0e2c1c683930efe0f244788ffd0daa1b4c1668b8b044a1c74347889f018e1174012813f15b2269c09681a315960824779471d971610c4271813d0a5e04fc044802d255205260a487da844b2e2c3609089113e0894218c4310df9089644f8b8b09c613bc112443184122b3a112c7db029214fc2f88b6e82933a4c747858904123e443548ad481830b345c586c1257a10c48a984e3029222dc80480c121122e6c6db88d08183138c3ed813d0a5e1c745cd8e931d1e44ec21c82250b12082420289731c6603046e548b7a2a6151c45b4431971610c42a385490aaa4ccc55a8a6d97162b545368b75041202ec7094ab58cfa283435487da8863402433e86fd141a162421848f1872e0e2c1c6839307924434308869f103e4a549c78295005623c455a44cd8a8e133255ad2091231) (ReplayFast.packedGroup 6 0x1540288fcb206e3f0a1fac4c90995018e05d8055009e018a1f7c05500a2151c99243cd9f6210f47d743bd81760e0438943bb80a6013c9e043b18ec615ba1d6c04f00a2011476e81b71e290e9e02780510e6e237a1bfc50b12c50b9639b8065809e0192087c10f05ca05ba1b6ca491496169c522435f8cf221d43324349809e01541a4947b09390cb62f883b085e31b0430c838d0e4a092415e87c308b6256413c428d89ee2314250940522010226042808901160a32176c37f0add0b4679489b31e110a560748b0884ff3b1c0d18f2284bf12cc8a9842483233b947818191032a39446ce9153107612ca086d123234e1a840864243848613a489f42238a1e00020f6c2df14ad04060ab9153026e0b8c18640a98c8e2a42022ce29008a06647034045808a38840298e1500a237cc1cc8395002238b4153888b1549011608080a91bc601446f9804500a6117441681451c2a088c19640a983da0404029805108ba38541118df300aa38cc00e80051af600d45d0825f04fe2ff406e8011072e38a40c480a91bfe0b2c41a427f806a0404029805108ba38541118df3028a00141d686ea84bf0fcc1fb8e2f096a38da080c10104fd0116022825f04ff378c1778e2884bf0114080c2eb020101160288df300aa38cc26a8e3909a238dc263805308ba3854111814500e601dc00287e904fe38d41fa82950e8e1c0c02286a7131e14cc2ab84371c0e378c48a84b50dd21bcc12f429580aa38cc71a805300a211743f48df309aa38e42688e371c2a088c0a286e11c0e155c464427f80a6014422e8df300aa38cc26a8e3909a238dc2aa88c883db111c714818d1bfd064e41d948a8297115c95e838d0aa100467b8836d1e36004414a8e73105206846dd4079812610840a588cb00f1027622b809c821309dc4b5896f0b2500460088ebd06be061c77c819300223af4062c1092245004600883cc811f022c10e83e7074e1d52008c2d103da031413f8e17011e3dd40088f7924d6476c2588f7b0aba08447bb902d09da1072062c0111ef209fc3b28e17011e3dd40248439018a39cc8ed8f7b088e1cdc0a384011b7600d410893731eee0874203816884ff496c04d86f11ce6345c41d827e811f023c0f6ce73018b06741768dba811f00447bc83b7009205749358103289a19e40628f7d0aae480c7bd9101088e05cc9a284a3028e41b46dd8e170eca08447bb808f08720fbc91c8552811f0fec01d847126e61dc43b7821d0eb61bd41de808f0ae607b412d81ff1e7503160088f7907f61c8470b8765038a10fc3b640118ab2156c7be8f7b028e133c1dd8f7507fa0bc473980c5284600444a443bb877639cc0c38ef9086a09fa1ddc55b1ef615647be83bb0e423be422181f08777385c168843101ee0574481821d0ab63dec2ac8f7d086a36ec01a80d30776110e2028f7e886b109c96844318ab23df42ad8f7b1eee0fdc1788e73018a04a427b84cf147503160e281bb1c2e3be492d92fb018a1bc2178c4cf1a2e2bac0e2819d05e11076498944c879b0db478d43c9889e40b2178c2f11b750db60cc8f7086bf454c73942f19076385a08ac0fd23ce0bc408a42ed888e0a5473942d18cd63be2165c17102e6043c88d4295833e3dc212fce2f1c6a0fec234420b8416387c7c9843d1f1d082e1058e1b08763872105c43f0885073e2d08df08353054c283416983ae0754046402f8a2a1a74853864d154e1af40178639091e1244064402f8a2a1af411e869d214e19345538341110600ba09fc023174501960288918807b1a6400d8e8880672b945a783811469008e019863b0c1212242e08bff0bd210b403b8023007a4cac1e6851f005d00f6039807500ee2f02019c609091217045ff85e9085a1594294851f0a4e00f403a802326ee2f04019403d8c1212242b285290a4e0b2c2e08bff0bd210b428f80f10f3e08e499583cd005249b2017cc8d0d79006e0608a370182019400d8393071a0e2c1cb82b106e606a4017910d1ffa00f409f820b02d220640e7420ba21a0ac48e681cf8e020db20b4d10d056222e4446813d07da05a426b855f06be1c0400085ab13c905a6886820b0d3219dc35c870100022a4c12f413f807a00bc1c681a9113e0304032877f07260e5c15882cf059a05a414a81cf05a2111409f42958abe148428e884e839f191c36b85f30cf619dc14a416985920b34167803d005e44340d480c100ca0e4c1c58397056220640e787cf0be605a433d829594a627dc46e8c1082d3128435086c111b624241f49029011214348a984f8807b00bc88681a90182019400d8393071a0e2c360803d0d42206442182e302d20b341648205051b04dc27c42058cf2144408e8c3082d30ac41b98168807b0814017910d0182019400d877f07260e341cb82b106e600f42af80010a4214744f28a5d109e0a3201ec2b1052a0b3401e813fa21a304452989df027e2942168d10d000252444b28a33146100f633c869921ee00f48ac4295a21a0ac410591590002279452e828d85da2742105d10d1822294c4ef89cd0e562942102c02f221a0304032801b071a0e2c1588373059e47340b4c6f706d900be3bf8393072e1b4c1028a41005e151c04b402f805e08143bf81a90a9a0b4c1c98397029205a44418564805f0814369877f0726290416786d503520304032801b071a0e2c1cb82b106e6))) (q (q (ReplayFast.packedGroup 6 0x8247074265946e2c940508ae70c0a0e1c1b7867105e22a642f2826522110bc61788ba284cb1a445a840a1814244c45f640a1946e2d441c280a117d245841c4905921ce2c9481f801d012a026c97f867114ee4f8a050c0a105ce439a050c60f0712416416380a102e1081e16f86790d860e2c34f900522960f3445584aa80172c943388b7706c6002c5f6869113360de45f193a517d200bc1038ae715d21d72103c02f17b20de49ff8691164a24f44a0860f17862f9451b8ae9025a4fcc54c824504ca0c942d7820726ea2f9a005cb2509c6002c573917f0ea61f5c97a8be90c163f844bb8a98801719c41b182dd0e222fac345832b00161cfc18e820710022a644918a3689c70ddc51b42f197c613a45f6911d09d22fb42f88b51164a0b6451b84e307161f1c1788bd9178e4214573828f17cd13a65a884e9164a19c41b78a37070a4f8ca0f8be889d313a48b08ae689d34e1c3c881f511262f94337911706e6181427481030ffe3fd41938395066e2fac1a694730d5d13a69c3903f0f2207cc44985f100c605c404a917289c7151c27e44d58b96170c07687d089a70e248b082bd00fe20ec08444cd849a4e1c44d844724cd0fde28f869b0b6a0fdca3244cb8cf21fc2264c01b0c6d043e33c9085118e2f5426684850aca0e547fc89b0803b0074087435f803a0d7a0a4c01d029105a600e8168898b00744064473803a11ca258c01d13dd128e00e89a0893b00743c04487803a145a23dc01d13f911c600e863486d700741b5446f803a1fca234c01d10c1116e00e858c869f00741a74457803a2d5217bc01d05ed114e00e88d48677007419d4155803a0552222c01d090d0aee00e82ba888700744cb4425803a11ea20ec01d0c750fde00e872887df007441343d3803a4b5a1e6c01d0cfd0eee00e8888875b007444343a7803a22121a6c01d06990dfe00e88828693007443b42f9803a4a6a172c01d10bd080e00e885a82df007442b40c9803a214a060c01d10a1023600e884e80ef00743dc4075803a1e7a039c01d109901c600e879280cb00742624063803a211a02dc01d1089015600e901e806300740184053803a0232028c01d0191013e61f920a808b154427b401f8bf20f4a00ec8170e6e01cc038801d03b2019200ec2e5003e00740228ba101810116022807500c615642ab805500a6007c00e804f00a205c403b85530bb2237c1fc8395072e26040d893b1031a3bcc7518f171e263bfc18c805a80ef0114031807100e6159c4ad404580ea018c2ac801f003a013c02884c702e2154c03b82f9008a21cc00d88de808b01144be40c182e2254a03bc4c700ea018c2a9801d003e05c402780510716237a03ac0630a8a15242ac804f00aa1ab44ad8537008a01cc038807500ee25f44c2945312161f8456890d511321e541db897512f219bc90d406380e2015400e805100c613dc101816f138a0304482416f80e601c4027805103b205ba060c0c104060154038801d06922714485434984060154028806309ee01141a4895f0a7a2642101c05500a2018c27b820312b614ec49442f982da2392101c01d003e05c41d640c187ee018e101804500e601c402a801f003a013c0288171096607642ad89c505f2166c85987a312f22394031816d07de142c91e8779174203041ca8873185a0c3420e42f980aa0074101807100e60144027801f02e212cc0ec89c50ab60be41bf84f513090dfe5d0804f003a007c0b88055074e3c3478784531bf90be602a801d040601c40398051009e007c0b884b303b227142ad837f0fda0be478a83a780aa013c0c3874112510be603b807300e201d41018051009e12cc0ec855b05f2432400f811f270e23940b683691e050be621784b51141018e022800100c5080e028804f009a01cc0388055009e07642ad8463146623fa0b7c7370965018e4b4887f00c624ca091c1c31d41011622180450046242a022c2f9074e205c1cb8053072a06c4008804f00aa110c091855913b2509c339855710e2013c02280d700aa014c02880bb13460a1c3f58f6304063d9a091c2f9074e0e5c22181230ab618e2091c071102e110c02a801d009e014427b816f091202cc9d1836906e2048c4718b33107d048e02a80510342048a0b7c0550886013c862816f00aa014427b804f146624e449284ff07ed0be622183a700aa013c02883cd05f2155c2ac83bb088a204c02284250516115a222c3bb08860e9c17c85590aae11141c38055009e014402284579f663ec476782111f5d0eee1d38445079a0eec0e8804f00a21ff443788df02d61f8c42c42f9888a0f341d383bb0886015402790c509fe116c17c886308ae21ba22dc445079a0154221804f218a13fc1d388131016115e1fb92b3146511160b78984879b01c41d380730776110c0b78055003e0074027805100ea01dc02284450a8a15640b888df0ffa202c415880307060f32222c443074e0154027805109ee43142ad8a331251110e1d3807300e2076221bc1dd06190e9e39b8065102d05be0398071009e01440b783a703b21cdc48c43a7948605be40b801d003e05c40278051123205bc2ac83a70efe18e20b7c16f207a182c3bf943f121505be039807103b2013c028816f0966290a0b7c01f003a49640b744358c16175a218c60b12ed109602a805300a23aec7b184d11ecd107645d88a687ef) (ReplayFast.packedGroup 6 0x3e8c263815d05263b2427084e502f63eac7d2855b03760ea47d380cd00db10ec3ab87870a81019e26384a505263b24036817d1e0a03fc06f855b0aae3e9c7d581bb02ee13947d2843b0a821e1c3c487090ee604c403392b482ef01b469a84b50419037e69a84a500da12d4207815d02ed01b606f829300da13dc25288291b8a062c782926b11020a341f28baf078e4e7c48840df852601b427b84070756129469a80df1b8a03bc2ae842705b64b748d491c907960a3401380250bde0e9c22440df81be062c78240df894a0574149806d09ee157407b8903043a3ea42638ec90e4238a49d180d309c6146a036c2931d923ea40a384c7094a01242748dc5006a01b42ac8fa701be30bc11883990022062c1138f050aee3d12036c4e91b8a131c0368a42813b296c252406d9f520a4c764809d1e0a06dc0dc8e2900da3e8204ec03505263b240a384a5009251345e78fa7053e037c61780110462089c1808f4480db129404e803505263b240a380490a060e5c1ca876902961fbc118806c813b34d41f88401013a3e9a276c18b1b8913a67d484e301f713a426382931d920f3ca118f0501f6467a274c2931d9234d441d8e29088e293a271c4051f5912ae1178fac894b12940c743c987923e8a252c4471779126669a84e1041905de0bd820c81b705dc26e40d581b603546e24293a2a60a4c50543e995463c12149c29302d60ee21f1c67922010f6e0748b348773454c4a94293818a3c12070c86d290d035669a80e301c203547d38f711c524b1494f85f1084209ac2268293203508c67c382311f590e1e205855709be22f215dc2e300f5081619a943500f506f61d483f30771068e11c8072832b109c962409d8ab202720bfc69b0d4614c20bec4b524d5033e10f870f019d05ee296869d0a69033e26883da814f029ca098a148087033c0bd80431052366c0d08f00808705f40bf8a43040a065441d837b008622b20cac0cf1c9e06746cd417d82fe05ec5218205037905ee067817b22a609120bdca431dc6081439d883b032e366a067ca43019e06540bd91531e52068c0be8d92819f06540bf8a43040a033c0dec157122619dc5f140cf819e03a458481bd1b0606145db41bd83122eda0cac1951486081441d913720a60be40ab88de832b290c102883b048a454c414873a82ff290c0de803f0576452c22a819502da2e0c5a2812d1d8a06240c2817f1b26390c4148ea6832b290c1028f01070e20ec6cd819503363b8c14a8e4e870f06f401f82bb08aa033a0deca43070e0f8c1f481bd226e414c0ab82f911e63c240df8ddd0307060c6bc42058d8608121f4ca43070e0fa40bd913720a6055c970912287d320ec36188a519610f8e1bd83e907c634fc41d88f287d332c441d88fa87c706ec7218c95030620ec6c94387a2a6105c58480e906f72d94170c2e1037e06ec6f642e19bf6071474f42bb98222f8c5218537007e0aec8a9811b1392454c044914b14860a7c4148b0901d210cc544836912de4bbc13b81fb12d62e5c5c982ff03e60f8c8c987c917150aee01f867917c6128402188d101d22cd425f4043808623420acc67702b22062143c287070a0e0457c4287957a0e1c5af404397c6010c8299137011219dc06784ef02ae21ec48988c30aa1033e46f8a428087290c5f1803f008613c446f4043a296022402186790942290c0678665040b228c65840cf94860b8c89188de81131b043508a4305760a0c1ea8be3094202240678205007e1fec1bd88a31e022a24143819f1c9d0a1e7809153050e3b8c39d81952512366a143c29f105223a2102c0892479033e35084a102e61fec01f923c81130e2c0b98a4311460f545f184a105760a0c35086c1003602242a5803f10860b8406791372346084c4a9882911d22a2477a8eed050e37e2067c03f0cf2290c1d2815905fa295438d4089a1121a8415d82832062006c0b983d517c612846088a430d82126456f8a890cf2210c48482e30112443410283e9026e00a406784b3226e0be44b587ce893344346068c0f16ae233c5c443d581962f8a15dcaef05761a84a338c0e8697458401f42bb86960aec3508be309422bbc890803f0ff62e2215dc2bb18220d2e3888aee85770da4521866926962d5c3e6849906950abe15d82490be22aa413c80af03ea014a147c28f025a14ec1ea82ae88cf46bc5f9856486cf0d9c50e43af8a6e119c3774367a27e454c8fb432b894a0b9c3324325897e0ebc25e431da33e1dda178c3bf04cb067c38c4245a0d61462120c951165102ee05d8a84840f107431c856505aa0b4c03a40bb94fe4ffc54d400b97c62d4400580bb04822a642f280a116ee09141b39077146d02ee005824101762fa40508b7706d24d2c3e684990d8a28da05dc0bb17da50dc5d1400b8142002c33c80bb17da1a6435b40bb81422ddc5f18b510016266c8b68bd9146e11540b9812d06d205b474e40a181760b7c0508fe716a22cf41788a9906e22f8c8b68a370cb22f62050c20717da02845738b5107062fac120862505e21f7454c86e30f55081e05d80a115ce0e2c88e9027040e2d4454c943917ce0dc41048f57070228da05dcb2506de09945f6934f063a2fac1c58a37164a02845738b5106560e047c093f92292388c05d8bc70f8e2f8a18ec38b146e028457392630c2e18448cb8bc721ca2f9c10d8b510176)) (q (ReplayFast.packedGroup 6 0x6840c680bf25a2036a06fc0df0b521aca07dc3191ec1037e1b48b46817b07541cc839701be12d407d816900ca1cf416f800701fa46a497c80bc81f70e6406f84b5072e0f141e080fb243211a48d480fd8d7a001c3a181a1017d03ee06980f5072e07844c49027004e48248a980c711be1bdc00340df87320c2448e815b078a05a206dcf131dfe03563548f1681a7075406480d50a3a0e5c0699145057a0b1c1cc80db00321d0c0d0818d01be4be405f40df817a515a06dc1d50192035428e925481ab0af40ea80c901a60b0c1cc80cd174612142f683c3085a10bc04c92ce81a70af400c849b20b2034697c8c40819f25fc5d140cd8f1a04840158989057502f6048849b214a2b143a1809d0b4e063478b409d86e22a72048c36906e22a32047c18d10e501f609b813d0952042c2ff4079820e114c417407188b21ef426a844c80db05844f1406ba82e2e32023c65509420c0a020c0e902ba452c08f802505ce4654063403782da0e145a140198032001c06a8f24800f00640688d3500da38a406c80d301ae3e9c6e28f71000e156401b804120a61102020c94d064209ac40a40378c5a1144210897a800f0064036806b00ce3ea41498ec9000e3a0c07e8141178a4e8c850401980ce3ea400382931d9234d403e8bc509a23e9401b80190082001c74192df017a0fa201bc0671f520a4c76484d11f4a2f14263840107fa01c200cc0071d060a4c76481411c52019c00c80471f0e04547a28fa9006e01244a98c3d0dce004411693b12125011e03382931d9201f45e280071d06050401b8079148615647d383951f420e647d680110c4608bc0234079852601e4764407d80ce3ea41498ec9000e3a0c07e807d011e508c0368e290d6201e60e1807880db001c69a806c811f01f40338fa905263b240038e83028200dc024823100b901f603384e31f5101e61ca8fa080e30f247d3406780ce0062036c83b1879019e02f85571f56156c7d3816505263b240038e83028200dc0248d35187a03bc41d8e2901b2236421f8fa5002a08749b984031f59017e00c8165000e2cec61e4041907601f200cca0b000f0064252800714b63e9a00cc041094a001c7d38bcf00320a4c2ad8bc51475010625280071f4e004c7828bcf05261c849d14013894a001c7d382931d92004c0dd81b703723eac7148fa10ab2052a009c2931d9203fc25280071f4e03dc0098bcb094a001c7d380f7003205741498ec91f52010410f8bc51f4a15642049333089e1f2c24a85e908b5004e0098fa9094a001c2308fa680271c1c0098e2900be3e8c1fe8067000e3e9c25282931d9215640f88faa80cf1bcc0038fa71a6a062c6e2929f258a01e40de8fa480bf001c7d3819509d9004e1498ec901fe12940038fa701ee0574048806700be034c06b8dc51ee2004c7d1840d084e4b7402991a904f600a40e983ca8027001c7d384a51f5a1c343a4870705263b240098f5b00da3e9420480711f0e0c64198406d8b12033a009c4a5000e3e9c07b815d05263b240248d35125608d42048fa50752033c009858703b6085414c8291102a0c82033c09105263b240a3870b0df61c1c07f84a5000e3e9c07b815d009235f414180671ee23eb48cc8f450472014c20684091f463e9401d83a9019e0ccc00985871eb6076c10a406785263b240a384a5000e3e9c0248fad080a08bc8cc928d07b23d147d188bf1b89001e0038f05094a019c07784ec80cf01b471480071e0a0a4c76481b70032019c7d585430d8e290c00583af144d019e03384a50aae001c782818b10523712036c0071e0a34d40c5883b1b89019e0038f0509da001c78282931d9234d4033883b1c5206dc51b406788da1294414855d1f52057403386470cf212e408f802512e212940ae811f004a02cc20985c9016200ac7d1840105263b240a38019009234d441d85531c521b6406c8211072e3e948f5808f1201019e00c84a51f5210040038f0502ba0a4c7648d3500ce261c054883b1c5206dc1088bcd121a3e92033c019094a20a40038fa908023c141498ec91a6a20ec71481b7079e13447d28a2708da15745e68439205a154c60080a9021e4e3a003c4a5289a49ac081867900ce001c584855700da371404a92d125f21bb422b81f3099901b60038103094a019ca2685cd1c52036458485571f520a4c76482eb009200d47d68b4911ea4692003c4a500ce49aca26867905d600641498ec9010a034407a80e901de00447148dc5006a01b425a85571f460f5c1fd86a706723e1c0a2822d000d01b61498ec900923ea40a3840104223e9484383e7087212ac9b94067894a11b400c815d0526019c5e2855d147a076407493a280cf12942238dc51f56040c935944d05263b2425a8fa307f608fc71480e90b9900662528067003201b4a2683e324d501b678280671f4600647d483fd01f613b200cc0671f46027426f8fa5075201b425b8d350f82138428582931d92257448d82fd1e8a3e1c0a28229094a0a4c7648049179e20a47d380191b890276036850b094a02741ed8e28813b01b40338fa30a160334782809d1f4e0fec7d584b7098e0a4c7648d35087e08fc3b08dc51f4a025406d40cd80da3eac1498ec90376142c521406d80ce3e8c26384a505263b249358f05019a102c2088fa51f4e12647d581bb00da4baa066cd35041a12949358f0500ce) (ReplayFast.packedGroup 6 0x17a42164007801e005c1cc8397000e44cc0b680cf007d001e0b9800f002e0e5c07a81d902ae2c243608007005a465c06d80df0c8e03fc04f40df805a001c1cb800f232e005c1cc80f503b2055c58480db028a0b3c829908523f200fc36e923d257e0a745cd83ed01bd036e1cb800f232e055c84286c1000e00b41cc8309061a195c07d8e89124209bc0fd8b5911be167453940cf873204dc0ae87fe813f27ac1b18a00801f001c016801701ea0e5c584800f01f60af406d8173013d003e07a80171612033c003802d07320e5c3ff815b057a446c7f791490282003c0bb814b06de2c4a0bbcf8b1d9e3ed47438e2d038a0bbc4f5415b873203d400b8b090ffe29e4003414b86de21520a2c361060e29ba09bc67907320e5c9349161222e409c16f873d00f6283c23d898881f70da41b88a7c819b17f480e408d9faa0332016c02d02ba005c8be404f960e1aca016c399072e013c016926901a6001c35981e511c20d6415e92f90119034e0628136805b03d400b8b35005a0af40278399072e1af40a58743003100b60278399072e3e2c00c804f005a005c1cc839706d2034c1778b1881a720c408080fa809f03d41cc839701a6013c0a2801902b6031489180250216031c1ab8f551dfe38841a3828b1599056e1cb839901a6013c0a2815a82db44d48fc415b988e3b0a0a4c38106ee2b320a2c8e11ff649a4842813d920e15ba027c019057a034c1cc804f02021ffc761831b1eaa0a5c71081c30ded013e15e80d3005a0e6409e82f31e7e013c99d8f5500560c6c8918ec28283193c41c413d857a0e641cb81410d8e04f4448926920b24cec97c8f3f04c636fa0a0c3990282005c761831b1eaa0a5c71081c313fe42cc388803e81a700b41cc8397062e034c15e801905de05040a287ff24d24164898933b25f2224475982631b29051606982bd003200b4177839902820c5c0a292f9033636520a2c399005a006417780d302820c5c0a282bd0ded05161cc839714b20a5c46f4141818a469c0809059214604f609e838506ee2c7a09ec9ed06f227fa069c02d01a60bbc00c40d3862a0c5c1cc839701a61ffc934885511c205041c0813d13fd0506559813da32e031475d40d387320e5c09e8375103a0ddc84289d31ff6034a09ec399072e2b341c089ed1062034e0808a58805b00b4067c01701ea18fa027d1dd057a49ba016c3971d0e391c1cc892c802f03d41cc839703aa034c01680172056033c2ac813d24d2238402780c50032067c5a88289028239a418c8e4282830c5c18a8e3e809f0d640278ba2827b006400b802d01a60e641cb816d0f8e2014842889f234e3fec555813d08f1033e016814103aa051400b802d01a60e641cb8169141e052428991a702b605b4934911b1fde0b9c81f8031012a033a0b6c1d5005a005c81580d3072e0ec400c819f1d0d056e842913300023fec5ac913d084505262ae81d5069a005c5d140cf819e15741a68ba2828b005c0ea806505a60dfc2ae9379174504c604a82ca81f703ec76740df91be28cc49a4017872e00b4098944d03aa047c082835701a60514015821300ae05a428e8399218e052400b800706fa037c0a5cf8b1f661aa47db41498cf60f149699336802f0e5c8428399218e0e5c0168131289a075408f810506ae03d40698025018e0514015821300ae001c46f849b059e005a098c14502d2147401680d307320e5c0a490c702960f1409887c7100a421444f91a71ff605cc0ad800711be005e89e8937002e2aaa0add1f71d1104c60a2816902960f040a4802d01a60e5c0038c3d25a204c20a5c14502d2147425e4149828a0e5c0b4851d0292415488d4149872e034c0a281690a3a0754507837f0c6241541aa4145805a05060ea839705920504a26811f020a0d5c0874141859200b407a8397021e30f497c8126826f0d5c173912282630df404f410f8936006204fcf09030a3a1a046cdc903363a1a039c1bf1c5900b603981d50732043c04680730cf207541cc802d059e0194169848f019a4ef4207855c805b00b41cb914b011a0e6403980d303aa027a08ac0750d79027e07a809f0762040451b837b018e009409088fa813f04dc184891d05d207ec16b402d872e02341cc80d300e6075407a86db207a1b7432b92190b761724186873d02420b5c01681d304de45cc5d1408d87320404069883100e607541cb8115229604c404f808d0f8e28dc09ecb51077a2f1a046c10101ea023451b409f8ab203d494480c7013e00945d1812117fe255448e82d6811b0bb4046819f034206347278d9b026f04844b6826f057504c61cb811507320404069807303aa03d40988121004a031c46f89da8263254c08ac39900e607548eb83090dce30f2087d1d70ffe05ca07fc92111bd036e2b782ed120e0da450040bd949605b45c7408d85da10ca039c39700e602f4463873d02d20e6433c84bb260203fc08d8b4905ca196c03d80a92202454c069883103aa03d4003808d091e0b3c744855d0aa63a2c5028989004e031c46f8364811b22340f48271011a15642b8846f11be1192046c55d0db60d3406d80de80e70e6405e867901a607541cb82b10a3a01cc2ab81490a3e02340d1873d2432160c16f86db000e02443a1809d11f219847ec40ff8f4a0c3207ed055061902f60ea80bd011a14741e083990d7a2ed4003839901b7)))) (q (q (q (ReplayFast.packedGroup 6 0x422043d059021d01be109902f0c810146003839524d2084c10b825320b2185497d80e907be014a004c047049a008c004806f01de4aec968808724d2445c06d859118260142043c02300120e5435e406f86b20d6c1ca856a80130934004835b0cae4e1c361864f003b262c4a94009808e03bc12692bb013e00240458087046607d459d944d008e1b0c41d92d1012a031401180ef049a40fc00e83550716011c04a8171022240fc30485f1049a4aec361825b01b6006400883890aba11d496e849f029a3124017861d27de0cb4377806f02f5002602380ef049a4aec04f92d10d8620ec062802304b6036c1c491dd088e1ffc0a0802b022208042608be303aa05a41a683f10786206c00c8011036231240a680d702f6050c004843f01864dcc3fa89b882f73e647b4842906510536710802d1bc60bbc58741439036035c0e28e47134605342d64141a33e011a04fc163072a08ec88b83428047011c077824d0046027c1ca8fef222e250c95d409f82ca011c077824d013e4d4440487c5257617c42f78029004a0d6c4b0811f0f4a2e8a04fc165049a1b0c04f938706b6193c32b898712a5027e06d804725a2008c0b2838b07120d442238b3b08c218240a0809f136a067c00c409f888e1ffc230816516761b0c41d80950f1e4d3c285851302de0be40fb86810cca027c26e817f034a082c5e34141808e111c38a402382ca011c077824d0d8648cc0a0835b21ce031487c92d125762cec23080230a2a147c2938075207e07dc9bb832d254a1bbc2ef8b59146e2f1c0e7812d17bd050602380ef049a05040288395081e3fbc0f392ba808f011c054923102f609da023c04701524d3c89b874c808f050c023824d155226b20bdc3a5269e16420a1c143049a48c413b921f06aa0e54126923104ee050c90f819106b5050e35e8046822f020c3a640a9808e16949c3916124b6011c7fa926b067209349dc8aa912de25ac86381430d7a05f415a4047830a045c3ff827703ea0934023865706b62aa491883a524d640fc5d781690a3a300c0544117849a011c32b835b030a076c08b4143984a11ac2494117849a011c32b835b21ce06141d2925b155225bc4b59231022e118407b814308d613cc1258ba2822f09340238657030a09dc918831321ce065400c8117155225ac0cd817b0ece2e8a0cdd231049a4ee40d289e9033626d20a1c24d27722aa424b808b269e1d32023c04702860614126923104ee06f40edd44d074906f686d921306b60b94100864f010e194a023c143030a045c1268aa904ee1b0c16f81f50ff610dc5d783a502ba011c2ae8425035f1bbc3ec8bb4828706140a18195803236fc0cd8e7c828709dc918824d030a1ffc1898aa9028606143ff9231049a4ee408b8277062625ac2cb8195034b307c5ac88bb167e453c59b85b7155d06560c287ff04ee48c44b583130b2e065412081a386de00620cac0191ba6066c74c41438712050a0c8c577290d061613b9231049a487c1aa835b0aee0e54a43417b89e6166208bc96b0716045a0afc5c70e3104666c687451baa06bc1df4117a752446a082d00d21d204141ab40b98d8210d2032c017059e0b4c00380b902c201941f7840f0b82045c007937c822f005c1698007059e02e40b083ef00ca103c217948b132614745d74017859e0b4c00b800702be025c2b2862f09124ce4316837f02f6046408b818482f7001ca43411985a6001c00b815f012e15941bf862d09120b3c99c862f02f604640c2d48b10821eda0bdc007002e057c04b8565059e122499c91d92915057e00b80070abe3044167817b0726057c53c93b082bf001c2af815f17c6055425082cf05a60b540c2417b800e157c0af8be302aa128416780b905a60b5406d817b030b0eb49be818e82f7015c80684171485057e00d903c827f1e2c0c888a904bd015608186ed1065008620e817b027e147c01080230aca1244247815f0cee179c4d2929300aa47da0afc33b0cee0c940af88b305ee1ea4054417ba18e04fa0bbc33f06820dfc103416d8a3e15920adc0b708560692057c1570ac102b6350924680b719e45ea85f10cf2443c02d824f0962046c238405b8be2443c13c827d03ea02b4057805b0759055e003863882a317ac86089b70aa5052e2ac803e80df2ac47dd83f31f8100f63058017288600f420e905b072a005c31c86bd23f626348db9089117900f6005803d175e147c2398564807b01bc00bc03d002d05161c98820826f0e04349408d80360232023c64d008d0456336889c821b1b0408640ff82ca16e207ac13b1289038e041832e81bf1b0c19540db873a001c1cf40cf86a60d3a04fc7c10d110236360892080ef0094275402f84da2532016c45d1c41005e16a82d3005e012c0168115002e0b3c03b81610ebe02348d74077859e001c05c404b8a461494029402f800e00b416a82d3022a005c0aa402d85a60b54003802d00ee0b54028802d0c620e4c01783550cae1c8c5f1402f86720b3c087402d8682005c169800706fe0fbc0aa401785a60b3c16a8a030d3a0dac00b839300a21ad4327802d081213ec00c849b21e20d5a016c69d05aa0b4c1b580170d6a193c163805107c23fec1c989a5059e280c240802f098e001c31883550d4e20f41508f9b1e423e747a08f571f3e054407180390456012c9cb401785aa0b4c1b586bc801f) (ReplayFast.packedGroup 6 0x19e048806681170574003809f0ab60e5400a805500a601e425a842f26f650fc10792f90aae14ac90c80f50dae1bbc2ef809102f501e69088bf303f20aea02ac51d12da25fa00ac15d0276155c003809f0ab617c40118055255601e4029801500ea0eec28e840f26f248445f9937b142e10542e8835f011648ec2cc86a500022fa2045d0b30dde177c32f407982ba001c04f85f10ab6022c03c82af28162fcc11984b526f64fea03cc0070be2155c0118055072a156c1c886c100024434099874b0a7201ac03c8bf3227a147c0ad8efa80f317c433c910f03ea09dc90c8078813f027c9688029175d027e230863908c2027c002c00513d1027e59a8ba30a3a155c93a809f289a05cc8aa80a90f1e3eac1b88a96813f2cd42ab8461013e02cc88690b307d6468a04fca27180a02cc3d1809f00d62d64412940681671e3c44a4093919a10bc04992ec805302cc0148ba281674b1493a80b301fe16c42af8919021205840799226816749d496280190332063477480ef02ba0f742ab80b3000e3c4478980250022100408f8a2705d6237c1ca8eff045a03543c140ff805249d49628019144e063478a8ea3038a37fa014c50b0006041c2af80f7267203fc0598029004a047c33c910103a61df20b5d15301a5056e45d8b2682a704fc0af844705e104ce30584c8820f000c2ae40e78b3e09fc78140d9850e290a04ac07f01ce0252065c15d105245f49dc40398a8e422488680390d420754253855c8073142c2ad86a10d820e2c01c89c6817f427c5044069a6524bec2b2403b9426234a001c00302e6028428584a1007619e425f8103088e47448138019031e0e540d08007017d00ee034800302e60284065803b0a6e03645948bb50ce20dbc86b8c190bc21cb45ad40d98a8a01a40018173014200ec9a2816b0d0a00640cc836f14ee2c8c590824d039a435c55691c7239e0652034c54703462caa01dc003144e28dc28580cb034a00ec5c340038a8e000c5268003146e142c51390d70a6e0364a4588690aca109c88086790cee291452489f500d2292a06cc003146e142c513801900770dc41b789cb13ea001c02d403988ce484433c810680070ee42a284c70006004e55c80d3031a004a002c1a10031000e8e7800511be24642ac855701de28bc1ca819d1e26330477f8ea31bfe10040a98007002208b406c803b0072000c7858eeb04d2140c3bd870502660c6477981df04ea056a06cc0d9185d06760c6801881a7034c72a819d1b4106962a385450a6e289c51b8a4b149a28b486b86850cd2180c19e8a44833f014434e946480e301c4152417fa67e05fc1ae419b8722036a06bc983213e035c1404115949a28dc4cf8a271496281c9ff8a1b0bee19a42ee81150cc24424365836f13ea132c8528a44822b292c334861f22c227d41b7934b0fa61ce43ba8115267a07ac7f1836c832b0e2403f4193800e0022030c26f00c106460c88b2f1e5d06460e381b51d59061e06291ef0abd05f60778c3c824713641bd81231bf903868a980e082f701ac781416f912e46f41c18b4081af183c06b416786d200620aac01701f3019431c40ad8276259a022c337066a014a00bc017015a03e40b382df02aa409c06d873d066e1114a478007008905560b78017015a059c0bd839502a905ee0b78017015a059c3ff8a5b02a905be00b80ad01f205f40b3847f091212740d740f98d0e153a056c01705be0e2c92c80db0e7a498419b849d00a611f42a640458abe2eba00bc0ad02ce03e416f835b008a124424180171b6e2f8c2a8828c808b005c16f80f906b636dc0b38045066a08143ff8bcf24d641cc23f828c808b005c16f80f906b636dc0b3837f00a6102423e804481f3005c16f86790baa0964126825702de523c07c817b08f6014c0ff83b500f60c4401883930206452a00bc167066e1ffc0ae80170749061636183a702ff0964018417d86721af40b3c41105be05f41868167062208ec02980f7141505f60b0817d088a0dfc5d7417d85be42fc102417b847a1a320a6c83b1231050e077894682834e04129861a8263064c48c4127834e0b42088c22f04423daa084c561148501460b18050817f156435e80bf0c7227a460f40d784aa0aac15182ac81a7062c0c38d8881870b840e381c90382379204fd10d21121062043cc39009e2752028c39500a2021c047c13125f1021e620805180a2027c0438c5b000e030c0778395024e0064047913c818703bc1a680b3004a047c4a9409f80a2316c00386390c120dfc8d4823b281101460288395000e041400c849b04ee02548ee8aab013e03a461c4051813e03a4043834300a20e54003801901863fbc06988df0f41030e24d8aab04ee25ac8ee934d06fa0a1204fc087068601441ca800700a6030c06b8019013e25ac7f7934d06fa23ea06bc71721d215ec2be924c8187001c13b8019013f0e5404f4087810e006411b823b01060e546208841000e4be495d883b049a092406b4087867e08dc0418395000e030c09380872512006406bcc391555030e1a193f9072a1be400c809f89361e840698b6b11bd021e1ca8007047608dc154940b021d01460438395000e05cc12980c30686027c02882a68187020c4de409f800e0e5404a80e9013e021c30d8253021d021e0038395012a021a04fc343000e0e5404a8051021d0256124827d0b7e)) (q (ReplayFast.packedGroup 6 0x15489f816503b203bc074913720e6005400380330a9e05cc01e80010e2230ac0358b5901160c3c89e8c268117022c89e809103d20c341a482e325de130c626408b9d3a0c64776407f80aa008c1eb893b0a9d015601183d7235a19dc0b281d901de41cc00a8055246601fc3cb808b0d36184c06f88491141022e0b2907303b203a423183d7235a19dc00a83b280ff0594011907303b203bc1eb805524661f9c0038baf12ae177c607405582e6015203ecfb51c72070c76e405580460f5c0b281d901de44dc00a803300fe01f4886803d21662c6c89f821900d62d6402a8ef11dfa0c64750407f800201f63cb88a08047008c005850b002a271a03cc1c91bfd008e03e851302d2142c2ad8033004601e45d14023800e008c02f407d800e008c00a805e80df309c4508a7b0f4214f453a405f8116254a019c033000e075c1ca8051066a0114289840f002a271c011902724d2171444d403396ce00cc06a83d6806701fc19c867900de05948be8395064e017c019809300fa42148449139234630e203ec7f900f9024e1e6914b2272024a03ec16522fa004431c85011a863ec47db86e504860394201822f183e2d6403e8a610c0a19a4357407d9d9e01248be801102562cec15c8dc88067004433c863900fa00cc6a18fb11f6e1b9412180e5080608bc4f28b5910f221f4767812b21c100ce33c80830d86452c81382df0f82137492d9315146628b455b83850065020e176826680fb19e40b286c1210a48f484486a10db201f489c84db09be468c2dd811105f615fc2738fc91f6e3b7c7e28f4b1ed638ec21e825d0386307203fcb3507aa4fe2037c07f02ca45f41ca80d7010603a404a82a7021e49a403740d780fe05948be839501ae08ec11b82a902820064a058ada81af0dac3d9407f82ca22bc0b281d9072a01fc0b2917d0c7200648b080ef091a024206ac33900a102be2ea93e4810b289c04280af091203542b284870c1103562448156815f12242f480af208a28b43778553205a35bc2b08a330c962fec8d140af88ee12242a980ae8193036c02883a08047155c01140a9948628b42fc8a27149a02a406481ef01aa514c3f087dd0dc60fdc52590a505ea177497987850f2a27e42d386bb0af24d543cc83d1076e27040f5846d05622b2206ac5dd13e618cc338836f0d9103260548a4317e20452054ca3b144e42945268a2d0f4e1f8483d8a4528da291a053c38b003d021e0c887be80eb1f5c3f286ce8073007c2a3850b0072157a027c06505ad01360438aa100ea013c5ad8c1114960ac40268003180e115409680a70032066475640a7a22e4e1c1ca925b101247744d1404d8152002494483a5270e43c4026408f827e03840a9408783462ca203ac167171d013e5258aa1010e01d40278c10810f292c5608acd0bba052416e90150ce219bc5948aff15da29ac570404f8716013a03acb0b14222b02034cf6f014e4c6c6e04059800600fa01dc6790485009e1c7801f803e013c85890850f8e1b0416380590c72156406b828102ea0aa40139276803f002c02790b1003e155c28e8521010e032401d80e304a100ee02790b1003e155c00587c70d82473c5fc80752915007e01d804f003e47140848a488077002c02791c50caa42c432384bb0c321f1c360803b081a0a04076849704aa107a01dc7c7009e42c4034800b238a47dc00f8619269a307c3238805210a300436083670aca0fe40ae93b3000e00ec013802504aa047c96682eb025e3014354910a803f013c8e28647216220143e3800b0d820d9c000801f021201a44e48559000e1b9443981b9151500ee01d8fcd1f6e3b7c37f8f1680773f146ac8fcc803f2014000804f238a191c3e3908500163004360836700761a0c30c934d1496007c1fa8a1b148e28b450386690ad24ff416e8644803f28fc4088a2b101e28641b4801e810f03241d1404f900a1f1c0278e89010e042409c90e523462722043c04f010b182c03280d4809f013c84288050f8e2d640428a48809f20140008087009e157c047948a809f1f1c4028001017e013c8428019232e001c37b80db00a2074c8ac8455083624dc61c8f6b1dbe26bc7db4087970e1f1c4028001017e013c0038173010e014488b8106810f001c4028b99210a4d1410d8086811f201400081270aca023c4028001024e15940278007020e254c01480db146e016c02841278ab22e1c2ac811b803206340cc8ee8809f201400087c7017e421404f80b30a5e042436c85cb023649a4003821b18722aec027902700a1046e40280010f8e02fc0b9809e8213201404f803b02e5041e4ee80110566272a07fd0f1289643ba042cc0515e62f4c0428c1a81eb055480840f3871600ea06ad43f144d02ce36f8126807702cc32b893f06aa4744081803a8167195c1ab409f824e469c46f40938742496c61c403b803200ec045d2f9187902161048601051d01d641d809b290e046c0b840679ba2098454a40558fce00041124015802a02140ae805503ae14ca02ac01500aa147c25a80f701de0ad202ac01503ae3fc2029cf151dba06dc71c401596120574003809f0ab6005406d8051060201142078ac900a900562ad8007013e0e5400a8093096a01b403c8074802b05741ca8007013e155c2ad801500aa014c03c84b5085e4dec49792f9041e50fc04582ff06b6019c2ef8001075d) (ReplayFast.packedGroup 6 0x11604287970a9e01140d5401da07e4d3c09e80aa800b1b0c035801d0a6e006c023883b010a026c126804f000a05542594005800a026c02793f900d6007429b8085071243c43dd406b8136007429b80051fde0214035872721f216ca04dc01d0a6e064a047c0c52896448a00ec005003a0934035801b059a452407f401d800a0214361801d007e023a00ec0850d860074047c009008e20ec047401d80a2000c00e81390aa5007600e80050136031e80681da81370064505814b189d007604d8003000a0934361835b0c9e195c9f48085003a246204dc06b0d8620ec95e8109095e01ac04d934f000a1b0c41d8117018d03fe06480db000e021407f8822825f521c02b815e81e7177c43981bb1515032e042882310761e6c8364005a70e0934813801b01961ffc0278153088e2f3c0028108819709348138395170e4e1a022c58513e100be08a8065013a032c0228c5b06120c3432e8089029200ba022c0cb022a019404e910f226e084c829810712d6174c127899901e603dc43d8045088639c40978085072200cc219828506d22b32079c06512d603ca065c06502ba032c83985cb01e504ae032804f025602220abc417010905568f690ee82a7002402740d786de0dc453240a78dca0222038c09d00e204a406b80a721c905460cb81811161034e41d80d2822b045400c41498142066a09ac5510006154a08fc6990446518a08ac36f162d02a60c68cc0810b0214028801906d2286a042ca4d146e290c042811f0152000c08a813503c5045608a8084823f290c51b8a2721aa2914042811f05ea27d45628114823f290c5138475146e02140a4811f149505263e68fd30faa1e548ad93cd076e14dc295411f8a3e05b406a86bc810b021452140f9823e1542073c065014e039a013c0f9004d02160428026801f003c01340f581ea009a065c0cb004d0506a47802680430084013413f82ee009a00bc017004d04f60c28026817302e4013413b82aa009a09cd41d004d04de0a88026826725dc013412f8862009a095c49d004d01960328026825322d401340818102009a092d3f1004d025e04b8026823f112c0134111986a009a087c9d9004d04265998026820f516401340398072009a079d31f004d03c69e5802681db187c45c40eb88a2009a073d43f004d038e9fb802681c3417401340dfa73e009a06bd363004d030692f8026817f1cc401340bb8c1e009a053c60d004d02863058026813b17ac01340958bd2009a049c5e7004d02461608026811b1224013408b8922009a044c639004d01d603a89dd14ce1f347e98643157501d657b805180a20224079838b00ea029c079838b0db61534044c0f307161314053803f0db501ee1ca80010d7101d683093c280d71b0c269403385da00ca030c0a116ed00e62f4863c804f303c0308b8d16b2009c32f8039180a007c1c68af3048e29241b4806b026e306c90e8bd3104a03aa030c039180a2d640538c2114921e3c82787dd0dc6018404640279492009c03d83691719009e03d8b8d16b2009c610838500721fdc044875300e902263628b5880f701ec193800b218e303a03dcb59004e30841c280390fee3014096869700f6306c2d787df11de0c7c19182d904122c9c8b08af280f7303c005851f0d3601ec1ef9465068203042b2833f084901ee34d8b59004e30841c28039181e3014096869700162f4c3da87df11de0c7c16c88d7164d009e0058c0f0a3e00e46028b5909ae451c1938bd300f62e340138af3017e0ffa03dcc0f0016135c193801f06e600e46028b59025a1a5c16e831f0e7e3f743624039801601ec01c808880f72d640458c1f0d1601ec593836f1492002c2508c21070a02343e987cd11de1dd47e989ab0ed61b3482381290a0214dc9f78c1a811701ec005850f181e000c0cf855e80f72924045800b09421fec18582df22c21a0c350869d18362bcc6108c1f17ee1f243ee8c170dc6224c03d808c8117002c0458039181d022e5c6800b16b230841b494690cde022a046c00b21be022e60b90a5176501ee1b88a9e809f013c1d2405187160142030c199031a1f8a027c01b01b5012e3ff839080370064003809511a2522c046806100362cf403d8919024a09ac86d84788037018400380952916234400c801b0096013c15e8391000e0254a45801911a20184025804f04d609cc04680650126006c1b982b1270e0d6c8a9864f1232292c256858b1fb215fc1b789f8809f03c4032801b06e60ac488880b71fc6022c1c4835b009e0b7c1074061800e0254a45808d11a2019400c826f00c241640d986f68097001c04a948b011a03c4468806500320e4c40c92751232012c41b826f00c2416437b404b87261e8423c82c9049a0d6c025856a811723e404887431fb2027203dc39300f61974032801b10ca022a04ac00714160064003844711a5024e1c980071885023614d928880c308e4030408b82ce022c2f18b8101162dfc33c8007031e00641b880bb057a09cc135816f060a15fc5bd408b8e661e4415d8393229501460288699003e4f0a028c01f1486280c045869900a20e84046882280a3014406d408ba2ce1b040ac801f17c5020e91b935280ff4f6c06d40559076039c38d883b03421c840c68da0807b4d6c0634033827a15b4041401581d2448c01280c68003008c02a854d00fe008c1eb91ad0cee))) (q (q (ReplayFast.packedGroup 6 0x19e432b8c3300f500d65f1899d00a22344042800d06a23fd436186d10a9e04543619487107600d201dc085000205cc00a8c4b115900d6042812f10da00c61328118805b173c01a401d8002021200dc00d0109005e1c4800c801304c40424001801a0e5400088090012001453b80188003003400080150012001400e805f0036005c063401d801a0e5400d838923ba0044000801d002a031492d8009000a008c02687d900ea0acc4d18a81038a00b200ec03b02ba20a400680010012001400d8051002a44dc9a291d720e6040c0ff8015268a40fc01880a320ae0014008801900ce1234049801c807700341c4839500a2012c0008009000a005489b934503f90006004800500024be40068395003600ec00c80d10ffe2f3c246403b801a002400d803b007e005e00b80888077003400d855901110006006801b0086156404480430006075c0008009000a00340e8801b07120144008801912a600ec17f81a1031a0d6c8888da0808700340048395003600fc16f87ff06b620a40ae9073095e0442000c00d00120e544048059001a0e544048009000a074400d838900a200040088019007729ec53a80d70bee0634159803a8003000400683951012006c361804302220d6c32786570cc601144c584be808b003400d8051026a02fc5d14043801a0e54404814b001300341ca80090d7a2eec000850f236246bc4a94009801200341ca80230d7900ee0e58a808013003400d800903da51341a9803a8013414c89b934f001a0e5400d838900a2010c025820103fa19d4004874d07a6288c35c4043801a0e54a2680530083000435e403b82fa4aec61e400d8082020c00683a0806f4a24a43400d808200dc01d805100ca49a40069161204e445c98c82590116128c022400d80ca00ec006804300c2446c17380db201a0c72030c0ed26362f72021c03b001a457c0304041806e00ec020800701b643c40a2808706964c62020c0410742003407b80a6808300dc03f83a0806f010401b803b0006010c003931900d5018698d8b2c8087010c88b80c8808700ec006804325ee00640d08dc88087075c1d040418076003403b82b1000e0af416292f7282601a201bc03700e600ea01bc03b001a1b0c01b883b0e421c7a01bc0370077003401d88df00861b0c41d804102a2302a021c6c301a500ee01d807d22a600348d382448077010c006c00d00f2014406c400d80c2003400a80c5001a0dcc0308079002a496c01d400d80c2157c0308015011a01e404283730b66021400691ef263226a40d68a8a811b0dcc03280c90282409a045d0f11b6e03b41cd406180c201e41b986c300060214059803508be032a030c37300c2020e06a80da80c300140428559000e01e40288345026a009c0088061057e19842c0838116b901f6001801480f301e415e800722c20dcc06d905906e64c6c082948680f30dcc03bd161019101ce0c3808680df0ce40274037818a00da029c6c30d3a19e416f87fb1086080c0568ff4808f011c2ac80531416006c2d280c6808f156450585590032234c023891e80a7156450585592652014a035c6df01090156a438053810a454c41140478916063c376803d800a4bda01dc085006f01f447e8e2d038a3b3a01ac14f026100960b98014803f014400f80a10d8205cc00a86d3004a15640134025822a05cc012804f11a20bf40ee40258aca022c04680eb2915005601d8015022a009404d8085006a014c0dd81bf006e37cc00c883b03123652012c035010a014c0e081bb006e009441d8ecf22a623ea012c035010a014c0e08072802b00ec02a81d7006a021402981c1037e00947f78015008e454c0478ddd2222060a00ac025007600d40428053038206ec00a8ece804b00ec02a81d703aa021401a8053037606fc01b802522a637cc01e864f0cae0b7c4c3402580760e54003815300aa23b40eb8023010a00d402981bb037e00dc3ff80251be620ec01e91bb00dd009601d8395000e054c8918025259e05aa029c05322a6253a029c019010a014c01a8189006e20ec6e840359e2a021401a806b10d63c22035c085006a01ac78480791e2901ae01a803b002a045433c803722a6001c02a81d70046020c891912b004a042c03b93b3138a2e8a00ac01504a6023a01ac03b072a001c02a8023006e02147898eff00223c544a991531d4601240e284cf1bfe20ec6d0803501ba06a478b403d871200f2026c389009900de66080370076015432886c30c92008c1ca86b9017a35a469386a91ae500de36186c1010a01ac69f8cbb006e0ada035c88f010900ee042875900aa157c042806b096600ec08a80550ac2029489f8d090a2a00940028ba3091602c45fc40a58a1644fa035c0a522a601aa052c83b290d01561dc805481370e54080405580d6015408a8be3013641cc230811d02c603f204dc06b000e0214079806b0136001c088810f00aa029404a8bae814b038405c8390813701ac042804701b6018e07493da80ab021405280550136006c5f18881010a44dc82992130156118459a83d30186044c5d7806301e60302061c995056902ae02a809b00362f8c04291bb06b602ac0ae907301e60442055c4a11876033a04dcbe3010a055c02380e9052a2cd40898c3b237605fa02ac6c3010a026c02a84b2813701443cb808500a60a544a7406b814a0212023c0c30245) (ReplayFast.packedGroup 5 0x24a439187010200e2004c00514f21c62003c0010006006c09d80850d1e031c00b8036800b000c0028103000e0024376817900a90026042800d000f000c0008007004a04940238088800f0014001800101ea05842af80470ac900160028003000201941d2813b290e04fc9fc803c800b000c01280470002009a001c001000a00240958015001600249c38001000a007c001855902520e4401985da800b046c00380010016046c0029387005d0016007811b0002002c04e80050176024408380390285003e008800f175d0046361811b00160004017400f8d86045432e811b00160014001800101222aa462d830c8017004c00a8085000a00248a880030002046c8d492cf012a026405c801901f623e41c285db00020e4407180f10aa100260018115003a2342003c01d0229001608d8007000a004a003c5cb000204ca002c0ef2221000e00480051052000400f800502ba002400a800707ba000c00580e70aa5002e0008015000603bc09b80b6800b0024000800b002a000c0108011000a008c0008065021e159409d806d001e02d2011d153010a00240058005253e1cec0008011003e0494044400580020084002812b0229004609380148017002c01a8001002a0f5404b400b80121b04042915302990026000800901be0054008800b02ba001c5849073021e0302008c001003e04d2005c0150002025c1ea854c80132ebc00a800322a602140048d9503163a8a004cb4b025a2eaa000c00114160024223818f00030024042800102e5002600480230056021401685570006254c042802d000e00440008115234e0064054818d03423a8c7888f131b4201240a380e5080200a441d809f072a3bfc116800b00b603ec096850900b9008e01580090ac2008c2ae402b80120214015855900020092015c085001200ac2af8047005900ae0048555170e0052004c00900a200ac0b9803b20e605744a9403b8012014401d802b02e6001c0088085022a026c0208a2f0c4600fa020c0090056001c36082951076245a01fc02b0012014408a803b013602140b9800714d100ee0048051022a19e4015803b00a205ca01dc10d00750026042802b0002002456e403b810a036c03188de80572e1c08d4009805600240378114806b153c00a40098056013c361802b006a0ce402b900d001100ae01a815d000e03540418085226e20a40008115007e0e4401d802b10320102015c12100560aec10b80cd22c61a6c8bd85bf041900fe0ae90250d821a6408f882e807702140008115006a05748398295010603540038391015e05cc00a854f026a457440c8387264500d604280350002035401d8115061a)) (q (ReplayFast.packedGroup 1 0x60038001013a000c00d813b06a621040428005009e0194063807121e203e40184007800e0004001801b02760d4c4208085000a013c03280c721e2) (ReplayFast.packedGroup 0 0x600140288000800b0074001c1730005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28347 : (runProg 6 (evenMask 217) (s28347,get4 s28347 0) p28347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h46 h62 h64 h78 h79 h91 h94 h96 h109 h116 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u45 := (R u62 (R u46 (R u14 Z2358 14) 46) 62)
  have u48 := (R u62 (R u46 (R u14 Z2364 14) 46) 62)
  have u42 := (R u62 (R u46 (R u14 Z2367 14) 46) 62)
  have u38 := (R u62 (R u46 (R u14 Z2368 14) 46) 62)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have good : Claims4 f s28347 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4062 u79 79) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z914,(R (R Z4952 u79 79) u91 91),Z914,Z914⟩,⟨(R u4 Z1836 4),(R Z5787 u42 42),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2819 53),(R Z6936 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z168 68),Z4241,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1128 u94 94),(R (R (R Z5094 u45 45) u91 91) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2065,Z6150,Z2065,Z2065⟩,⟨(R Z2998 u126 126),(R Z7131 u94 94),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4473 u38 38) u42 42),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,Z5302,Z1328,Z1328⟩,⟨Z2242,Z6430,Z2242,Z2242⟩,⟨Z3413,(R Z7353 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R (R Z4640 u45 45) u109 109),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1570,(R Z5550 u42 42),Z1570,Z1570⟩,⟨(R Z2609 u116 116),(R Z6738 u94 94),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3729,(R Z7688 u94 94),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4105 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),(R Z4976 u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1954,(R (R Z5834 u45 45) u109 109),Z1954,Z1954⟩,⟨Z2875,(R (R Z6991 u64 64) u128 128),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z218 65),Z4294,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1172,(R (R Z5169 u45 45) u109 109),Z1172,Z1172⟩,⟨(R u121 Z2112 121),(R (R Z6230 u64 64) u128 128),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3037 121),Z7185,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4513 u42 42),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1365,(R (R (R Z5355 u38 38) u45 45) u109 109),Z1365,Z1365⟩,⟨Z2281,Z6510,Z2281,Z2281⟩,⟨Z3505,(R Z7444 u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4684,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z5663 u38 38) u42 42),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2669,(R (R Z6778 u64 64) u128 128),Z2669,Z2669⟩,⟨Z3793,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4158 u45 45) u109 109),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R Z5025 u79 79),Z1023,Z1023⟩,⟨Z1990,Z5978,Z1990,Z1990⟩,⟨(R u57 Z2922 57),Z7042,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z304,(R Z4333 u91 91),Z304,Z304⟩,⟨Z1212,(R Z5219 u91 91),Z1212,Z1212⟩,⟨Z2186,(R (R Z6292 u64 64) u128 128),Z2186,Z2186⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7242,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4559 u42 42) u45 45) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1439 96),(R (R Z5421 u42 42) u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z6594 u116 116),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3575,(R Z7522 u94 94),Z3575,Z3575⟩⟩,⟨⟨Z721,(R Z4905 u79 79),Z721,Z721⟩,⟨Z1749,(R Z5699 u38 38),Z1749,Z1749⟩,⟨(R u117 Z2740 117),(R Z6839 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3858,(R (R Z7826 u64 64) u128 128),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4210,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1090,(R Z5053 u79 79),Z1090,Z1090⟩,⟨Z2024,Z6078,Z2024,Z2024⟩,⟨(R u121 Z2943 121),Z7079,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4385,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),(R Z5255 u38 38),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,Z6358,Z2221,Z2221⟩,⟨Z3319,(R Z7297 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z587 68),Z4598,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u14 Z1506 14),(R Z5496 u91 91),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6670 u64 64) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3644,(R (R Z7604 u64 64) u128 128),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z843 65),(R Z4931 u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,(R Z5758 u42 42),Z1799,Z1799⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6899 u116 116),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4074 u38 38) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,(R (R (R Z4959 u48 48) u79 79) u91 91),Z935,Z935⟩,⟨(R u68 Z1851 68),(R (R Z5795 u45 45) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2833 117),Z6946,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4254 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1137,(R Z5108 u48 48),Z1137,Z1137⟩,⟨Z2070,Z6170,Z2070,Z2070⟩,⟨(R u57 Z3002 57),Z7145,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4482 u38 38) u45 45) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1335 u94 94),Z5309,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2268 u42 42) u48 48),(R (R Z6448 u64 64) u128 128),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3425,(R (R Z7369 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u14 Z660 14),(R Z4654 u48 48),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u96 Z1581 96),(R (R (R Z5559 u45 45) u48 48) u109 109),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2623,(R (R Z6747 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3754,Z7699,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4112 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z984 4),(R (R (R Z4995 u38 38) u48 48) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1966,(R Z5843 u48 48),Z1966,Z1966⟩,⟨Z2882,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u14 Z242 14),Z4301,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1177,(R Z5193 u91 91),Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z6242,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3072,Z7197,Z3072,Z3072⟩⟩,⟨⟨Z493,(R (R Z4524 u45 45) u109 109),Z493,Z493⟩,⟨Z1396,(R (R Z5394 u45 45) u109 109),Z1396,Z1396⟩,⟨Z2287,(R Z6534 u94 94),Z2287,Z2287⟩,⟨Z3534,(R (R Z7460 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨Z709,Z4694,Z709,Z709⟩,⟨(R u1 Z1663 1),(R (R Z5669 u38 38) u42 42),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2681,(R Z6791 u116 116),Z2681,Z2681⟩,⟨Z3806,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4174,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z5032 u45 45) u79 79) u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2004,Z6002,Z2004,Z2004⟩,⟨(R u121 Z2931 121),Z7053,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4344 u48 48) u91 91),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 Z1219 96),(R Z5225 u42 42),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2191,Z6306,Z2191,Z2191⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7256 u64 64) u94 94) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4567 u42 42),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1469 u61 61),(R Z5430 u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2435,(R Z6622 u116 116),Z2435,Z2435⟩,⟨Z3586,(R (R Z7565 u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨Z725,(R Z4910 u79 79),Z725,Z725⟩,⟨Z1760,(R (R Z5717 u45 45) u109 109),Z1760,Z1760⟩,⟨(R u117 Z2744 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3866,(R (R (R Z7842 u64 64) u116 116) u128 128),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4216 u42 42),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1103,(R Z5061 u38 38),Z1103,Z1103⟩,⟨Z2028,(R (R Z6098 u64 64) u128 128),Z2028,Z2028⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7098,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u68 Z365 68),Z4398,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1282 u91 91),(R (R Z5270 u42 42) u48 48),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2225,Z6378,Z2225,Z2225⟩,⟨Z3351,(R (R Z7306 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z595,Z4608,Z595,Z595⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z5505 u91 91),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6688 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3651,(R (R Z7631 u64 64) u128 128),Z3651,Z3651⟩⟩,⟨⟨Z859,(R Z4936 u79 79),Z859,Z859⟩,⟨Z1814,(R (R (R Z5764 u42 42) u45 45) u109 109),Z1814,Z1814⟩,⟨(R u117 Z2782 117),Z6904,(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z3914 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4087 u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z942,(R (R Z4965 u79 79) u91 91),Z942,Z942⟩,⟨(R u68 Z1862 68),(R (R (R Z5820 u45 45) u48 48) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2843 117),Z6962,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4270,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1156,Z5114,Z1156,Z1156⟩,⟨Z2076,Z6190,Z2076,Z2076⟩,⟨(R u57 Z3012 57),(R (R Z7157 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4494 u38 38),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1339 u94 94),(R Z5322 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2272,Z6474,Z2272,Z2272⟩,⟨Z3462,(R (R Z7387 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u14 Z664 14),(R Z4672 u48 48),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5565 u45 45) u109 109),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2658,Z6753,Z2658,Z2658⟩,⟨Z3776,(R (R Z7717 u64 64) u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4126,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z990 4),(R Z5008 u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1973,Z5865,Z1973,Z1973⟩,⟨(R (R Z2906 u116 116) u128 128),Z7019,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R Z275 u78 78),Z4310,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1182,Z5205,Z1182,Z1182⟩,⟨Z2171,Z6260,Z2171,Z2171⟩,⟨Z3088,(R Z7205 u94 94),Z3088,Z3088⟩⟩,⟨⟨Z515,Z4538,Z515,Z515⟩,⟨(R Z1419 u32 32),Z5404,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2292,(R (R Z6562 u94 94) u116 116),Z2292,Z2292⟩,⟨Z3540,(R (R (R Z7488 u64 64) u116 116) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z713,Z4708,Z713,Z713⟩,⟨(R u65 Z1698 65),(R (R (R Z5682 u38 38) u45 45) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2721 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3828,(R (R Z7786 u64 64) u128 128),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4188,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5037 u48 48) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2009,(R Z6022 u116 116),Z2009,Z2009⟩,⟨(R u121 Z2935 121),Z7065,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z334,(R Z4354 u91 91),Z334,Z334⟩,⟨Z1224,Z5229,Z1224,Z1224⟩,⟨Z2198,Z6322,Z2198,Z2198⟩,⟨(R Z3237 u61 61),Z7275,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4579 u42 42),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1485,(R (R (R (R Z5465 u42 42) u45 45) u91 91) u109 109),Z1485,Z1485⟩,⟨(R (R Z2451 u79 79) u109 109),Z6634,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3594,Z7579,Z3594,Z3594⟩⟩,⟨⟨Z758,(R Z4917 u79 79),Z758,Z758⟩,⟨Z1765,(R (R Z5727 u45 45) u109 109),Z1765,Z1765⟩,⟨(R u117 Z2749 117),(R (R Z6882 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4224 u45 45) u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1115,Z5074,Z1115,Z1115⟩,⟨(R (R Z2052 u38 38) u48 48),Z6110,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7109,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u68 Z372 68),Z4406,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1302,(R (R Z5286 u45 45) u109 109),Z1302,Z1302⟩,⟨Z2234,(R (R Z6400 u64 64) u128 128),Z2234,Z2234⟩,⟨Z3357,Z7329,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4625 u45 45) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z5532 u42 42),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z6710 u64 64) u116 116) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3691,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3691,Z3691⟩⟩,⟨⟨Z885,(R Z4941 u79 79),Z885,Z885⟩,⟨Z1818,(R Z5775 u42 42),Z1818,Z1818⟩,⟨(R u117 Z2789 117),Z6914,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4098 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u91 91),(R Z4970 u79 79),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1909 117),(R (R Z5825 u45 45) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2847 117),Z6983,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4286 u48 48),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1162,(R (R (R Z5149 u42 42) u45 45) u109 109),Z1162,Z1162⟩,⟨Z2080,Z6210,Z2080,Z2080⟩,⟨(R u121 Z3026 121),(R (R (R Z7172 u64 64) u116 116) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z470,(R Z4502 u38 38),Z470,Z470⟩,⟨Z1349,(R Z5333 u48 48),Z1349,Z1349⟩,⟨Z2276,(R Z6493 u94 94),Z2276,Z2276⟩,⟨Z3488,(R (R Z7422 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z4680,(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨(R u96 Z1649 96),Z5576,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2662 u116 116),(R Z6769 u94 94),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3784,(R (R Z7731 u64 64) u128 128),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4142 u38 38),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5020 u42 42) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1977,Z5962,Z1977,Z1977⟩,⟨(R (R Z2910 u116 116) u128 128),(R (R Z7035 u64 64) u128 128),(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨Z281,(R (R Z4321 u38 38) u91 91),Z281,Z281⟩,⟨(R Z1208 u32 32),(R (R Z5212 u42 42) u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2182,Z6282,Z2182,Z2182⟩,⟨(R Z3101 u128 128),Z7221,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z541 u79 79),Z4552,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1433 96),Z5409,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2418,Z6578,Z2418,Z2418⟩,⟨Z3566,(R (R Z7500 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z717,Z4726,Z717,Z717⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5694 u38 38),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6820,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3837,(R (R Z7802 u64 64) u128 128),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4196 u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R Z5044 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2013,Z6040,Z2013,Z2013⟩,⟨(R u121 Z2939 121),Z7071,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4368 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),(R (R Z5248 u38 38) u42 42),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2215,(R Z6342 u116 116),Z2215,Z2215⟩,⟨(R Z3259 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4590 u45 45) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1497 u94 94),(R (R (R Z5484 u45 45) u91 91) u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2489,(R (R Z6652 u64 64) u128 128),Z2489,Z2489⟩,⟨Z3633,(R Z7589 u94 94),Z3633,Z3633⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4925 u38 38) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1788,(R (R (R Z5753 u42 42) u45 45) u109 109),Z1788,Z1788⟩,⟨Z2753,Z6886,Z2753,Z2753⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4237,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1124 u94 94),(R Z5081 u48 48),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2060,Z6126,Z2060,Z2060⟩,⟨(R u121 Z2976 121),Z7122,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4420,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1313,(R Z5297 u48 48),Z1313,Z1313⟩,⟨Z2238,Z6414,Z2238,Z2238⟩,⟨Z3385,(R (R Z7342 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4632 u45 45) u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1566,(R (R Z5544 u42 42) u48 48),Z1566,Z1566⟩,⟨Z2582,Z6722,Z2582,Z2582⟩,⟨Z3721,(R (R Z7677 u64 64) u128 128),Z3721,Z3721⟩⟩,⟨⟨Z905,(R Z4946 u79 79),Z905,Z905⟩,⟨(R u4 Z1828 4),(R Z5780 u42 42),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2809 53),(R Z6922 u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4050 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4064 u79 79) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,(R (R (R Z4956 u42 42) u79 79) u91 91),Z915,Z915⟩,⟨(R u4 Z1837 4),(R (R (R Z5789 u45 45) u48 48) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2820 53),Z6937,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z169 68),Z4242,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1129,(R Z5097 u91 91),Z1129,Z1129⟩,⟨Z2066,Z6158,Z2066,Z2066⟩,⟨Z2999,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4474 u38 38) u42 42),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1329,Z5303,Z1329,Z1329⟩,⟨(R (R Z2264 u42 42) u48 48),Z6438,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3417,(R Z7359 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4646 u45 45) u109 109),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1571,(R Z5552 u48 48),Z1571,Z1571⟩,⟨(R Z2610 u116 116),Z6739,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3730,(R Z7690 u94 94),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4106 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z978 4),(R Z4978 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1957,(R (R Z5836 u45 45) u109 109),Z1957,Z1957⟩,⟨Z2878,(R Z6992 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z219 65),Z4296,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1174,Z5182,Z1174,Z1174⟩,⟨(R u121 Z2117 121),Z6234,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3039 121),(R (R Z7187 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z490,(R Z4514 u42 42),Z490,Z490⟩,⟨Z1366,(R (R Z5365 u45 45) u109 109),Z1366,Z1366⟩,⟨Z2282,Z6522,Z2282,Z2282⟩,⟨Z3527,(R Z7450 u94 94),Z3527,Z3527⟩⟩,⟨⟨Z706,Z4689,Z706,Z706⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R (R Z5664 u38 38) u42 42) u45 45) u109 109),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2671,(R Z6783 u94 94),Z2671,Z2671⟩,⟨Z3795,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4166,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R (R Z5029 u45 45) u48 48) u79 79) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1995,Z5986,Z1995,Z1995⟩,⟨(R u57 Z2928 57),Z7044,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z306,(R Z4334 u91 91),Z306,Z306⟩,⟨(R u96 Z1213 96),(R Z5221 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2187 u110 110),Z6294,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7247 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4562 u42 42) u48 48),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1444 u91 91),(R (R (R Z5423 u45 45) u91 91) u109 109),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R Z2425 u45 45) u48 48),(R (R Z6600 u64 64) u128 128),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3577,(R Z7525 u94 94),Z3577,Z3577⟩⟩,⟨⟨Z722,(R (R Z4906 u79 79) u91 91),Z722,Z722⟩,⟨Z1750,(R Z5701 u38 38),Z1750,Z1750⟩,⟨(R u117 Z2741 117),(R Z6845 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3859,(R (R Z7831 u64 64) u128 128),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4212,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1093,(R Z5055 u79 79),Z1093,Z1093⟩,⟨Z2025,Z6082,Z2025,Z2025⟩,⟨(R u121 Z2944 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4388,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R Z5258 u42 42),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,(R Z6362 u94 94),Z2222,Z2222⟩,⟨Z3331,Z7298,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z589 68),Z4602,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u62 Z1507 62),(R Z5498 u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2505 u128 128),Z6678,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3645,(R (R Z7617 u64 64) u128 128),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z845 65),(R Z4932 u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,(R (R (R (R Z5761 u42 42) u45 45) u48 48) u109 109),Z1805,Z1805⟩,⟨(R u53 Z2760 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4080 u79 79),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,(R (R Z4960 u79 79) u91 91),Z938,Z938⟩,⟨(R u68 Z1853 68),Z5802,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2834 117),(R Z6957 u116 116),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4258,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1146,Z5109,Z1146,Z1146⟩,⟨Z2071,Z6174,Z2071,Z2071⟩,⟨(R u57 Z3003 57),(R Z7150 u116 116),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4484 u38 38) u45 45) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1336 u94 94),Z5311,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2269,(R Z6454 u94 94),Z2269,Z2269⟩,⟨Z3427,(R (R Z7376 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4656 u48 48),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R u96 Z1583 96),(R (R Z5561 u45 45) u109 109),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2634,Z6748,Z2634,Z2634⟩,⟨Z3756,(R (R Z7704 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4118 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z986 4),(R Z5003 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1969,Z5856,Z1969,Z1969⟩,⟨(R Z2883 u64 64),Z7006,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z251 u38 38),Z4302,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1178,Z5194,Z1178,Z1178⟩,⟨(R Z2131 u109 109),Z6246,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z3073 u64 64),Z7199,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z499,Z4530,Z499,Z499⟩,⟨Z1398,(R (R Z5396 u45 45) u109 109),Z1398,Z1398⟩,⟨Z2289,(R Z6542 u94 94),Z2289,Z2289⟩,⟨Z3536,(R (R Z7478 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨Z710,Z4696,Z710,Z710⟩,⟨(R u65 Z1689 65),(R (R (R Z5672 u38 38) u45 45) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2684,(R (R Z6792 u64 64) u128 128),Z2684,Z2684⟩,⟨Z3823,(R (R (R Z7767 u64 64) u94 94) u128 128),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4177,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5033 u45 45) u79 79) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2005,Z6006,Z2005,Z2005⟩,⟨(R u121 Z2932 121),Z7057,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z330,(R Z4346 u91 91),Z330,Z330⟩,⟨Z1221,Z5226,Z1221,Z1221⟩,⟨Z2193,(R Z6310 u94 94),Z2193,Z2193⟩,⟨(R (R Z3233 u61 61) u64 64),Z7259,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4570 u42 42),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1470 u61 61),(R (R (R (R Z5446 u38 38) u45 45) u91 91) u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2444,(R (R Z6626 u64 64) u128 128),Z2444,Z2444⟩,⟨Z3589,(R (R (R Z7566 u64 64) u116 116) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z728,(R (R (R Z4913 u45 45) u79 79) u109 109),Z728,Z728⟩,⟨Z1761,(R Z5718 u48 48),Z1761,Z1761⟩,⟨(R u117 Z2745 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3868,(R (R Z7847 u64 64) u128 128),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4217,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1105,(R (R Z5065 u45 45) u109 109),Z1105,Z1105⟩,⟨Z2029,(R (R Z6100 u64 64) u128 128),Z2029,Z2029⟩,⟨(R u57 Z2948 57),Z7099,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4400,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,(R Z5273 u42 42),Z1288,Z1288⟩,⟨Z2230,Z6390,Z2230,Z2230⟩,⟨Z3352,(R (R Z7319 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z599,Z4618,Z599,Z599⟩,⟨(R u14 Z1517 14),(R Z5507 u91 91),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6702 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3684,(R (R (R Z7632 u64 64) u116 116) u128 128),Z3684,Z3684⟩⟩,⟨⟨Z864,(R (R Z4937 u79 79) u91 91),Z864,Z864⟩,⟨Z1815,(R (R (R Z5765 u42 42) u45 45) u109 109),Z1815,Z1815⟩,⟨(R u117 Z2783 117),(R Z6907 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4088 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u91 91),(R (R Z4967 u38 38) u79 79),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1900 117),(R (R (R Z5822 u45 45) u48 48) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2844 117),Z6964,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4274 u42 42),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1158,(R (R (R Z5130 u38 38) u45 45) u109 109),Z1158,Z1158⟩,⟨Z2077,(R Z6194 u94 94),Z2077,Z2077⟩,⟨(R u57 Z3013 57),Z7160,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z436,(R Z4496 u38 38),Z436,Z436⟩,⟨(R Z1340 u94 94),(R Z5326 u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2273,(R Z6486 u116 116),Z2273,Z2273⟩,⟨Z3465,(R (R Z7391 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z4674,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u96 Z1637 96),(R Z5566 u48 48),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2659,Z6755,Z2659,Z2659⟩,⟨Z3778,Z7720,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z35,(R Z4130 u91 91),Z35,Z35⟩,⟨(R u68 Z999 68),(R Z5009 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1974 u110 110),Z5867,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2907 u116 116) u128 128),(R (R Z7021 u64 64) u128 128),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R Z276 u78 78),Z4312,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1186,Z5207,Z1186,Z1186⟩,⟨Z2176,Z6266,Z2176,Z2176⟩,⟨Z3094,(R (R Z7214 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z517,Z4540,Z517,Z517⟩,⟨(R Z1420 u32 32),Z5405,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2293,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2293,Z2293⟩,⟨Z3545,(R Z7491 u94 94),Z3545,Z3545⟩⟩,⟨⟨Z714,Z4717,Z714,Z714⟩,⟨(R u65 Z1700 65),(R (R (R Z5683 u38 38) u45 45) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2725 53),(R Z6808 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3829,(R (R Z7790 u64 64) u128 128),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4190,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5038 u48 48) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2010,(R (R Z6026 u64 64) u128 128),Z2010,Z2010⟩,⟨(R u121 Z2936 121),(R Z7066 u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4357 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1226 96),Z5231,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2204,Z6330,Z2204,Z2204⟩,⟨Z3256,(R Z7276 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u4 Z566 4),(R Z4585 u42 42),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1487,(R (R Z5469 u42 42) u91 91),Z1487,Z1487⟩,⟨(R (R Z2453 u79 79) u109 109),Z6642,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3596,Z7582,Z3596,Z3596⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z4921 u79 79),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1771,(R (R Z5728 u45 45) u109 109),Z1771,Z1771⟩,⟨(R u117 Z2750 117),(R (R (R Z6883 u64 64) u116 116) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4226 u48 48),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1118,(R Z5076 u38 38),Z1118,Z1118⟩,⟨(R (R Z2056 u38 38) u48 48),Z6114,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u57 Z2955 57),(R (R Z7117 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4409,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1305,(R (R Z5288 u45 45) u109 109),Z1305,Z1305⟩,⟨Z2235,Z6402,Z2235,Z2235⟩,⟨Z3359,(R (R Z7331 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4626 u45 45) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1553,Z5538,Z1553,Z1553⟩,⟨Z2560,(R (R (R Z6712 u64 64) u116 116) u128 128),Z2560,Z2560⟩,⟨Z3692,(R (R Z7659 u64 64) u128 128),Z3692,Z3692⟩⟩,⟨⟨Z895,(R Z4943 u79 79),Z895,Z895⟩,⟨(R u4 Z1822 4),(R Z5776 u42 42),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2806,(R (R Z6916 u64 64) u128 128),Z2806,Z2806⟩,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4100 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u91 91),(R (R (R Z4971 u45 45) u79 79) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1913 117),(R (R Z5828 u45 45) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2848 117),Z6985,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4290,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1163,(R Z5154 u42 42),Z1163,Z1163⟩,⟨Z2081,Z6214,Z2081,Z2081⟩,⟨(R u121 Z3027 121),Z7173,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z476,(R Z4504 u38 38),Z476,Z476⟩,⟨Z1358,Z5334,Z1358,Z1358⟩,⟨Z2278,(R Z6494 u94 94),Z2278,Z2278⟩,⟨Z3498,(R (R Z7433 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R u14 Z669 14),Z4681,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5583,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2665,Z6770,Z2665,Z2665⟩,⟨Z3786,(R Z7735 u94 94),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4150 u42 42),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z5021 u45 45) u79 79) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1982,Z5966,Z1982,Z1982⟩,⟨(R (R Z2911 u116 116) u128 128),(R (R (R Z7036 u64 64) u116 116) u128 128),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨Z301,(R (R Z4322 u38 38) u91 91),Z301,Z301⟩,⟨Z1209,(R (R (R Z5214 u45 45) u91 91) u109 109),Z1209,Z1209⟩,⟨(R Z2183 u110 110),Z6284,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3102 u116 116),(R (R Z7226 u64 64) u128 128),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4554 u42 42),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1435,Z5411,Z1435,Z1435⟩,⟨Z2419,Z6582,Z2419,Z2419⟩,⟨Z3568,(R (R Z7511 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨Z718,Z4727,Z718,Z718⟩,⟨(R Z1736 u42 42),(R Z5695 u38 38),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2737 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3839,(R (R Z7811 u64 64) u128 128),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4198,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1076,(R Z5046 u79 79),Z1076,Z1076⟩,⟨Z2018,Z6042,Z2018,Z2018⟩,⟨(R u121 Z2940 121),(R Z7072 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4374 u38 38),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5250 u38 38) u45 45) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2216,(R (R Z6346 u64 64) u128 128),Z2216,Z2216⟩,⟨(R Z3260 u128 128),(R (R Z7286 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4592 u45 45) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1498 u94 94),(R (R (R Z5485 u45 45) u91 91) u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2498,Z6654,Z2498,Z2498⟩,⟨Z3635,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3635,Z3635⟩⟩,⟨⟨Z811,(R (R Z4927 u42 42) u79 79),Z811,Z811⟩,⟨Z1789,(R Z5755 u42 42),Z1789,Z1789⟩,⟨(R u53 Z2754 53),Z6888,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4238,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1125,Z5087,Z1125,Z1125⟩,⟨Z2061,(R Z6130 u94 94),Z2061,Z2061⟩,⟨(R u121 Z2980 121),Z7123,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z387,(R Z4469 u38 38),Z387,Z387⟩,⟨Z1316,Z5298,Z1316,Z1316⟩,⟨Z2239,Z6418,Z2239,Z2239⟩,⟨Z3386,(R Z7343 u94 94),Z3386,Z3386⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4634 u45 45) u109 109),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1567,(R Z5545 u42 42),Z1567,Z1567⟩,⟨Z2585,(R (R Z6730 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3725,(R (R Z7681 u64 64) u128 128),Z3725,Z3725⟩⟩,⟨⟨Z908,(R Z4947 u79 79),Z908,Z908⟩,⟨(R u4 Z1831 4),(R Z5782 u42 42),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2810 53),Z6923,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4054 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4066 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z916,(R (R Z4957 u79 79) u91 91),Z916,Z916⟩,⟨(R u4 Z1838 4),(R (R Z5792 u45 45) u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2821 53),Z6943,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z170 68),Z4250,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1134,(R Z5105 u42 42),Z1134,Z1134⟩,⟨Z2067,(R Z6162 u116 116),Z2067,Z2067⟩,⟨(R u57 Z3000 57),Z7142,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4480 u38 38),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1330,Z5304,Z1330,Z1330⟩,⟨(R Z2266 u42 42),(R Z6442 u116 116),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3422,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z4648 u45 45) u109 109),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1572,Z5555,Z1572,Z1572⟩,⟨Z2611,Z6745,Z2611,Z2611⟩,⟨Z3732,(R Z7691 u94 94),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4109 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z980 4),(R (R Z4991 u38 38) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1962,(R Z5838 u48 48),Z1962,Z1962⟩,⟨(R Z2880 u64 64),(R Z6998 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z225,Z4298,Z225,Z225⟩,⟨Z1175,Z5186,Z1175,Z1175⟩,⟨(R u121 Z2119 121),Z6236,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3050 u91 91),(R Z7192 u94 94),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R Z491 u78 78),Z4520,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1367,(R (R (R Z5374 u42 42) u45 45) u109 109),Z1367,Z1367⟩,⟨Z2284,(R (R Z6530 u64 64) u128 128),Z2284,Z2284⟩,⟨Z3530,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3530,Z3530⟩⟩,⟨⟨Z707,Z4690,Z707,Z707⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z5666 u38 38) u42 42),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2675,Z6784,Z2675,Z2675⟩,⟨Z3797,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z88,Z4170,Z88,Z88⟩,⟨(R u53 Z1032 53),(R (R (R Z5030 u45 45) u79 79) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2002,(R Z5990 u94 94),Z2002,Z2002⟩,⟨(R (R u57 Z2929 57) u61 61),Z7050,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z323,(R (R (R Z4338 u45 45) u91 91) u109 109),Z323,Z323⟩,⟨(R u96 Z1216 96),(R Z5223 u38 38),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2188 u110 110),Z6298,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7248 u94 94),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4565 u42 42),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,(R (R Z5424 u48 48) u91 91),Z1447,Z1447⟩,⟨Z2432,Z6602,Z2432,Z2432⟩,⟨Z3582,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3582,Z3582⟩⟩,⟨⟨Z723,(R Z4907 u79 79),Z723,Z723⟩,⟨Z1752,(R Z5706 u38 38),Z1752,Z1752⟩,⟨(R u117 Z2742 117),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3860,(R (R (R Z7832 u64 64) u116 116) u128 128),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4213 u42 42),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1098,Z5057,Z1098,Z1098⟩,⟨Z2026,Z6092,Z2026,Z2026⟩,⟨(R u121 Z2945 121),Z7089,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4392 u45 45) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),Z5267,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,Z6366,Z2223,Z2223⟩,⟨Z3335,Z7304,Z3335,Z3335⟩⟩,⟨⟨(R u68 Z590 68),Z4605,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u14 Z1508 14),(R Z5500 u91 91),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6682 u116 116),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3647,(R (R Z7622 u64 64) u128 128),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z849 65),(R Z4933 u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,(R (R (R Z5762 u42 42) u45 45) u109 109),Z1808,Z1808⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6901,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4082 u42 42) u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,(R (R Z4961 u79 79) u91 91),Z940,Z940⟩,⟨(R u68 Z1857 68),(R (R (R Z5818 u45 45) u48 48) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2835 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4265 u38 38),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1151,Z5111,Z1151,Z1151⟩,⟨Z2072,Z6182,Z2072,Z2072⟩,⟨(R u57 Z3010 57),(R (R Z7151 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4490 u38 38),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1337 u94 94),(R Z5313 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2270,Z6466,Z2270,Z2270⟩,⟨Z3428,Z7380,Z3428,Z3428⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z4658 u48 48),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u96 Z1588 96),(R (R Z5562 u45 45) u109 109),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2635,Z6749,Z2635,Z2635⟩,⟨Z3763,Z7712,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4120 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z987 4),(R (R (R Z5004 u45 45) u79 79) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1971 u110 110),Z5859,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2895,(R (R Z7008 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z264,Z4303,Z264,Z264⟩,⟨Z1179,(R (R Z5200 u45 45) u109 109),Z1179,Z1179⟩,⟨Z2164,(R Z6254 u94 94),Z2164,Z2164⟩,⟨(R Z3074 u64 64),(R (R Z7201 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z512,Z4532,Z512,Z512⟩,⟨(R Z1415 u32 32),(R Z5399 u48 48),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2290,(R Z6546 u94 94),Z2290,Z2290⟩,⟨Z3538,(R (R Z7482 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z711,Z4698,Z711,Z711⟩,⟨(R u65 Z1692 65),(R Z5675 u38 38),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2690,Z6793,Z2690,Z2690⟩,⟨Z3826,(R (R (R (R Z7768 u64 64) u94 94) u116 116) u128 128),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4178,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z5035 u45 45) u79 79) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2007,Z6010,Z2007,Z2007⟩,⟨(R u121 Z2933 121),(R Z7058 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4350 u91 91),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u96 Z1222 96),(R (R Z5227 u45 45) u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2194,Z6314,Z2194,Z2194⟩,⟨(R (R Z3234 u61 61) u64 64),Z7262,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4574 u42 42),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1473 u61 61),(R (R (R Z5456 u45 45) u91 91) u109 109),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z6628 u64 64) u128 128),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3591,(R (R Z7577 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z729,(R (R Z4914 u48 48) u79 79),Z729,Z729⟩,⟨Z1762,(R (R (R Z5725 u45 45) u48 48) u109 109),Z1762,Z1762⟩,⟨(R u117 Z2747 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3873,(R (R (R Z7848 u64 64) u116 116) u128 128),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4218,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1108,Z5072,Z1108,Z1108⟩,⟨Z2030,Z6102,Z2030,Z2030⟩,⟨(R u57 Z2950 57),Z7100,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4402,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1299,(R Z5274 u42 42),Z1299,Z1299⟩,⟨Z2232,(R Z6394 u116 116),Z2232,Z2232⟩,⟨Z3353,(R Z7322 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u14 Z602 14),Z4620,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u62 Z1518 62),(R (R Z5522 u38 38) u42 42),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6706 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3689,(R (R Z7642 u64 64) u128 128),Z3689,Z3689⟩⟩,⟨⟨Z877,(R Z4938 u79 79),Z877,Z877⟩,⟨Z1816,(R (R (R Z5767 u42 42) u45 45) u109 109),Z1816,Z1816⟩,⟨(R u117 Z2785 117),Z6908,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z3934 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4090 u45 45) u79 79) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,(R Z4968 u79 79),Z966,Z966⟩,⟨(R u117 Z1903 117),(R (R Z5823 u45 45) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2845 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4277,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1160,(R (R Z5131 u38 38) u48 48),Z1160,Z1160⟩,⟨Z2078,Z6200,Z2078,Z2078⟩,⟨(R u57 Z3014 57),(R (R Z7162 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4498 u38 38),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1346,Z5329,Z1346,Z1346⟩,⟨Z2274,(R (R Z6490 u64 64) u128 128),Z2274,Z2274⟩,⟨Z3467,(R (R Z7396 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u14 Z666 14),Z4676,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 Z1638 96),(R Z5568 u48 48),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2660 u116 116),(R (R Z6763 u64 64) u128 128),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3780,(R (R Z7722 u64 64) u128 128),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4132 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5011 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1975 u110 110),Z5954,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2908 u116 116),(R (R Z7026 u64 64) u128 128),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4314 u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1203 u32 32),(R Z5208 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2177,Z6270,Z2177,Z2177⟩,⟨(R (R Z3099 u116 116) u128 128),(R Z7217 u94 94),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨Z523,Z4541,Z523,Z523⟩,⟨(R u96 Z1431 96),Z5407,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2294,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2294,Z2294⟩,⟨Z3550,Z7492,Z3550,Z3550⟩⟩,⟨⟨Z715,Z4718,Z715,Z715⟩,⟨Z1706,(R (R (R Z5684 u38 38) u45 45) u109 109),Z1706,Z1706⟩,⟨(R u53 Z2729 53),Z6809,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3830,(R (R Z7795 u64 64) u128 128),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4193 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5041 u48 48) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2011,Z6034,Z2011,Z2011⟩,⟨(R u121 Z2937 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4358 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1228 96),Z5232,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2207,Z6338,Z2207,Z2207⟩,⟨Z3257,(R (R Z7277 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u68 Z574 68),(R Z4586 u42 42),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1495 u94 94),(R Z5478 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2485,(R Z6646 u116 116),Z2485,Z2485⟩,⟨Z3613,(R (R Z7587 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4922 u79 79) u91 91),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1782,(R (R Z5729 u45 45) u109 109),Z1782,Z1782⟩,⟨(R u117 Z2751 117),Z6884,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4230,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1121,Z5079,Z1121,Z1121⟩,⟨Z2058,Z6118,Z2058,Z2058⟩,⟨(R u121 Z2974 121),(R Z7118 u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4410,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1310,(R (R Z5289 u45 45) u109 109),Z1310,Z1310⟩,⟨Z2236,Z6406,Z2236,Z2236⟩,⟨Z3373,(R Z7333 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4628 u45 45) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1564,Z5539,Z1564,Z1564⟩,⟨Z2576,Z6716,Z2576,Z2576⟩,⟨Z3696,(R (R Z7666 u64 64) u128 128),Z3696,Z3696⟩⟩,⟨⟨Z901,(R (R (R Z4944 u45 45) u79 79) u109 109),Z901,Z901⟩,⟨(R u4 Z1825 4),(R Z5778 u42 42),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2807 53),Z6917,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4102 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R (R Z4972 u48 48) u79 79),Z970,Z970⟩,⟨(R Z1919 u109 109),(R (R Z5831 u45 45) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2857,Z6986,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z213 65),Z4291,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1165,(R (R Z5166 u45 45) u109 109),Z1165,Z1165⟩,⟨Z2082,Z6222,Z2082,Z2082⟩,⟨(R u121 Z3028 121),(R Z7178 u94 94),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z482,(R Z4509 u38 38),Z482,Z482⟩,⟨Z1363,Z5336,Z1363,Z1363⟩,⟨Z2279,Z6498,Z2279,Z2279⟩,⟨Z3501,Z7439,Z3501,Z3501⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4682,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5585,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2667,Z6776,Z2667,Z2667⟩,⟨Z3787,(R Z7736 u94 94),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4153,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5022 u48 48) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1984,Z5970,Z1984,Z1984⟩,⟨(R u57 Z2914 57),Z7038,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z302,(R (R Z4329 u42 42) u91 91),Z302,Z302⟩,⟨(R u96 Z1210 96),(R (R Z5215 u48 48) u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2184 u110 110),(R Z6286 u116 116),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R (R Z3103 u116 116) u128 128),(R (R Z7237 u64 64) u128 128),(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z4557 u42 42) u45 45) u109 109),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1436,Z5412,Z1436,Z1436⟩,⟨Z2420,Z6590,Z2420,Z2420⟩,⟨Z3570,Z7516,Z3570,Z3570⟩⟩,⟨⟨Z719,Z4728,Z719,Z719⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5697 u38 38),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u117 Z2738 117),(R Z6829 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3841,(R (R Z7816 u64 64) u128 128),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4200,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1087,(R Z5047 u79 79),Z1087,Z1087⟩,⟨Z2021,Z6054,Z2021,Z2021⟩,⟨(R u121 Z2941 121),Z7073,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4378,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),(R (R Z5251 u38 38) u48 48),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2217,(R (R Z6348 u64 64) u128 128),Z2217,Z2217⟩,⟨(R Z3261 u128 128),(R (R Z7291 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4594 u48 48),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1499,(R (R (R Z5487 u45 45) u91 91) u109 109),Z1499,Z1499⟩,⟨(R (R Z2501 u110 110) u128 128),Z6662,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3637,Z7597,Z3637,Z3637⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4929 u45 45) u79 79) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R Z5756 u42 42),Z1790,Z1790⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6892,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4239,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1126 u94 94),(R Z5088 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2062,Z6142,Z2062,Z2062⟩,⟨(R u121 Z2981 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4470 u38 38),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1317,Z5299,Z1317,Z1317⟩,⟨Z2240,Z6422,Z2240,Z2240⟩,⟨Z3388,Z7350,Z3388,Z3388⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4636 u45 45) u109 109),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1568,(R Z5547 u42 42),Z1568,Z1568⟩,⟨(R Z2607 u116 116),Z6732,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3726,(R (R Z7686 u64 64) u128 128),Z3726,Z3726⟩⟩,⟨⟨Z911,(R Z4948 u79 79),Z911,Z911⟩,⟨(R u4 Z1833 4),(R Z5783 u42 42),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2817 53),Z6929,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4056 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4068 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R (R (R (R Z4958 u45 45) u79 79) u91 91) u109 109),Z917,Z917⟩,⟨(R u68 Z1848 68),(R (R Z5793 u45 45) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2822 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z171 68),Z4252,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1135,Z5106,Z1135,Z1135⟩,⟨Z2068,(R (R Z6166 u64 64) u128 128),Z2068,Z2068⟩,⟨(R u57 Z3001 57),(R (R Z7144 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4481 u38 38) u45 45) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1334,Z5306,Z1334,Z1334⟩,⟨(R Z2267 u48 48),(R (R Z6446 u64 64) u128 128),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3424,Z7367,Z3424,Z3424⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z4652 u48 48),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1573,Z5556,Z1573,Z1573⟩,⟨Z2613,(R Z6746 u116 116),Z2613,Z2613⟩,⟨Z3753,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4110 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),(R (R (R (R Z4994 u38 38) u45 45) u79 79) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1963,(R Z5839 u48 48),Z1963,Z1963⟩,⟨(R Z2881 u64 64),(R (R Z6999 u94 94) u116 116),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z228,Z4300,Z228,Z228⟩,⟨Z1176,Z5189,Z1176,Z1176⟩,⟨(R u121 Z2123 121),Z6238,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3052,Z7193,Z3052,Z3052⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4522 u45 45) u109 109),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1394,(R (R Z5393 u45 45) u109 109),Z1394,Z1394⟩,⟨Z2285,(R (R Z6532 u64 64) u128 128),Z2285,Z2285⟩,⟨Z3531,Z7458,Z3531,Z3531⟩⟩,⟨⟨Z708,Z4692,Z708,Z708⟩,⟨Z1659,(R (R Z5667 u38 38) u42 42),Z1659,Z1659⟩,⟨Z2677,Z6790,Z2677,Z2677⟩,⟨Z3803,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4172,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5031 u45 45) u79 79) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2003,Z5994,Z2003,Z2003⟩,⟨(R u121 Z2930 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4342 u48 48) u91 91),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1217 96),Z5224,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2189,Z6302,Z2189,Z2189⟩,⟨Z3211,(R Z7254 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z555 4),(R Z4566 u42 42),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1450,(R Z5428 u91 91),Z1450,Z1450⟩,⟨Z2433,Z6606,Z2433,Z2433⟩,⟨Z3585,(R (R Z7538 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨Z724,(R (R Z4909 u38 38) u79 79),Z724,Z724⟩,⟨Z1755,(R (R (R Z5709 u42 42) u45 45) u109 109),Z1755,Z1755⟩,⟨(R u117 Z2743 117),Z6853,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3861,(R (R Z7841 u64 64) u128 128),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4214 u42 42),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1101,Z5059,Z1101,Z1101⟩,⟨Z2027,(R Z6094 u116 116),Z2027,Z2027⟩,⟨Z2946,Z7096,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z361 68),(R Z4394 u48 48),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z5269 u42 42) u45 45) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z6374,Z2224,Z2224⟩,⟨Z3341,(R Z7305 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z592 68),Z4606,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u62 Z1509 62),(R Z5502 u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6686 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3649,(R (R Z7626 u64 64) u128 128),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z851 65),(R Z4934 u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1813,(R (R (R Z5763 u42 42) u45 45) u109 109),Z1813,Z1813⟩,⟨(R u117 Z2780 117),Z6902,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4085 u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z941,(R (R Z4963 u79 79) u91 91),Z941,Z941⟩,⟨(R u68 Z1859 68),(R (R (R Z5819 u45 45) u48 48) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2836 117),(R Z6961 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4266 u38 38),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1155,Z5112,Z1155,Z1155⟩,⟨Z2073,Z6186,Z2073,Z2073⟩,⟨(R u57 Z3011 57),Z7155,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4492 u38 38),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1338,(R (R Z5317 u42 42) u91 91),Z1338,Z1338⟩,⟨Z2271,Z6470,Z2271,Z2271⟩,⟨Z3430,Z7385,Z3430,Z3430⟩⟩,⟨⟨(R u14 Z663 14),(R Z4670 u48 48),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1594,(R (R Z5563 u45 45) u109 109),Z1594,Z1594⟩,⟨Z2639,Z6751,Z2639,Z2639⟩,⟨Z3775,Z7715,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4122,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z989 4),(R Z5006 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1972 u110 110),Z5861,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2901,(R (R Z7015 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z270,Z4309,Z270,Z270⟩,⟨Z1180,Z5204,Z1180,Z1180⟩,⟨Z2166,Z6258,Z2166,Z2166⟩,⟨(R Z3075 u64 64),Z7202,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z514,Z4537,Z514,Z514⟩,⟨Z1418,Z5403,Z1418,Z1418⟩,⟨Z2291,(R Z6558 u94 94),Z2291,Z2291⟩,⟨Z3539,(R (R Z7487 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨Z712,Z4706,Z712,Z712⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5680 u38 38) u45 45) u48 48) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2692,Z6798,Z2692,Z2692⟩,⟨Z3827,(R (R Z7781 u64 64) u128 128),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4186,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5036 u48 48) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2008,Z6018,Z2008,Z2008⟩,⟨(R u121 Z2934 121),Z7059,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4352 u91 91),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u96 Z1223 96),(R Z5228 u48 48),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2196,Z6318,Z2196,Z2196⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7264 u64 64) u128 128),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4577 u42 42),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1484,(R Z5463 u91 91),Z1484,Z1484⟩,⟨(R (R Z2450 u79 79) u109 109),Z6630,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3593,(R Z7578 u94 94),Z3593,Z3593⟩⟩,⟨⟨Z731,(R Z4916 u79 79),Z731,Z731⟩,⟨Z1763,(R (R Z5726 u45 45) u109 109),Z1763,Z1763⟩,⟨(R u117 Z2748 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3874,(R (R (R Z7852 u64 64) u116 116) u128 128),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4220,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1114,(R Z5073 u91 91),Z1114,Z1114⟩,⟨Z2040,Z6106,Z2040,Z2040⟩,⟨(R u62 (R u57 Z2951 57) 62),(R (R Z7106 u64 64) u128 128),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u68 Z371 68),Z4404,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1300,(R (R (R Z5285 u45 45) u48 48) u109 109),Z1300,Z1300⟩,⟨Z2233,(R (R Z6398 u64 64) u128 128),Z2233,Z2233⟩,⟨Z3355,Z7323,Z3355,Z3355⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4622 u45 45) u48 48) u109 109),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u62 (R u14 Z1519 14) 62),(R (R Z5525 u38 38) u48 48),(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6708 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3690,(R Z7643 u94 94),Z3690,Z3690⟩⟩,⟨⟨Z882,(R (R Z4940 u38 38) u79 79),Z882,Z882⟩,⟨Z1817,(R Z5774 u42 42),Z1817,Z1817⟩,⟨(R u117 Z2786 117),Z6910,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4092 u45 45) u79 79) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u91 91),(R (R Z4969 u42 42) u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1907 117),(R (R Z5824 u45 45) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2846 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4282 u45 45) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,(R Z5134 u38 38),Z1161,Z1161⟩,⟨Z2079,Z6206,Z2079,Z2079⟩,⟨(R u57 Z3015 57),(R (R Z7171 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z469,(R Z4501 u38 38),Z469,Z469⟩,⟨Z1347,(R (R Z5332 u45 45) u109 109),Z1347,Z1347⟩,⟨Z2275,(R (R Z6492 u64 64) u128 128),Z2275,Z2275⟩,⟨Z3471,(R (R (R Z7397 u64 64) u116 116) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z4678,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u96 Z1640 96),(R Z5571 u48 48),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2661 u116 116),Z6764,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3783,(R (R Z7726 u64 64) u128 128),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4134,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),(R (R (R (R Z5013 u42 42) u45 45) u79 79) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1976 u110 110),Z5958,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2909 u128 128),(R (R Z7030 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4316 u91 91),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1207 u32 32),(R Z5211 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2178,Z6274,Z2178,Z2178⟩,⟨(R (R Z3100 u116 116) u128 128),Z7220,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4543,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1432 96),Z5408,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2401,Z6574,Z2401,Z2401⟩,⟨Z3563,Z7494,Z3563,Z3563⟩⟩,⟨⟨Z716,Z4725,Z716,Z716⟩,⟨Z1712,(R Z5693 u38 38),Z1712,Z1712⟩,⟨(R u53 Z2735 53),Z6810,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3833,(R (R (R Z7796 u64 64) u116 116) u128 128),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4194 u91 91),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R Z5042 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2012,Z6038,Z2012,Z2012⟩,⟨(R u121 Z2938 121),Z7069,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4366 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1231,Z5234,Z1231,Z1231⟩,⟨Z2214,Z6340,Z2214,Z2214⟩,⟨(R Z3258 u128 128),Z7280,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4589 u45 45) u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1496 u94 94),(R (R (R (R Z5481 u45 45) u48 48) u91 91) u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2487,(R (R Z6650 u64 64) u128 128),Z2487,Z2487⟩,⟨Z3620,(R Z7588 u94 94),Z3620,Z3620⟩⟩,⟨⟨(R u96 Z804 96),(R Z4923 u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1787,(R (R Z5731 u45 45) u109 109),Z1787,Z1787⟩,⟨(R u117 Z2752 117),Z6885,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4234,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1123 u94 94),(R (R Z5080 u45 45) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2059,Z6122,Z2059,Z2059⟩,⟨(R u121 Z2975 121),Z7119,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4418,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1312,(R (R Z5291 u45 45) u109 109),Z1312,Z1312⟩,⟨Z2237,(R Z6410 u94 94),Z2237,Z2237⟩,⟨Z3382,Z7334,Z3382,Z3382⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4629 u45 45) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1565,(R (R (R Z5543 u42 42) u45 45) u109 109),Z1565,Z1565⟩,⟨Z2581,Z6718,Z2581,Z2581⟩,⟨Z3719,(R (R Z7672 u64 64) u128 128),Z3719,Z3719⟩⟩,⟨⟨Z903,(R (R Z4945 u48 48) u79 79),Z903,Z903⟩,⟨(R u4 Z1827 4),(R Z5779 u42 42),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2808 53),Z6919,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4104 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),(R Z4975 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1951,(R (R Z5832 u45 45) u109 109),Z1951,Z1951⟩,⟨Z2859,Z6989,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z214 65),Z4292,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1169,(R (R Z5168 u45 45) u109 109),Z1169,Z1169⟩,⟨Z2083,(R Z6226 u116 116),Z2083,Z2083⟩,⟨(R u121 Z3036 121),Z7179,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4510 u38 38),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1364,Z5339,Z1364,Z1364⟩,⟨Z2280,Z6506,Z2280,Z2280⟩,⟨Z3503,(R (R Z7443 u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z4683,(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R (R Z5655 u38 38) u45 45) u109 109),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2668,(R Z6777 u116 116),Z2668,Z2668⟩,⟨Z3789,(R (R Z7739 u94 94) u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4156,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1018 u116 116),(R Z5024 u79 79),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1986,Z5974,Z1986,Z1986⟩,⟨(R u57 Z2918 57),Z7040,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z303,(R (R Z4330 u42 42) u91 91),Z303,Z303⟩,⟨Z1211,(R Z5217 u91 91),Z1211,Z1211⟩,⟨(R Z2185 u110 110),(R (R Z6290 u64 64) u128 128),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3104 u116 116) u128 128),(R Z7238 u94 94),(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z4558 u42 42) u45 45) u109 109),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1438 96),Z5414,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2421,Z6592,Z2421,Z2421⟩,⟨Z3574,(R (R Z7521 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z720,(R Z4904 u79 79),Z720,Z720⟩,⟨Z1743,(R Z5698 u38 38),Z1743,Z1743⟩,⟨(R u117 Z2739 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3854,(R (R Z7822 u64 64) u128 128),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4206 u38 38),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1088,(R Z5048 u79 79),Z1088,Z1088⟩,⟨Z2023,(R Z6062 u94 94),Z2023,Z2023⟩,⟨(R u121 Z2942 121),Z7077,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4382 u42 42),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),(R Z5252 u38 38),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,Z6350,Z2220,Z2220⟩,⟨Z3263,(R (R (R Z7292 u64 64) u116 116) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u68 Z586 68),(R Z4596 u48 48),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1505,(R (R Z5493 u48 48) u91 91),Z1505,Z1505⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6666 u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3641,Z7599,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4930 u48 48) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,(R Z5757 u42 42),Z1797,Z1797⟩,⟨(R u53 Z2757 53),Z6898,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4240,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1127 u94 94),(R (R Z5092 u42 42) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2064,Z6146,Z2064,Z2064⟩,⟨(R u121 Z2982 121),(R Z7128 u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4472 u38 38),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,Z5300,Z1322,Z1322⟩,⟨Z2241,Z6426,Z2241,Z2241⟩,⟨Z3390,(R (R Z7352 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4638 u45 45) u109 109),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1569,(R Z5548 u42 42),Z1569,Z1569⟩,⟨(R Z2608 u116 116),Z6733,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3727,(R (R (R Z7687 u64 64) u116 116) u128 128),Z3727,Z3727⟩⟩,⟨⟨Z913,(R Z4951 u79 79),Z913,Z913⟩,⟨(R u4 Z1834 4),(R Z5785 u42 42),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2818 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4058 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28347 ok28347)
