import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s24218 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543461932) (lf 90117) (lf 90117)) (node (lf 62125695672337) (lf 1022420481854636088) (lf 62125695672337) (lf 62125695672337)) (node (lf 12765696389844770185298) (lf 1153022669743390742) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3162391)) (node (node (lf 1171471) (lf 12214550582) (lf 1171471) (lf 1171471)) (node (lf 12416630936) (lf 738667307118886924) (lf 12416630936) (lf 12416630936)) (node (lf 909355) (lf 17180622880) (lf 909355) (lf 909355)) (lf 3490133)) (node (node (lf 1548429) (lf 14362116182) (lf 1548429) (lf 1548429)) (node (lf 5436416069) (lf 127552878542862) (lf 5436416069) (lf 5436416069)) (node (lf 9445818464107209818288) (lf 1153030368069730352) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3506559)) (node (node (lf 11879653541) (lf 127558583681036) (lf 11879653541) (lf 11879653541)) (node (lf 5839167571) (lf 747678908178284564) (lf 5839167571) (lf 5839167571)) (node (lf 1007707) (lf 127556502913092) (lf 1007707) (lf 1007707)) (lf 15436128358))) (node (node (node (lf 172037) (lf 116559910174766) (lf 172037) (lf 172037)) (node (lf 3959857203) (lf 936852083230507068) (lf 3959857203) (lf 3959857203)) (node (lf 1827031) (lf 828752495148040224) (lf 1827031) (lf 1827031)) (lf 3227943)) (node (node (lf 5436219409) (lf 639034) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 6789194529629104635916) (lf 1564735) (lf 1564735)) (node (lf 9224444023323630321834) (lf 1153024869706203172) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3514795)) (node (node (lf 158331889188880) (lf 17046683748) (lf 158331889188880) (lf 158331889188880)) (node (lf 6107553867) (lf 828740402936217614) (lf 6107553867) (lf 6107553867)) (node (lf 2007267) (lf 1044938479991488568) (lf 2007267) (lf 2007267)) (lf 8925954100)) (node (node (lf 1417261) (lf 846758100450377748) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632900) (lf 7674692292762348781588) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089087) (lf 140753059315792) (lf 2089087) (lf 2089087)) (lf 112156226453511))) (node (node (node (lf 204817) (lf 1135002771931463726) (lf 204817) (lf 204817)) (node (lf 34638441930791) (lf 140752723673156) (lf 34638441930791) (lf 34638441930791)) (node (lf 811043) (lf 891809487940616224) (lf 811043) (lf 811043)) (lf 3309881)) (node (node (lf 83418980840614172431630340) (lf 8053801018) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8338874188302428700867) (lf 1044942875085275148) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16980484269) (lf 6936804525309719674918) (lf 16980484269) (lf 16980484269)) (lf 3285391)) (node (node (lf 774711505958748292) (lf 9372026965513663807564) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 114912724033677) (lf 1044949472289357838) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121131093) (lf 140749837140024) (lf 8121131093) (lf 8121131093)) (lf 963870384875814966)) (node (node (lf 103915728511117) (lf 124806381305888) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106587159) (lf 140747421220884) (lf 48934106587159) (lf 48934106587159)) (lf 9408965512754617893054) (lf 117656670388310))) (node (node (node (lf 1646737) (lf 16107044916) (lf 1646737) (lf 1646737)) (node (lf 7010591510958326464662) (lf 7674485122781442850828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8781695141208057757862) (lf 140750105313312) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3211591)) (node (node (lf 5972893719) (lf 14362001486) (lf 5972893719) (lf 5972893719)) (node (lf 56630687948871) (lf 6051207674188580175886) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114718439) (lf 7674674293757002055728) (lf 17114718439) (lf 17114718439)) (lf 3449251)) (node (node (lf 6715398561535624495238) (lf 139646433263706) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644899552838074382) (lf 747678904554356756) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523800663) (lf 140750105575484) (lf 8523800663) (lf 8523800663)) (lf 1105998)) (node (node (lf 34637770743823) (lf 127558583877668) (lf 34637770743823) (lf 34637770743823)) (node (lf 9076798002144061472918) (lf 7674584207470803320854) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195149) (lf 126452763656294)))) (node (node (node (node (lf 548871) (lf 11543707692) (lf 548871) (lf 548871)) (node (lf 11216124826914660876304) (lf 1022431476971077688) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 51133398294605) (lf 7674701301061115166742) (lf 51133398294605) (lf 51133398294605)) (lf 3293463)) (node (node (lf 11745239183) (lf 12214796342) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558541550665770) (lf 855760899175350284) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 109412288176133264657432618) (lf 6789194542823244169252) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3227993)) (node (node (lf 1564823) (lf 138552827412566) (lf 1564823) (lf 1564823)) (node (lf 14027399367) (lf 1044925283033186318) (lf 14027399367) (lf 14027399367)) (node (lf 958563) (lf 1153035865627951152) (lf 958563) (lf 958563)) (lf 11543814188)) (node (node (lf 15637815465) (lf 1022413881966198798) (lf 15637815465) (lf 15637815465)) (node (lf 14430150867) (lf 7231916391796985692180) (lf 14430150867) (lf 14430150867)) (node (lf 2072701) (lf 1044949476047454278) (lf 2072701) (lf 2072701)) (lf 1089656))) (node (node (node (lf 1220741) (lf 126455514972206) (lf 1220741) (lf 1220741)) (node (lf 12215279778) (lf 127555966099516) (lf 12215279778) (lf 12215279778)) (node (lf 17248805081) (lf 127554354970656) (lf 17248805081) (lf 17248805081)) (lf 3457325)) (node (node (lf 11879456909) (lf 819258) (lf 11879456909) (lf 11879456909)) (node (lf 69823216672815) (lf 792710506405560332) (lf 69823216672815) (lf 69823216672815)) (node (lf 7584194637) (lf 8191237164420267802660) (lf 7584194637) (lf 7584194637)) (lf 3457381)) (node (node (lf 11476967587) (lf 139653412798566) (lf 11476967587) (lf 11476967587)) (node (lf 51132458688525) (lf 846754801445732366) (lf 51132458688525) (lf 51132458688525)) (node (lf 2023651) (lf 8191210153817619808312) (lf 2023651) (lf 2023651)) (lf 1105972)) (node (node (lf 26941055082509) (lf 1022431474555158548) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112149942421) (lf 1153024868632461332) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902398014) (lf 140753059430494) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 117656804573262))) (node (node (node (lf 598057) (lf 1135007169977434164) (lf 598057) (lf 598057)) (node (lf 93696104730989123407855638) (lf 124808529150032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 13134604257418382426180) (lf 140749299908640) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3473723)) (node (node (lf 1237015) (lf 138546787582010) (lf 1237015) (lf 1237015)) (node (lf 55531042086981) (lf 140746884349964) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523751535) (lf 7010609516003201613862) (lf 8523751535) (lf 8523751535)) (lf 3457393)) (node (node (lf 1368103) (lf 126450683035726) (lf 1368103) (lf 1368103)) (node (lf 936861435992506508) (lf 140747018567694) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389566517) (lf 1153025970828460092) (lf 8389566517) (lf 8389566517)) (lf 1135007170716205110)) (node (node (lf 130303739076749) (lf 124808529051680) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 828744798566613014) (lf 52232641372183) (lf 52232641372183)) (lf 17249050865) (lf 117656670634070))) (node (node (node (lf 7379454317793767374980) (lf 112155421147188) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 9076653869361651826838) (lf 666609712812425228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132506789404841) (lf 999903577189629984) (lf 132506789404841) (lf 132506789404841)) (lf 3375437)) (node (node (lf 3825475609) (lf 16107044942) (lf 3825475609) (lf 3825475609)) (node (lf 98531217821735768159698950) (lf 7674521152677973508110) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657386792662171728) (lf 7231970450385677025328) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3375485)) (node (node (lf 8486322024707295297670) (lf 138001326563388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843434513) (lf 882786895388737556) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 1044949475510583358) (lf 7986667575) (lf 7986667575)) (lf 14228185172)) (node (node (lf 105015240155303) (lf 1022425978204897318) (lf 105015240155303) (lf 105015240155303)) (node (lf 66526426882073) (lf 7305658333195195957270) (lf 66526426882073) (lf 66526426882073)) (lf 3162383) (lf 138547391594616)))) (node (node (node (node (lf 286739) (lf 11677368366) (lf 286739) (lf 286739)) (node (lf 132503030833297) (lf 999900278990553144) (lf 132503030833297) (lf 132503030833297)) (node (lf 1567320846287667276) (lf 1153030366324899862) (lf 1567320846287667276) (lf 1567320846287667276)) (lf 3277089)) (node (node (lf 2214731791) (lf 100063611830326) (lf 2214731791) (lf 2214731791)) (node (lf 11585104751532957909034) (lf 140746883858444) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1941707) (lf 1044931881579446308) (lf 1941707) (lf 1941707)) (lf 3391835)) (node (node (lf 1827007) (lf 16107044954) (lf 1827007) (lf 1827007)) (node (lf 14564270277) (lf 1153012773601722382) (lf 14564270277) (lf 14564270277)) (node (lf 974947) (lf 140753059053616) (lf 974947) (lf 974947)) (lf 1035922481355735084)) (node (node (lf 3154485291) (lf 1022431474152505358) (lf 3154485291) (lf 3154485291)) (node (lf 51133264076883) (lf 8191147083631627206676) (lf 51133264076883) (lf 51133264076883)) (node (lf 14020088513050675216444) (lf 1044957172628963398) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 16912539772))) (node (node (node (lf 122887) (lf 139649654702126) (lf 122887) (lf 122887)) (node (lf 31339638464533) (lf 1022424880303865918) (lf 31339638464533) (lf 31339638464533)) (node (lf 14899937488) (lf 891803990382395424) (lf 14899937488) (lf 14899937488)) (lf 3309873)) (node (node (lf 1543675923) (lf 16912449594) (lf 1543675923) (lf 1543675923)) (node (lf 17114325167) (lf 7010591487311040937996) (lf 17114325167) (lf 17114325167)) (node (lf 7315693613) (lf 936838888621211684) (lf 7315693613) (lf 7315693613)) (lf 3424615)) (node (node (lf 12013887651) (lf 16912449656) (lf 12013887651) (lf 12013887651)) (node (lf 51132727140365) (lf 7674728318260832927758) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056371) (lf 1153029269094957112) (lf 2056371) (lf 2056371)) (lf 126452763508788)) (node (node (lf 97318390292645) (lf 1022407285433204758) (lf 97318390292645) (lf 97318390292645)) (node (lf 134704470204565) (lf 8191237155624174780436) (lf 134704470204565) (lf 134704470204565)) (lf 141304358953151) (lf 8926462030))) (node (node (node (lf 1384583) (lf 6040272948) (lf 1384583) (lf 1384583)) (node (lf 105015777091751) (lf 15571116124) (lf 105015777091751) (lf 105015777091751)) (node (lf 13208400242012121219142) (lf 936849882931986464) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3547567)) (node (node (lf 12282175639) (lf 117661435084876) (lf 12282175639) (lf 12282175639)) (node (lf 117111747289283) (lf 6493920524759159963662) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449927759) (lf 1153025969352065062) (lf 7449927759) (lf 7449927759)) (lf 3424627)) (node (node (lf 88859811120682653817520134) (lf 1144046255204073550) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523139655) (lf 675621310113693716) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980549845) (lf 1153029269363392572) (lf 16980549845) (lf 16980549845)) (lf 8926117946)) (node (node (lf 8707709976289488486540) (lf 124809468690464) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122610110881991) (lf 936831191234117654) (lf 122610110881991) (lf 122610110881991)) (lf 3383707) (lf 8926462042))) (node (node (node (lf 9887797105876965343236) (lf 1144031961552699444) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 66524279136309) (lf 7231790286609372577804) (lf 66524279136309) (lf 66524279136309)) (node (lf 1080992019110232232) (lf 127556636950560) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3457359)) (node (node (lf 12416393367) (lf 14227816532) (lf 12416393367) (lf 12416393367)) (node (lf 1035937878814244998) (lf 1153003977508569102) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507192074449) (lf 1153024870511509552) (lf 132507192074449) (lf 132507192074449)) (lf 3473789)) (node (node (lf 3825541159) (lf 124803965255692) (lf 3825541159) (lf 3825541159)) (node (lf 12396716465226405969936) (lf 140747420729364) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16577781975) (lf 7674737355146901635140) (lf 16577781975) (lf 16577781975)) (lf 14362402902)) (node (node (lf 131403519221903) (lf 1022424879364341808) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564384981) (lf 1044931880639922198) (lf 14564384981) (lf 14564384981)) (lf 3293455) (lf 11543150636)))) (node (node (node (node (lf 1597575) (lf 100067235512366) (lf 1597575) (lf 1597575)) (node (lf 1080961229026295952) (lf 855787289937690684) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 69825364451407) (lf 1153035863883120662) (lf 69825364451407) (lf 69825364451407)) (lf 3309861)) (node (node (lf 3288473613) (lf 100063611928630) (lf 3288473613) (lf 3288473613)) (node (lf 68723570860077) (lf 8191093036038052151308) (lf 68723570860077) (lf 68723570860077)) (node (lf 1958059) (lf 1044936279626022948) (lf 1958059) (lf 1958059)) (lf 3539291)) (node (node (lf 158331889188880) (lf 15435874404) (lf 158331889188880) (lf 158331889188880)) (node (lf 15638143177) (lf 6936804512115580141582) (lf 15638143177) (lf 15638143177)) (node (lf 811059) (lf 7674692312553558081592) (lf 811059) (lf 811059)) (lf 11677319175)) (node (node (lf 11745468587) (lf 1022407285298987028) (lf 11745468587) (lf 11745468587)) (node (lf 51133264076869) (lf 7674674278363839266836) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153060609606975724) (lf 999913472794525776) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 112159246368844))) (node (node (node (lf 1171591) (lf 1135002771931119662) (lf 1171591) (lf 1171591)) (node (lf 93091568025196665124454420) (lf 1022435875822960708) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1859683) (lf 140748628738080) (lf 1859683) (lf 1859683)) (lf 3424567)) (node (node (lf 5570224147) (lf 138546787237946) (lf 5570224147) (lf 5570224147)) (node (lf 13356277955) (lf 1044936278015410188) (lf 13356277955) (lf 13356277955)) (node (lf 16980517101) (lf 127554355429412) (lf 16980517101) (lf 16980517101)) (lf 3441003)) (node (node (lf 55528894341157) (lf 954875279242330188) (lf 55528894341157) (lf 55528894341157)) (node (lf 100344827939109294114947084) (lf 891790797719519246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224480056518695862450) (lf 8191291218610912624696) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 12214902838)) (node (node (lf 95119232770189) (lf 1022425977131155478) (lf 95119232770189) (lf 95119232770189)) (node (lf 9002984002601856041108) (lf 1153030366190682132) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9445881521099734106334) (lf 116557158842452))) (node (node (node (lf 1384581) (lf 14362001460) (lf 1384581) (lf 1384581)) (node (lf 135802102669463) (lf 639588115048153100) (lf 135802102669463) (lf 135802102669463)) (node (lf 131407277777063) (lf 140749836845088) (lf 131407277777063) (lf 131407277777063)) (lf 3260741)) (node (node (lf 1253401) (lf 13691191372) (lf 1253401) (lf 1253401)) (node (lf 954875284410613892) (lf 666610816350584846) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449731119) (lf 1153035864956862502) (lf 7449731119) (lf 7449731119)) (lf 3252619)) (node (node (lf 127005875314855) (lf 117655798054998) (lf 127005875314855) (lf 127005875314855)) (node (lf 52232238784527) (lf 7231799298206673846292) (lf 52232238784527) (lf 52232238784527)) (node (lf 8121147495) (lf 1153035866433257532) (lf 8121147495) (lf 8121147495)) (lf 13691297868)) (node (node (lf 34637904994343) (lf 1022420480512458788) (lf 34637904994343) (lf 34637904994343)) (node (lf 9076798002144061571270) (lf 140747554947094) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260681) (lf 138547391594596))) (node (node (node (lf 11611021453) (lf 112162400469046) (lf 11611021453) (lf 11611021453)) (node (lf 11511025036863824265240) (lf 6051207673089068548108) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 893003) (lf 127557308121120) (lf 893003) (lf 893003)) (lf 3260753)) (node (node (lf 14564139161) (lf 14228062292) (lf 14564139161) (lf 14564139161)) (node (lf 1646665) (lf 846754799298019342) (lf 1646665) (lf 1646665)) (node (lf 141303419117745) (lf 1044942877501194288) (lf 141303419117745) (lf 141303419117745)) (lf 3383707)) (node (node (lf 11342766245) (lf 846753702403866636) (lf 11342766245) (lf 11342766245)) (node (lf 16174948553) (lf 738671708923527188) (lf 16174948553) (lf 16174948553)) (node (lf 1693419988264583224) (lf 8191291225207982391364) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 1089636)) (node (node (lf 8781505959233624260750) (lf 124806381666352) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 977398781112287384) (lf 7674674279463350894614) (lf 977398781112287384) (lf 977398781112287384)) (lf 3227925) (lf 112161729380396))))) (node (node (node (node (node (lf 155653) (lf 11543543852) (lf 155653) (lf 155653)) (node (lf 11215841098488869093392) (lf 882806688678707256) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12765696389844770185290) (lf 7010609507207108591638) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3211543)) (node (node (lf 9961448974183116652550) (lf 12214632502) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101717040758936) (lf 747674506507845644) (lf 101717040758936) (lf 101717040758936)) (node (lf 811083) (lf 127558247759904) (lf 811083) (lf 811083)) (lf 3424599)) (node (node (lf 12684796045) (lf 126458199326806) (lf 12684796045) (lf 12684796045)) (node (lf 5973286981) (lf 140747018076174) (lf 5973286981) (lf 5973286981)) (node (lf 9445818464106941382832) (lf 936845485690978352) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3539327)) (node (node (lf 12416524453) (lf 1022398488803180558) (lf 12416524453) (lf 12416524453)) (node (lf 6107603027) (lf 1044926382947483668) (lf 6107603027) (lf 6107603027)) (node (lf 1007675) (lf 140750642446404) (lf 1007675) (lf 1007675)) (lf 15436144742))) (node (node (node (lf 303109) (lf 117659421818926) (lf 303109) (lf 303109)) (node (lf 3959873587) (lf 972880880249536572) (lf 3959873587) (lf 3959873587)) (node (lf 2089183) (lf 846766893925957664) (lf 2089183) (lf 2089183)) (lf 3260711)) (node (node (lf 9731956877) (lf 14227767354) (lf 9731956877) (lf 9731956877)) (node (lf 34638576148527) (lf 6936768482219049484300) (lf 34638576148527) (lf 34638576148527)) (node (lf 1941613) (lf 1044939578160955428) (lf 1941613) (lf 1941613)) (lf 3375461)) (node (node (lf 158331889188880) (lf 131956831289446) (lf 158331889188880) (lf 158331889188880)) (node (lf 13758980291) (lf 8191183109130111352846) (lf 13758980291) (lf 13758980291)) (node (lf 2007251) (lf 1153024871048380472) (lf 2007251) (lf 2007251)) (lf 425989)) (node (node (lf 26941055131685) (lf 1022420479438716948) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726246480931749908) (lf 7969840197942238478356) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826975227999) (lf 140751984623704) (lf 69826975227999) (lf 69826975227999)) (lf 112159112331340))) (node (node (node (lf 598033) (lf 12214255668) (lf 598033) (lf 598033)) (node (lf 34638441930775) (lf 127556637188166) (lf 34638441930775) (lf 34638441930775)) (node (lf 1892579) (lf 936845484885409824) (lf 1892579) (lf 1892579)) (lf 3359035)) (node (node (lf 10182981059645284720644) (lf 138546787336250) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1613893) (lf 1153029266142167052) (lf 1613893) (lf 1613893)) (node (lf 15906480301) (lf 7674674288259443916838) (lf 15906480301) (lf 15906480301)) (lf 3375473)) (node (node (lf 92370051022980) (lf 1135019264605880396) (lf 92370051022980) (lf 92370051022980)) (node (lf 130306155323533) (lf 1153035863346249742) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121131061) (lf 1044957171689439288) (lf 8121131061) (lf 8121131061)) (lf 100064484425782)) (node (node (lf 130304812916909) (lf 103360737280032) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232775721031) (lf 140753058824212) (lf 52232775721031) (lf 52232775721031)) (lf 141304359002353) (lf 117656670470230))) (node (node (node (lf 1384601) (lf 983092) (lf 1384601) (lf 1384601)) (node (lf 9076653869361651925158) (lf 8190993956846249820172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076843046387410583718) (lf 882809985133166624) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227975)) (node (node (lf 2214797333) (lf 737358) (lf 2214797333) (lf 2214797333)) (node (lf 98530627489893313900199942) (lf 6124994650483552600078) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911023) (lf 828759094633889840) (lf 16040911023) (lf 16040911023)) (lf 3473785)) (node (node (lf 8486285992611741450374) (lf 126451891093594) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712209) (lf 792714901499150356) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 1153043563014766652) (lf 8523800631) (lf 8523800631)) (lf 14227767301)) (node (node (lf 34637770711055) (lf 140752723410980) (lf 34637770711055) (lf 34637770711055)) (node (lf 9076798001593970114710) (lf 738672808435154966) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244301) (lf 1135033558861054054)))) (node (node (node (node (lf 155659) (lf 138550008840236) (lf 155659) (lf 155659)) (node (lf 97318524526761) (lf 101161714286648) (lf 97318524526761) (lf 97318524526761)) (node (lf 68725718605909) (lf 1153025968278323222) (lf 68725718605909) (lf 68725718605909)) (lf 3178785)) (node (node (lf 95667176464518) (lf 138550679928886) (lf 95667176464518) (lf 95667176464518)) (node (lf 11585104751533025091634) (lf 882782497342226444) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1958125) (lf 6936768495413189017636) (lf 1958125) (lf 1958125)) (lf 3277145)) (node (node (lf 1826967) (lf 139652339056726) (lf 1826967) (lf 1826967)) (node (lf 14564270279) (lf 1153011674090078222) (lf 14564270279) (lf 14564270279)) (node (lf 958547) (lf 1153040263674527792) (lf 958547) (lf 958547)) (lf 11543085063)) (node (node (lf 15637881001) (lf 846754801915494414) (lf 15637881001) (lf 15637881001)) (node (lf 14295916739) (lf 7305703368091958116372) (lf 14295916739) (lf 14295916739)) (node (lf 68726792364093) (lf 1153035867104346182) (lf 68726792364093) (lf 68726792364093)) (lf 1106040))) (node (node (node (lf 1351813) (lf 131953073193006) (lf 1351813) (lf 1351813)) (node (lf 31339638579237) (lf 140750105632828) (lf 31339638579237) (lf 31339638579237)) (node (lf 17248805073) (lf 792724797103849504) (lf 17248805073) (lf 17248805073)) (lf 3522861)) (node (node (lf 14026940557) (lf 15435874362) (lf 14026940557) (lf 14026940557)) (node (lf 12819292335) (lf 1044931879968833548) (lf 12819292335) (lf 12819292335)) (node (lf 7584194605) (lf 1044942876695887908) (lf 7584194605) (lf 7584194605)) (lf 3506533)) (node (node (lf 12013838499) (lf 16107110512) (lf 12013838499) (lf 12013838499)) (node (lf 51132727140421) (lf 1153024868229808142) (lf 51132727140421) (lf 51132727140421)) (node (lf 2023635) (lf 1044939579503132728) (lf 2023635) (lf 2023635)) (lf 9060335668)) (node (node (lf 33538393350157) (lf 127558583746580) (lf 33538393350157) (lf 33538393350157)) (node (lf 134704738771141) (lf 1044939577087213588) (lf 134704738771141) (lf 134704738771141)) (lf 14093884496544365527102) (lf 8926216270))) (node (node (node (lf 79791760605869320014184452) (lf 475188) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 93696104730988573316399126) (lf 127558584238160) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 13134604257418382426148) (lf 846777889042399264) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3506491)) (node (node (lf 10256632912558071889926) (lf 139646433427514) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 97926090784102505085681668) (lf 1153043559793541132) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584211023) (lf 846767995585265702) (lf 7584211023) (lf 7584211023)) (lf 3482023)) (node (node (lf 56628540203047) (lf 131948912263246) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062963875027697804) (lf 1044957168870866958) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7852564565) (lf 7969876248729490063420) (lf 7852564565) (lf 7852564565)) (lf 1089594)) (node (node (lf 6936768500368374268044) (lf 124809065988128) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 103367511432038939215151174) (lf 846759197344530454) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304291885296) (lf 1135024762902249558))) (node (node (node (lf 1006739467) (lf 1035940071326974004) (lf 1006739467) (lf 1006739467)) (node (lf 9076653868811560468630) (lf 6051198665889813790732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 131957033582792) (lf 936856480001851424) (lf 131957033582792) (lf 131957033582792)) (lf 3457357)) (node (node (lf 5972959257) (lf 983118) (lf 5972959257) (lf 5972959257)) (node (lf 127008023060679) (lf 7969669057857863204878) (lf 127008023060679) (lf 127008023060679)) (node (lf 1657386792662171696) (lf 7674692308155511570480) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3391869)) (node (node (lf 1384489) (lf 124807724097604) (lf 1384489) (lf 1384489)) (node (lf 62127843418185) (lf 936830091722489876) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114783975) (lf 1153035866567475262) (lf 17114783975) (lf 17114783975)) (lf 14362001413)) (node (node (lf 97318524477583) (lf 124805710577702) (lf 97318524477583) (lf 97318524477583)) (node (lf 66526426865737) (lf 7674593214670058078230) (lf 66526426865737) (lf 66526426865737)) (lf 3211535) (lf 138547525812344)))) (node (node (node (node (lf 1335429) (lf 963865983540690990) (lf 1335429) (lf 1335429)) (node (lf 797232803100295312) (lf 127558584041528) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1826911) (lf 7969930271034297679894) (lf 1826911) (lf 1826911)) (lf 3326241)) (node (node (lf 3288473615) (lf 8486466144289054965814) (lf 3288473615) (lf 3288473615)) (node (lf 1548349) (lf 7231862344203410636812) (lf 1548349) (lf 1548349)) (node (lf 1941675) (lf 1153018272636338212) (lf 1941675) (lf 1941675)) (lf 3440987)) (node (node (lf 12819030159) (lf 983130) (lf 12819030159) (lf 12819030159)) (node (lf 15638012101) (lf 7674638246268285353998) (lf 15638012101) (lf 15638012101)) (node (lf 974931) (lf 7010609525898806263864) (lf 974931) (lf 974931)) (lf 94566926450732)) (node (node (lf 3959791659) (lf 127558583697422) (lf 3959791659) (lf 3959791659)) (node (lf 48933972369477) (lf 1044931880505704468) (lf 48933972369477) (lf 48933972369477)) (node (lf 14020088513050138345532) (lf 1153043563685855302) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 17046741118))) (node (node (node (lf 188423) (lf 963865983540903982) (lf 188423) (lf 188423)) (node (lf 33538661720085) (lf 972881979761164350) (lf 33538661720085) (lf 33538661720085)) (node (lf 17181688024) (lf 936839987327189024) (lf 17181688024) (lf 17181688024)) (lf 3375413)) (node (node (lf 3422724115) (lf 17046683706) (lf 3422724115) (lf 3422724115)) (node (lf 139650796011694) (lf 7231952416195958210572) (lf 139650796011694) (lf 139650796011694)) (node (lf 8389501005) (lf 1044949473765752868) (lf 8389501005) (lf 8389501005)) (lf 3457383)) (node (node (lf 8338730055520019054755) (lf 17046683768) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132458639373) (lf 8191237152325639897102) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859795) (lf 7674737348549831868472) (lf 1859795) (lf 1859795)) (lf 8926462004)) (node (node (lf 103915728511147) (lf 846759199962005526) (lf 103915728511147) (lf 103915728511147)) (node (lf 1098997070630109380) (lf 1044942875622146068) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 141304358887647) (lf 138547525812302))) (node (node (node (lf 1646727) (lf 13690830900) (lf 1646727) (lf 1646727)) (node (lf 105015777091735) (lf 17180680284) (lf 105015777091735) (lf 105015777091735)) (node (lf 13208400242012121219110) (lf 101161244229664) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3178821)) (node (node (lf 14429659287) (lf 13690945612) (lf 14429659287) (lf 14429659287)) (node (lf 7822338331541218279556) (lf 6789068429939049660430) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927727) (lf 8191246172719034187814) (lf 7449927727) (lf 7449927727)) (lf 3473779)) (node (node (lf 88859811120685952419553286) (lf 116556286427220) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535523139599) (lf 6493929535256949604372) (lf 44535523139599) (lf 44535523139599)) (node (lf 16913440980) (lf 1044943977818144828) (lf 16913440980) (lf 16913440980)) (lf 117656670355514)) (node (node (lf 8707709974640019669132) (lf 15571116064) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610110881943) (lf 82469546360854) (lf 122610110881943) (lf 122610110881943)) (lf 3178761) (lf 139646903238746))) (node (node (node (lf 81000834017446539126980612) (lf 8053882932) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 66524279136297) (lf 7674512144379207122956) (lf 66524279136297) (lf 66524279136297)) (node (lf 131957033337000) (lf 140750776483872) (lf 131957033337000) (lf 131957033337000)) (lf 3490127)) (node (node (lf 14563877015) (lf 14227898452) (lf 14563877015) (lf 14563877015)) (node (lf 8486466154191170060422) (lf 738668406630514702) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141303419314385) (lf 1153025970023153712) (lf 141303419314385) (lf 141303419314385)) (lf 3506557)) (node (node (lf 3288670245) (lf 1022407284762116108) (lf 3288670245) (lf 3288670245)) (node (lf 132505178579145) (lf 6493992585651732906004) (lf 132505178579145) (lf 132505178579145)) (node (lf 16577781943) (lf 8191246189211708604484) (lf 16577781943) (lf 16577781943)) (lf 1089626)) (node (node (lf 8781505959783715651750) (lf 891809489886953520) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564384921) (lf 1153018271696814102) (lf 14564384921) (lf 14564384921)) (lf 3326223) (lf 918828887084269612)))) (node (node (node (node (lf 1597603) (lf 11677417518) (lf 1597603) (lf 1597603)) (node (lf 1080961228892078224) (lf 882808887701962812) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 69825364418639) (lf 127553415905302) (lf 69825364418639) (lf 69825364418639)) (lf 3326245)) (node (node (lf 5435957261) (lf 1144014369366769718) (lf 5435957261) (lf 5435957261)) (node (lf 68723570810925) (lf 1044925282898968588) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859787) (lf 7674692301558441803812) (lf 1859787) (lf 1859787)) (lf 3342685)) (node (node (lf 158331889188880) (lf 16107044964) (lf 158331889188880) (lf 158331889188880)) (node (lf 1663051) (lf 7010591488410552565774) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 7969840217733447778360) (lf 679987) (lf 679987)) (lf 11678048302)) (node (node (lf 11611234467) (lf 1022408384810631188) (lf 11611234467) (lf 11611234467)) (node (lf 51133264076821) (lf 828743701471100948) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153060609606975676) (lf 140751447752784) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 963882479369502796))) (node (node (node (lf 1237127) (lf 95665565417518) (lf 1237127) (lf 1237127)) (node (lf 1499191) (lf 124807723843652) (lf 1499191) (lf 1499191)) (node (lf 827491) (lf 828759092217905184) (lf 827491) (lf 827491)) (lf 3473719)) (node (node (lf 1220629) (lf 117655797940282) (lf 1220629) (lf 1220629)) (node (lf 13624713411) (lf 7674692288364302270476) (lf 13624713411) (lf 13624713411)) (node (lf 16175177933) (lf 140753058955300) (lf 16175177933) (lf 16175177933)) (lf 3457387)) (node (node (lf 88253503491431971867082756) (lf 1035940071327088716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912724082829) (lf 1044943974731137038) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007157) (lf 1044949475107930168) (lf 2007157) (lf 2007157)) (lf 12214919222)) (node (node (lf 103915728511141) (lf 1022431474689376278) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098995421161226388) (lf 1044949472692011028) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9445881521099734106302) (lf 116557293224020))) (node (node (node (lf 1646725) (lf 737332) (lf 1646725) (lf 1646725)) (node (lf 105015642841255) (lf 6493893502061884063756) (lf 105015642841255) (lf 105015642841255)) (node (lf 128108608413863) (lf 882808885621522464) (lf 128108608413863) (lf 128108608413863)) (lf 3293509)) (node (node (lf 1677910037) (lf 138552156323916) (lf 1677910037) (lf 1677910037)) (node (lf 954875284611965060) (lf 1044916486940033038) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16175194343) (lf 140748629180454) (lf 16175194343) (lf 16175194343)) (lf 3375481)) (node (node (lf 100617059360931) (lf 1144031961552814166) (lf 100617059360931) (lf 100617059360931)) (node (lf 43435743043599) (lf 7674521155976508391444) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147479) (lf 972880879779774524) (lf 8121147479) (lf 8121147479)) (lf 13690830855)) (node (node (lf 26941189316623) (lf 1022424878559035428) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191327264458147414166) (lf 6789140491931134230550) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293449) (lf 138547525812324))) (node (node (node (lf 13758505101) (lf 12214452278) (lf 13758505101) (lf 13758505101)) (node (lf 11511308765289616048152) (lf 6493929530858903093260) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 892971) (lf 140751447654432) (lf 892971) (lf 892971)) (lf 3342673)) (node (node (lf 972878684850667668) (lf 138552693194836) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4899528773) (lf 882783596853854222) (lf 4899528773) (lf 4899528773)) (node (lf 9445818464107210014928) (lf 1153029268558086192) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3408255)) (node (node (lf 11879653543) (lf 1022424876948422668) (lf 11879653543) (lf 11879653543)) (node (lf 16174948497) (lf 1044925283435839508) (lf 16174948497) (lf 16174948497)) (node (lf 13872496543863466033208) (lf 1044949475913236548) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 819207)) (node (node (lf 1450033) (lf 127558583975984) (lf 1450033) (lf 1450033)) (node (lf 52233044189267) (lf 828744800982728726) (lf 52233044189267) (lf 52233044189267)) (lf 3277077) (lf 11543363628))))) (node (node (node (node (node (lf 90119) (lf 126455380754476) (lf 90119) (lf 90119)) (node (lf 11216124826914795126800) (lf 1022424879901212728) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12765696388745191374922) (lf 1044938477709787158) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3227927)) (node (node (lf 9961593089371192508422) (lf 126456051843126) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101717040758936) (lf 792710503452639244) (lf 101717040758936) (lf 101717040758936)) (node (lf 811051) (lf 140752387293216) (lf 811051) (lf 811051)) (lf 3473751)) (node (node (lf 12617678988) (lf 131955757547606) (lf 12617678988) (lf 12617678988)) (node (lf 5973352521) (lf 6789140487533087719438) (lf 5973352521) (lf 5973352521)) (node (lf 9445818463007429755056) (lf 8191291214212866113584) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 100064618266629)) (node (node (lf 15637749925) (lf 1022399588314824718) (lf 15637749925) (lf 15637749925)) (node (lf 6107619411) (lf 6789194534027151147028) (lf 6107619411) (lf 6107619411)) (node (lf 2072827) (lf 140753059217476) (lf 2072827) (lf 2072827)) (lf 16107217008))) (node (node (node (lf 565253) (lf 11677679662) (lf 565253) (lf 565253)) (node (lf 3691405331) (lf 103360737542204) (lf 3691405331) (lf 3691405331)) (node (lf 17114587351) (lf 882795691481792544) (lf 17114587351) (lf 17114587351)) (lf 3309863)) (node (node (lf 11879456911) (lf 14362001466) (lf 11879456911) (lf 11879456911)) (node (lf 69823216705591) (lf 7231916387398939181068) (lf 69823216705591) (lf 69823216705591)) (node (lf 7584194661) (lf 7674728330355460833316) (lf 7584194661) (lf 7584194661)) (lf 3391845)) (node (node (lf 2617548835) (lf 15436021862) (lf 2617548835) (lf 2617548835)) (node (lf 13691871426) (lf 1044936278149627918) (lf 13691871426) (lf 13691871426)) (node (lf 2007219) (lf 7674701319752812838968) (lf 2007219) (lf 2007219)) (lf 1089588)) (node (node (lf 26941055131661) (lf 1022424877485293588) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 846758099980615700) (lf 119311307530437) (lf 119311307530437)) (node (lf 14093884496544902529118) (lf 140752387293276) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 112159112495180))) (node (node (node (lf 335897) (lf 918834384642424884) (lf 335897) (lf 335897)) (node (lf 31339772698647) (lf 127558584156230) (lf 31339772698647) (lf 31339772698647)) (node (lf 1859779) (lf 96763197653024) (lf 1859779) (lf 1859779)) (lf 3391803)) (node (node (lf 14295441557) (lf 8053882938) (lf 14295441557) (lf 14295441557)) (node (lf 55530505183301) (lf 1044949472155140108) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 828753597075750950) (lf 1957999) (lf 1957999)) (lf 3408241)) (node (node (lf 94569074278532) (lf 117654455763022) (lf 94569074278532) (lf 94569074278532)) (node (lf 130305886822541) (lf 1153040261392826382) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389566565) (lf 1153043562746331192) (lf 8389566565) (lf 8389566565)) (lf 100064618643510)) (node (node (lf 130304007577741) (lf 124807723647008) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775720983) (lf 738672804677025814) (lf 52232775720983) (lf 52232775720983)) (lf 17249067261) (lf 117656804687958))) (node (node (node (lf 1646745) (lf 16912449588) (lf 1646745) (lf 1646745)) (node (lf 9076653869361651925142) (lf 1044913188270882828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076870067985174806694) (lf 891817184522125344) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260743)) (node (node (lf 3825410069) (lf 819278) (lf 3825410069) (lf 3825410069)) (node (lf 98531217785703672605851654) (lf 6789077437138304417806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114718383) (lf 1044936280431329328) (lf 17114718383) (lf 17114718383)) (lf 3187075)) (node (node (lf 8486322021408760414342) (lf 138546787582042) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843434573) (lf 828743699054985236) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986798679) (lf 140753059151932) (lf 7986798679) (lf 7986798679)) (lf 14228168788)) (node (node (lf 91277957943850287122169894) (lf 846767996055027750) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1777753) (lf 1044925283570057238) (lf 1777753) (lf 1777753)) (lf 3260685) (lf 1135033558995271782)))) (node (node (node (node (lf 286731) (lf 139649520484396) (lf 286731) (lf 286731)) (node (lf 132503030849709) (lf 124806918537272) (lf 132503030849709) (lf 132503030849709)) (node (lf 68725718605901) (lf 7969885235038023893014) (lf 68725718605901) (lf 68725718605901)) (lf 3211553)) (node (node (lf 1187857) (lf 139650191573046) (lf 1187857) (lf 1187857)) (node (lf 11585104751533025091626) (lf 936825693675978764) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1941731) (lf 7305703376888051138596) (lf 1941731) (lf 1941731)) (lf 3342681)) (node (node (lf 1564815) (lf 819290) (lf 1564815) (lf 1564815)) (node (lf 15638012103) (lf 7305658328797149446158) (lf 15638012103) (lf 15638012103)) (node (lf 958515) (lf 140749300269104) (lf 958515) (lf 958515)) (lf 11543830572)) (node (node (lf 8560118009301034123428) (lf 1022424877082640398) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14430134467) (lf 7674638249566820237332) (lf 14430134467) (lf 14430134467)) (node (lf 14020088513050675347548) (lf 999907975236386886) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 16912523388))) (node (node (node (lf 1613957) (lf 11677925422) (lf 1613957) (lf 1613957)) (node (lf 33538930286629) (lf 140750105829436) (lf 33538930286629) (lf 33538930286629)) (node (lf 17248755921) (lf 828753594659684384) (lf 17248755921) (lf 17248755921)) (lf 3457327)) (node (node (lf 14027202705) (lf 16107044922) (lf 14027202705) (lf 14027202705)) (node (lf 140200551833775) (lf 1153018271025725452) (lf 140200551833775) (lf 140200551833775)) (node (lf 8389501029) (lf 1044943976207532068) (lf 8389501029) (lf 8389501029)) (lf 3359079)) (node (node (lf 11476983971) (lf 138554572243056) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 1153025967741452302) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 1153025970560024632) (lf 2023603) (lf 2023603)) (lf 117656670355508)) (node (node (lf 33538124849165) (lf 140752723279892) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311307415701) (lf 1153025968144105492) (lf 119311307415701) (lf 119311307415701)) (lf 115457101795695841518534718) (lf 8926298190))) (node (node (node (lf 1187975) (lf 112155286782004) (lf 1187975) (lf 1187975)) (node (lf 105015777091763) (lf 999917871176597592) (lf 105015777091763) (lf 105015777091763)) (node (lf 107598678076771388835266596) (lf 882806686598234144) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522875)) (node (node (lf 10256777027746147745798) (lf 13690847308) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 97926681079912863791333380) (lf 140753058758668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584210991) (lf 1153024869840420902) (lf 7584210991) (lf 7584210991)) (lf 3359091)) (node (node (lf 88858040197222780681601030) (lf 8053882958) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062962225558880396) (lf 1153043559927758862) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7852564533) (lf 882808887232200764) (lf 7852564533) (lf 7852564533)) (lf 475143)) (node (node (lf 8707709976289488486564) (lf 15234465824) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 103367511432038389123694614) (lf 855766396733489174) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3416479) (lf 1144031962022789206))) (node (node (node (lf 1155085) (lf 116554944118836) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 6493920523659648335884) (lf 1515577) (lf 1515577)) (node (lf 131957033582760) (lf 127556502716448) (lf 131957033582760) (lf 131957033582760)) (lf 3490125)) (node (node (lf 5973155865) (lf 16912449614) (lf 5973155865) (lf 5973155865)) (node (lf 127008023044291) (lf 675618015605342222) (lf 127008023044291) (lf 127008023044291)) (node (lf 13577312605488510795824) (lf 846773493143404592) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3416479)) (node (node (lf 2751782949) (lf 1022395190134030348) (lf 2751782949) (lf 2751782949)) (node (lf 62127843418129) (lf 999880487445200916) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114783959) (lf 1153040264614051902) (lf 17114783959) (lf 17114783959)) (lf 14362386518)) (node (node (lf 131403519221927) (lf 127558583894054) (lf 131403519221927) (lf 131403519221927)) (node (lf 12691760790363645214744) (lf 6789194535126662774806) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3244303) (lf 1144052852877934716)))) (node (node (node (node (lf 1597573) (lf 95664222928942) (lf 1597573) (lf 1597573)) (node (lf 1080961229026328744) (lf 140749837197368) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232909938767) (lf 8191291199919214952470) (lf 52232909938767) (lf 52232909938767)) (lf 3195173)) (node (node (lf 5435957263) (lf 963870383869182006) (lf 5435957263) (lf 5435957263)) (node (lf 33539064504365) (lf 7674584201973245181964) (lf 33539064504365) (lf 33539064504365)) (node (lf 1958115) (lf 7231952429390097743908) (lf 1958115) (lf 1958115)) (lf 3473755)) (node (node (lf 14966513807) (lf 16912449626) (lf 14966513807) (lf 14966513807)) (node (lf 14564335817) (lf 1044931880103051278) (lf 14564335817) (lf 14564335817)) (node (lf 974899) (lf 7231970454783723536440) (lf 974899) (lf 974899)) (lf 11677319173)) (node (node (lf 3959808043) (lf 1022399588717477908) (lf 3959808043) (lf 3959808043)) (node (lf 48933972369429) (lf 1153018271562596372) (lf 48933972369429) (lf 48933972369429)) (node (lf 114852565098911132447113276) (lf 140753059233862) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 17046757502))) (node (node (node (lf 319495) (lf 95663552053294) (lf 319495) (lf 319495)) (node (lf 93091568025198314593337380) (lf 1022425980218163268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 17181688016) (lf 91265639432224) (lf 17181688016) (lf 17181688016)) (lf 3424565)) (node (node (lf 5570207763) (lf 117653516173370) (lf 5570207763) (lf 5570207763)) (node (lf 1597507) (lf 7305739392490930634764) (lf 1597507) (lf 1597507)) (node (lf 8389500973) (lf 1153035864822644772) (lf 8389500973) (lf 8389500973)) (lf 3359083)) (node (node (lf 1351717) (lf 139654889193596) (lf 1351717) (lf 1351717)) (node (lf 59929625468941) (lf 1044942875219492878) (lf 59929625468941) (lf 59929625468941)) (node (lf 1859763) (lf 8191246182614638837816) (lf 1859763) (lf 1859763)) (lf 138547391594548)) (node (node (lf 97318390292621) (lf 1022420479572934678) (lf 97318390292621) (lf 97318390292621)) (node (lf 972894631594852500) (lf 1153029266679037972) (lf 972894631594852500) (lf 972894631594852500)) (lf 141304358887615) (lf 139646903238734))) (node (node (node (lf 1187973) (lf 639028) (lf 1187973) (lf 1187973)) (node (lf 135802505339063) (lf 127558584352862) (lf 135802505339063) (lf 135802505339063)) (node (lf 108203214782563297027211302) (lf 999900278654697504) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3195205)) (node (node (lf 14429905047) (lf 13691027532) (lf 14429905047) (lf 14429905047)) (node (lf 918844288368394372) (lf 7231790287708884205582) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523735119) (lf 1153030367398641702) (lf 8523735119) (lf 8523735119)) (lf 3506547)) (node (node (lf 88859811120685952352403462) (lf 1135023662652391508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 52232238784583) (lf 6789077440436839301140) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023543) (lf 1153030368875036732) (lf 2023543) (lf 2023543)) (lf 131950321729594)) (node (node (lf 8707709976289488437388) (lf 1022418281489170468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311441649815) (lf 999881586956828694) (lf 119311441649815) (lf 119311441649815)) (lf 3211529) (lf 126452897726564))) (node (node (node (lf 9887797121270128132100) (lf 12214288438) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 66524279136281) (lf 1044916486805815308) (lf 66524279136281) (lf 66524279136281)) (node (lf 909421) (lf 114355383959584) (lf 909421) (lf 909421)) (lf 3211601)) (node (node (lf 12416393365) (lf 126458065109076) (lf 12416393365) (lf 12416393365)) (node (lf 1035945575462789254) (lf 792711602964267022) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 141303419314353) (lf 7674728336952530599984) (lf 141303419314353) (lf 141303419314353)) (lf 3539325)) (node (node (lf 3825541157) (lf 1022413881831981068) (lf 3825541157) (lf 3825541157)) (node (lf 16174948557) (lf 7231862348601457147924) (lf 16174948557) (lf 16174948557)) (node (lf 16577650871) (lf 1044943978355015748) (lf 16577650871) (lf 16577650871)) (lf 737287)) (node (node (lf 8781442908838841073806) (lf 936845486160740400) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564368585) (lf 6936804516513626652694) (lf 14564368585) (lf 14564368585)) (lf 3178773) (lf 100067101294636)))) (node (node (node (node (lf 106663500628100) (lf 112161863598126) (lf 106663500628100) (lf 106663500628100)) (node (lf 1466419) (lf 1022424880169648188) (lf 1466419) (lf 1466419)) (node (lf 1576329145188270158) (lf 140747555438614) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3162407)) (node (node (lf 3288604689) (lf 1144014369366933558) (lf 3288604689) (lf 3288604689)) (node (lf 16980091053) (lf 1153011673955860492) (lf 16980091053) (lf 16980091053)) (node (lf 1859755) (lf 846766896073637924) (lf 1859755) (lf 1859755)) (lf 3162463)) (node (node (lf 19327623192) (lf 983140) (lf 19327623192) (lf 19327623192)) (node (lf 5302231115) (lf 7305739393590442262542) (lf 5302231115) (lf 5302231115)) (node (lf 111830139851395718072385586) (lf 846777891189915704) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1035923580867362862)) (node (node (lf 11745452195) (lf 1022413882368851988) (lf 11745452195) (lf 11745452195)) (node (lf 48933972254741) (lf 1044936278552281108) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153060609606910140) (lf 1044957173300052048) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 963882479503720524))) (node (node (node (lf 1368199) (lf 1135002771931299886) (lf 1368199) (lf 1368199)) (node (lf 31339772796967) (lf 1022439174357893188) (lf 31339772796967) (lf 31339772796967)) (node (lf 843875) (lf 846773490995822624) (lf 843875) (lf 843875)) (lf 3211577)) (node (node (lf 10182836929063844724740) (lf 1135024762163740730) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 13624729795) (lf 1044938477038698508) (lf 13624729795) (lf 13624729795)) (node (lf 16175177901) (lf 1044931881713664038) (lf 16175177901) (lf 16175177901)) (lf 3506539)) (node (node (lf 88255274378863047984037892) (lf 112158239834188) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713566560397) (lf 1153030365788028942) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389599349) (lf 1153035866164822072) (lf 8389599349) (lf 8389599349)) (lf 100064484245558)) (node (node (lf 97318390243469) (lf 1022435872735952918) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098997070629994644) (lf 1153040261795479572) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 9445881521099733975230) (lf 1135023663390621780))) (node (node (node (lf 1253521) (lf 819252) (lf 1253521) (lf 1253521)) (node (lf 100617327796375) (lf 6789041407241773760524) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076870068535266394310) (lf 936852081955274784) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342661)) (node (node (lf 2214797335) (lf 139651667968076) (lf 2214797335) (lf 2214797335)) (node (lf 1630279) (lf 1153002877996924942) (lf 1630279) (lf 1630279)) (node (lf 17114734831) (lf 6936804530807277813808) (lf 17114734831) (lf 17114734831)) (lf 3408249)) (node (node (lf 127005875298467) (lf 9372026971011221946454) (lf 127005875298467) (lf 127005875298467)) (node (lf 52232104501263) (lf 1044917586854330388) (lf 52232104501263) (lf 52232104501263)) (node (lf 8121147447) (lf 1153040264479834172) (lf 8121147447) (lf 8121147447)) (lf 13691314252)) (node (node (lf 34637904994319) (lf 1022425978070679588) (lf 34637904994319) (lf 34637904994319)) (node (lf 9076798002144061571222) (lf 6936714444521079078934) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326217) (lf 139646903238756))) (node (node (node (lf 13758734477) (lf 116560447045686) (lf 13758734477) (lf 13758734477)) (node (lf 101717040758936) (lf 6789077436038792790028) (lf 101717040758936) (lf 101717040758936)) (node (lf 909411) (lf 140751984590880) (lf 909411) (lf 909411)) (lf 3424597)) (node (node (lf 1220749) (lf 139652204838996) (lf 1220749) (lf 1220749)) (node (lf 5436416071) (lf 936826793187606542) (lf 5436416071) (lf 5436416071)) (node (lf 9445818464107210014896) (lf 7674737344151785357360) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3441023)) (node (node (lf 12416524455) (lf 1022431474018287628) (lf 12416524455) (lf 12416524455)) (node (lf 1080978823225868432) (lf 7231871355800711905300) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1024123) (lf 1153035866970128452) (lf 1024123) (lf 1024123)) (lf 1106020)) (node (node (lf 62125695688749) (lf 140754334122032) (lf 62125695688749) (lf 62125695688749)) (node (lf 52233044189259) (lf 8191183113528157863958) (lf 52233044189259) (lf 52233044189259)) (lf 3293461) (lf 116559775957036))))) (node (node (node (node (node (lf 155655) (lf 131952938975276) (lf 155655) (lf 155655)) (node (lf 11216124826914795094032) (lf 1022425979412856888) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12765696389844703002698) (lf 1153024868766679062) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3277079)) (node (node (lf 9961593105863934074886) (lf 131953610063926) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12416516248) (lf 828739301008474124) (lf 12416516248) (lf 12416516248)) (node (lf 614443) (lf 6789149506826970382372) (lf 614443) (lf 614443)) (lf 3490135)) (node (node (lf 1237135) (lf 14362280022) (lf 1237135) (lf 1237135)) (node (lf 13490512069) (lf 7674584203072756809742) (lf 13490512069) (lf 13490512069)) (node (lf 974965) (lf 1044949474571059248) (lf 974965) (lf 974965)) (lf 94566925893676)) (node (node (lf 12416589993) (lf 124804099473422) (lf 12416589993) (lf 12416589993)) (node (lf 5839151123) (lf 6936768486617095995412) (lf 5839151123) (lf 5839151123)) (node (lf 2089211) (lf 936857580318883910) (lf 2089211) (lf 2089211)) (lf 16107233392))) (node (node (node (lf 1155205) (lf 11677761582) (lf 1155205) (lf 1155205)) (node (lf 12282388643) (lf 999902478013808700) (lf 12282388643) (lf 12282388643)) (node (lf 14967054545) (lf 936838887815544864) (lf 14967054545) (lf 14967054545)) (lf 3440941)) (node (node (lf 14026940559) (lf 737338) (lf 14026940559) (lf 14026940559)) (node (lf 69823216705583) (lf 7674638245168773726220) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389533805) (lf 882795693092667428) (lf 8389533805) (lf 8389533805)) (lf 3424613)) (node (node (lf 11208532131) (lf 138553901154406) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 1153022669206519822) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 855785090444673080) (lf 2056439) (lf 2056439)) (lf 425991)) (node (node (lf 33538393350181) (lf 1022425976996937748) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311307530389) (lf 1044938477575569428) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544902529086) (lf 17181769820) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 117656670355534))) (node (node (node (lf 598041) (lf 100061598367796) (lf 598041) (lf 598041)) (node (lf 34638307581975) (lf 140750776721478) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859747) (lf 127555160375328) (lf 1859747) (lf 1859747)) (lf 3440955)) (node (node (lf 116558434312324) (lf 139646433263674) (lf 116558434312324) (lf 116558434312324)) (node (lf 55531042054213) (lf 1153035863212032012) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584211047) (lf 1044936279760240678) (lf 7584211047) (lf 7584211047)) (lf 3441009)) (node (node (lf 94569275629700) (lf 1080981565829988430) (lf 94569275629700) (lf 94569275629700)) (node (lf 1062963875027697860) (lf 999877188910809102) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389566549) (lf 140753059119160) (lf 8389566549) (lf 8389566549)) (lf 1135007170581987382)) (node (node (lf 130304812884133) (lf 124807857881120) (lf 130304812884133) (lf 130304812884133)) (node (lf 48934106488855) (lf 792716001010778134) (lf 48934106488855) (lf 48934106488855)) (lf 17249067249) (lf 1080981567239487574))) (node (node (node (lf 1646761) (lf 17046683700) (lf 1646761) (lf 1646761)) (node (lf 9076626847213796245654) (lf 1152999579327774732) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132506789404873) (lf 936853181466918944) (lf 132506789404873) (lf 132506789404873)) (lf 3342663)) (node (node (lf 5972893717) (lf 15435874382) (lf 5972893717) (lf 5972893717)) (node (lf 98531217821732469624815622) (lf 7305586271203111387150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974385) (lf 1153022671488221232) (lf 1974385) (lf 1974385)) (lf 3219847)) (node (node (lf 8486322024707362447494) (lf 1135033558257041510) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 62127843434569) (lf 846758097832902676) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798647) (lf 1153030369009254462) (lf 7986798647) (lf 7986798647)) (lf 14227767303)) (node (node (lf 97318524510351) (lf 1022424878693253158) (lf 97318524510351) (lf 97318524510351)) (node (lf 66526426882133) (lf 6936723451720333836310) (lf 66526426882133) (lf 66526426882133)) (lf 3293453) (lf 1135039056419192944)))) (node (node (node (node (lf 548875) (lf 94566053789740) (lf 548875) (lf 548875)) (node (lf 132503030833321) (lf 101163324899384) (lf 132503030833321) (lf 132503030833321)) (node (lf 68725718556749) (lf 8191246163922941165590) (lf 68725718556749) (lf 68725718556749)) (lf 3244321)) (node (node (lf 1140973581) (lf 918834384776822838) (lf 1140973581) (lf 1140973581)) (node (lf 11585104750433446281258) (lf 127552744325132) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 2056429) (lf 7674638258362913259556) (lf 2056429) (lf 2056429)) (lf 3359067)) (node (node (lf 1826959) (lf 15435874394) (lf 1826959) (lf 1826959)) (node (lf 14027399365) (lf 7674593210272011567118) (lf 14027399365) (lf 14027399365)) (node (lf 1007735) (lf 1153043562209460272) (lf 1007735) (lf 1007735)) (lf 1035922481221517356)) (node (node (lf 1400875) (lf 936826794463068174) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 792714904452071444) (lf 1744981) (lf 1744981)) (node (lf 14020088513050675347516) (lf 140750776664134) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 16912449543))) (node (node (node (lf 1105927) (lf 138550143057966) (lf 1105927) (lf 1105927)) (node (lf 33538930286613) (lf 140754334220348) (lf 33538930286613) (lf 33538930286613)) (node (lf 140752388292816) (lf 882796790993436704) (lf 140752388292816) (lf 140752388292816)) (lf 3260721)) (node (node (lf 936845489248256140) (lf 983098) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 17114325175) (lf 6936804511016068513804) (lf 17114325175) (lf 17114325175)) (node (lf 7315693645) (lf 1153030367264423972) (lf 7315693645) (lf 7315693645)) (lf 3408231)) (node (node (lf 12013854883) (lf 139654083887216) (lf 12013854883) (lf 12013854883)) (node (lf 59929625501773) (lf 7305793436785970806798) (lf 59929625501773) (lf 59929625501773)) (node (lf 2056419) (lf 1044942878038065208) (lf 2056419) (lf 2056419)) (lf 8926298164)) (node (node (lf 90673421238059478307651620) (lf 124804636344342) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 134704738771093) (lf 7674728321559367811092) (lf 134704738771093) (lf 134704738771093)) (lf 141304358953199) (lf 126452763508814))) (node (node (node (lf 1253511) (lf 117653516009524) (lf 1253511) (lf 1253511)) (node (lf 101717107957911) (lf 127558584303704) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892455) (lf 891813885987192864) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 10256777044238889312262) (lf 116561923440716) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 97926681115941660810297348) (lf 666610812324053006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523735143) (lf 7674701309857208188966) (lf 8523735143) (lf 8523735143)) (lf 3391859)) (node (node (lf 88859811084653856798556166) (lf 139646433263694) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062963875027648652) (lf 140753058775054) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7852433461) (lf 1044942878306500668) (lf 7852433461) (lf 7852433461)) (lf 1105978)) (node (node (lf 8707655931444491223180) (lf 122052435230752) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311441748119) (lf 882787994900365334) (lf 119311441748119) (lf 119311441748119)) (lf 3514795) (lf 131950321729626))) (node (node (node (lf 9887652990688889487364) (lf 116556286296116) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339772813353) (lf 6789068428839538032652) (lf 31339772813353) (lf 31339772813353)) (node (lf 128108541313192) (lf 999907975236206624) (lf 128108541313192) (lf 128108541313192)) (lf 3440975)) (node (node (lf 10268893333) (lf 17046683726) (lf 10268893333) (lf 10268893333)) (node (lf 963880284776317062) (lf 8191029986742780477454) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 141303419363561) (lf 1044938479454617648) (lf 141303419363561) (lf 141303419363561)) (lf 3441021)) (node (node (lf 3288670247) (lf 1022398488668962828) (lf 3288670247) (lf 3288670247)) (node (lf 12396576851988690042896) (lf 127553281196052) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783927) (lf 140750239793214) (lf 17114783927) (lf 17114783927)) (lf 14362001415)) (node (node (lf 105015240155279) (lf 846773493613166640) (lf 105015240155279) (lf 105015240155279)) (node (lf 12691900403601495359512) (lf 7231916392896497319958) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3260687) (lf 95669054717996)))) (node (node (node (node (lf 1335431) (lf 1135002771930906670) (lf 1335431) (lf 1335431)) (node (lf 1080961229026328720) (lf 140752723574840) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 69825364451415) (lf 1044949472826228758) (lf 69825364451415) (lf 69825364451415)) (lf 3260709)) (node (node (lf 2214731789) (lf 100062269751350) (lf 2214731789) (lf 2214731789)) (node (lf 68723570860085) (lf 738667310877016076) (lf 68723570860085) (lf 68723570860085)) (node (lf 1958091) (lf 828752497564123172) (lf 1958091) (lf 1958091)) (lf 3490139)) (node (node (lf 122058542596238) (lf 17046683738) (lf 122058542596238) (lf 122058542596238)) (node (lf 15638077641) (lf 1153018271159943182) (lf 15638077641) (lf 15638077641)) (node (lf 811091) (lf 7305757431078695960632) (lf 811091) (lf 811091)) (lf 11678031918)) (node (node (lf 3959775267) (lf 124804502126612) (lf 3959775267) (lf 3959775267)) (node (lf 51132995625029) (lf 7231952420594004721684) (lf 51132995625029) (lf 51132995625029)) (node (lf 141304224653501) (lf 1153040265822011472) (lf 141304224653501) (lf 141304224653501)) (lf 112159112151116))) (node (node (node (lf 581639) (lf 1035923578652573742) (lf 581639) (lf 581639)) (node (lf 93091568025198314593337364) (lf 1022431477776384068) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 17181638864) (lf 127554489204768) (lf 17181638864) (lf 17181638864)) (lf 3473717)) (node (node (lf 3422740499) (lf 8053702714) (lf 3422740499) (lf 3422740499)) (node (lf 4765294659) (lf 7674674273965792755724) (lf 4765294659) (lf 4765294659)) (node (lf 7315497005) (lf 999889283538714660) (lf 7315497005) (lf 7315497005)) (lf 3391851)) (node (node (lf 55528894308389) (lf 112156226469964) (lf 55528894308389) (lf 55528894308389)) (node (lf 100344827939109294114947140) (lf 1153029266276384782) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1728691) (lf 1153030368606601272) (lf 1728691) (lf 1728691)) (lf 138547525812276)) (node (node (lf 103915460059301) (lf 1022424877619511318) (lf 103915460059301) (lf 103915460059301)) (node (lf 1098997070630109332) (lf 1044943975133790228) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 141304358756543) (lf 963886877550231636))) (node (node (node (lf 1253509) (lf 14227767348) (lf 1253509) (lf 1253509)) (node (lf 101717107859607) (lf 5534662810227242549260) (lf 101717107859607) (lf 101717107859607)) (node (lf 131407277777095) (lf 127555697311776) (lf 131407277777095) (lf 131407277777095)) (lf 3227973)) (node (node (lf 963870386017198214) (lf 131955086458956) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 954873085387358340) (lf 7674512145478718750734) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8523735087) (lf 1044949473899970598) (lf 8523735087) (lf 8523735087)) (lf 3539315)) (node (node (lf 100617059377319) (lf 1080981565830021206) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535523106831) (lf 6936651393026784149524) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523817079) (lf 1044949475376365628) (lf 8523817079) (lf 8523817079)) (lf 138547391594554)) (node (node (lf 1433647) (lf 846766896543399972) (lf 1433647) (lf 1433647)) (node (lf 135804250415255) (lf 127553415413782) (lf 135804250415255) (lf 135804250415255)) (lf 3227913) (lf 8926462052))) (node (node (node (lf 9887797121270329483268) (lf 100061598400566) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 66524279119897) (lf 675616912067182604) (lf 66524279119897) (lf 66524279119897)) (node (lf 893027) (lf 999913472794427424) (lf 893027) (lf 893027)) (lf 3244369)) (node (node (lf 14563877013) (lf 131955623329876) (lf 14563877013) (lf 14563877013)) (node (lf 1035945575395639430) (lf 828740400520101902) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789224625) (lf 882802290162434096) (lf 132506789224625) (lf 132506789224625)) (lf 3359103)) (node (node (lf 3825606697) (lf 1022418279878557708) (lf 3825606697) (lf 3825606697)) (node (lf 14027432081) (lf 7674584206371291693076) (lf 14027432081) (lf 14027432081)) (node (lf 1693419988264583256) (lf 1153030369411907652) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1106010)) (node (node (lf 8781505959783715651726) (lf 1022431476434206768) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564368537) (lf 7231952421693516349462) (lf 14564368537) (lf 14564368537)) (lf 3195157) (lf 11543199788)))) (node (node (node (node (lf 106501) (lf 11677581358) (lf 106501) (lf 106501)) (node (lf 3691421747) (lf 891816086956720188) (lf 3691421747) (lf 3691421747)) (node (lf 17114587351) (lf 792723697592205344) (lf 17114587351) (lf 17114587351)) (lf 3211559)) (node (node (lf 5436088337) (lf 13690830906) (lf 5436088337) (lf 5436088337)) (node (lf 16912982188) (lf 1044926382410612748) (lf 16912982188) (lf 16912982188)) (node (lf 1663147) (lf 1044938478649311268) (lf 1663147) (lf 1663147)) (lf 3318163)) (node (node (lf 19327623184) (lf 16912449636) (lf 19327623184) (lf 19327623184)) (node (lf 6107537483) (lf 7674674275065304383502) (lf 6107537483) (lf 6107537483)) (node (lf 2023669) (lf 8191201146618365050936) (lf 2023669) (lf 2023669)) (lf 100064484048948)) (node (node (lf 95669055742114) (lf 1022418280415428628) (lf 95669055742114) (lf 95669055742114)) (node (lf 51132995510293) (lf 7231970434992514236436) (lf 51132995510293) (lf 51132995510293)) (node (lf 1139548161054703804) (lf 1153043564356943952) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 112156226453509))) (node (node (node (lf 1630343) (lf 9298194936729743179822) (lf 1630343) (lf 1630343)) (node (lf 31339772796951) (lf 127558584139844) (lf 31339772796951) (lf 31339772796951)) (node (lf 811075) (lf 882802288551657504) (lf 811075) (lf 811075)) (lf 3227961)) (node (node (lf 10182981044251920580612) (lf 6711623738) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14161600707) (lf 1153024868095590412) (lf 14161600707) (lf 14161600707)) (node (lf 16980484301) (lf 1153018272770555942) (lf 16980484301) (lf 16980484301)) (lf 3539307)) (node (node (lf 88255274414891845003001860) (lf 1135019264605716556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306155323589) (lf 936826793993306126) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121131109) (lf 127555697606712) (lf 8121131109) (lf 8121131109)) (lf 963870384741597238)) (node (node (lf 130304007577765) (lf 127558583762966) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761367) (lf 127553281687572) (lf 1761367) (lf 1761367)) (lf 9445881521099197104318) (lf 1144030862645379156))) (node (node (node (lf 1384593) (lf 15435874356) (lf 1384593) (lf 1384593)) (node (lf 135801968320663) (lf 7305550241306580729868) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076870068535266394278) (lf 127555965780000) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162439)) (node (node (lf 3825410071) (lf 14227767374) (lf 3825410071) (lf 3825410071)) (node (lf 56630151028807) (lf 675618011578810382) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175194287) (lf 7231952435987167510576) (lf 16175194287) (lf 16175194287)) (lf 3424633)) (node (node (lf 127005875364007) (lf 8053882970) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929465414) (lf 738671705165398036) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523800679) (lf 127555966042172) (lf 8523800679) (lf 8523800679)) (lf 1089614)) (node (node (lf 25841409253391) (lf 1022431475628900388) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076770979996205891734) (lf 7231862349700968775702) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178765) (lf 139647037456484))) (node (node (node (lf 918828891648401540) (lf 117659958689846) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416630952) (lf 1044917586317459468) (lf 12416630952) (lf 12416630952)) (node (lf 909387) (lf 15570010144) (lf 909387) (lf 909387)) (lf 3473749)) (node (node (lf 1548437) (lf 14362034262) (lf 1548437) (lf 1548437)) (node (lf 5973286983) (lf 999877188910317582) (lf 5973286983) (lf 5973286983)) (node (lf 8892402629997261095088) (lf 1044943977012838448) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3473791)) (node (node (lf 15637749927) (lf 999876089734742028) (lf 15637749927) (lf 15637749927)) (node (lf 1728595) (lf 7674593213570546450452) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 1153040265016705092) (lf 1040507) (lf 1040507)) (lf 15435874309)) (node (node (lf 62125695672361) (lf 846777891659677752) (lf 62125695672361) (lf 62125695672361)) (node (lf 104576584825608357357961290) (lf 1044936278686498838) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326229) (lf 117659287601196))))))
set_option maxRecDepth 524288 in
private def p24218 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x110c23240d78076035a03fc02700fd031e01480c688c7110c23144618886118222fc44308bd1176221845c828300ac0a041478056051a0a1c02b02850516015814485ab00b416a42d3805a0b4a16cc02d05b10b5e01682d685b700b416d4dbf8afa36fa2cfc5850b3d16762c2859c8b3316142cc48c38afa230a00bc02b002d3afe25e8ebe9c8300f47204df5805a37d254ec1ab034e2a7276ec09d0142314276dc04b017a17dc2ea4ed9925a20bc0fe880a9daf0bcc22282bf0a713b561c6801c9da701fc08242bd857a0bc2461c5810b06230a0d7c4b1027206ba6e3c03f07b533462108dc6965b2cb40ed8cd09da30c2c18882c09d9f03e413e4ecd924e0b84484401780a2005c0a145d18afa1742765cdaf0d45134e21e84d30ace052c22945a78afa169a764c545095a163e2be858e8c531b2c3144ec7804e00b41ba834e9d8b0c846d845918afa16426dcc1951b71381e0d984a088030e1420b84008b4f163c70385a68ce31b2c3384643882e16922e8c5d10c853b0e11485389d83160c0ca82a305111aa611a86378d521b2c31b4ebf804e00ac1068199039d189e35386e10c4d1b46370837f0da1373e6e7851c9d7b05b44f64e9d9d3a012a75dc04b1d3a01da75cc05500b2084a75bc4dd0b753ad624c81ce9d67109472b46b18d621b843374eb18d961aa2757c4cf08a1175e36c85d700953ab633d811b0c9e184a741c04b1d0604ea755c6a70dc21bba754c0f100d13a9e0f481629d4b0f441ea81168c031b9430046cf8dda1b3c28e4ea39d421fdc14b87f09d430a6414d884a8bb317640254e9f82363a3674686048bef1b9c2fb4e9d9d0a175274dc60f02451ea61e4835d0f5137fe05880cc8bc337fc2f04e9986f601a274bc935054e20ba745ce8b126921261108223109118e637086389d2b1534749c6e10da31b4428e46898db21a22748c60b0bd31b942f44e8f82361a24746c6d90c1d3a2e45882a511153a2635986489d0f19d4742c6e70bc11c1e14c82970e0d251620b841912893a0e30a85d48bb3176405f86c10bf538160258e050d151f7e071811a8fbb1f743ef80689d03029c0344e7f81f201a273ec4b5100539ee1068e7989be07da6d6cdb10a8e11e42c643bd8b0a36b21dac3b50a460ef273bc2bf05720eca326c64d0ca21a62706c5851c191a0e37086828ce71a843394e758992105c2b086b69ce702b40344e138ca21932359c6cb0d651bde2c182a51c25169e37b86430afe169c28a82889ce337343744e6f89d607ec0f9448f891e122c157846c9c3310f470c4e6d8abe133c2d24e6b85c21142734c187050d399e18980689ccb046c17f8e638c223986702804a9cbf183c31fc6d90c7d39760c284708c831a7c3204e5387e2394a72dc45b08dd396626485a48d771aec2444e5789ba16e272ac56d0b711bae2a3886e8b9b17343754e238b020c7c2598e228ba31744374858e9ca70e241ee4e4f8986393a728c3e5076d393e03e81d08d1f1be434745ab8afe16aa726c5510b35392e26a85aa87c315441db42178716007210ac21700be08521edc3e10a560f6a724c57f0abe133c2d34455887a1152723c3f1086139162e185ba9c870ab42dd4e418886111c0b146b78d6e169235ac5d10d6a122234bc4890dd21be435a45cf8b9e1a5a71fc4b3081a38f620c857f1c76163437485d10d1e1bdc6e04e3b88320c8426a857f0a0e142c2d28dc907fd38e637686909c6f0c8c00e4e358b4a37266e486909c67386c37e4e31888a38be223801c9c5b158420d85a48cd71b2c3354e2b897e1672714c6eb0dda1b12713cdaf0d8538961c1840907fd388e37d85cd0d221bdc2e886e9081a163428583fe9c4315fc2d34e1f8aea03541324e1d9c0e1bda70dc6e10d6107960c881fd03c90a0614084889c330b8422a4e178152086270ac07d03a5384e11182889c23065411182908b4b15fc2d24e0f86c613a2706c5510b310ce61ff83390cd31a3c37c86689c1703e41434e098d1e381e37c86e88c5b1b2c3164e058d82176222cc2b905e107b601e845903da058a701c02b02f2049c0a14e018bee37fe373860c9bfb025c08c4dab8ae636aa6fdc30906f937e6623817718ad37de01480f500d1378622d830d1bc137b601f8dec9beb111416a4df382f605e40e64df198da0c0463c4def98e20bec6364ded857a0bba6f5c00f00020e7c1654de9804e07241a1807e9bc300f46f04de7807a05f40344de582ee09e26f1c0fd02022d9a6f0c16500360bca6efc03f061a01a26eec4430b0e15ac29c4ddb862e13cc23846158dce18526ecc1e91baf00f40bd81668cbf1b9432f4dd5884610ca6e9c31700d137466e885950dd2174432186cd0512121428e4dd188ee11ec28e82891b9f1b4437086469b9b1be43214dcb8afe088c2b182911b76169a6e4c5cd0df536de21d854d096236da6e3c0d507b9371630286d90bd9370e2ba85389b8315fc26a83210b4a144c1ff4dbf8a9212d414d858e9b7b15fc2d485ab0a0e11d42c74db5851614346da4dbb8df6191637686449b7308841444db7827211326dac28d08f6163a6d9c57f0d1e1a442e885cd0dd21bec2c684750b491ade24486fb05031bb435b427f8502018c13f4db18b020e0c20583fe9b5f1be437b4dad8aa2167a6d5c44309c6057c23242f7857a0bda236c56f0b8111ae235806708d9) (q (ReplayFast.packedGroup 6 0xd2a747ce8f07d93e9e18c846e9f4b0c3422d82f09f4713842e04f4980c63d227d0c0cb002205327cfc30d05e93e7628f852b076d3e6e27282b10b7d3e66245849706953e5e32e85fe9f2b019c10c4f938ae6138c0af845e84d305d4011803301be3982130c2690a5a09827c8c3a5075614e27c7c03b0072045a7c6c0a300fd3e2e05880be8c3304ac0a145e7808e010c024813b0c3217f42f380bd001601ba7c3c047008600340088f869f13096412785389f0f01bc7a580be9f0b180c2fb80be9f07002c0384f81848a04940a84f7f80d63dfa2f5ce850bd53dfe04285eb1d0a01c27bec5350a52099a7bdc5110a323de67108f779b760a227bac1810285399e0168e669ee73a8c432880b052a22c27b8c69f0af121be2a5854d0a7e21ba7b7c4751c413db635086da9ed73aac2244f698a2a0a227b3c0930122310a7b2c09f012a2bd27b1c021004a008c5ba4f61860a292a7afced507b93d762af8e491c661b527adc53707b9372e1838dca9eb31a7c37e4f57824a04ea7aac1bd02813d4e16e83cc9ea302f42fb86029e9f135c2d64f4d84622a1a226c4af08993d2e2f285fa9e93017410c4f478aae16a27a2c15f04d5092610f82489e870c642394f41827215342254487890e0a4279fc43b1d253cf614b86d89e77135c2d54f398a8e164236fc56f09ca1b7a79bc5591d253cd611381629e6706640fb4f31812e01da226c2c908993cbe19084d906c13cb624183fe9e5715247574f2989663aea793c43d0ace3a4a792c6a10dd1398e73181189e47175c2f64f21893e074278fc47d0b493c7616883b2838f071c2504f1b83263c66110828e9e2f130414e859e9e2b173c38085a89e2712b42a2858c9e230e0c7844f0f8ad613842dc4db3898601f41a5447f9b660ffc23c847f0b1a38742d24f0d8a9e3a4a784c547081633446d983ff0df63c22785cdaf07fe3c2623f85a49e0f38742c74f0589c61172781c12b028119ae14b866a8cff0ae4177466b8b1e39c414543a185920e8419b866b0cfd385629f838507ce3852780c4e10ad60c2c18c845c9dff13842b5846508ba3bf60bf84729df7102c2568e3c98e731ec639835716053be671c83fe9def0b2c32e804a9deb14fc2244ef38dda3bc62bb8eef8cf21b6a776c69f0aed31f663e8c73078e2f62775c6cf0df538561648e149dd3173436e4ee78a7e15e2772c18704f90f2e1e586830d253b8e31885da840f176c31882069c2312bc7084e15881238543564d6d8df638e43564c0b98160f1c6b64ebb9c121652668ce390b9a3342759c4e51ca91a061d086810d553abe259858c9d4f14f473ac4b3081a3914704858c9cd712fc2cc4e45870a103418f83fe9c870e0c712c32107fd38561d0867d0d25384616484489bff0624238466f8cde374634183ca9b970ae41794dc187ce15da356c31f0d5936e600f8eba9b6b15fc73a43398b020ce26d6c57d1ba133462be8dac8df315f46da46ed8aca39aa373c4191b811b961528dca8dc315d466846df8b0e390a36cc5831b711b5e0198dfe8dab10f475746d38b0e3aca365c03d1d4d10062bf840083cb13340f246c989863852360c5871c891af61518e108d5b1604712428d8b060a32224c43b089102f601080bc88a310f4228413d804604f209fc023027d04ee011813a859b009416642cb804a0b2a167c025059d01ce00f807280eb007c03a406f803e01ba038c01f00e101de00f8076819b00cc06640cf8066033a065c0330195030601080c0810700c4041408580620212043c031010d053e01a814e82a300d40a8414d806a05320aac03502a9030e01080c282a700d40a940bf804202fa172c03705c90b9e01b82e685c700dc17142e9806e0ba22d4c57f0b511a9637686a48d431be435e46798df21ab232cc6c10cb1188e36086228c2f1b0430b45e58d821792317c6c10c5d17be36085ee8ccb1b0433c46638d82199232bc6d90cad188636c86208c0b1b6430245f98db217e2328c6d90cc518ae328862a8d0f1a8434346818d421a02336c6a10cd91aee36586ba8d4f1b2c364469f8dc21b7a31ac6e10c6919f6370867c8d371b84353464f8c9e1a6a32ec64f0cb91a36327868c8cf7193c33d46678c9e199a318c69f0c61189634f86248c331a7c30c46558dce195234ec6e50d391876372861c8a3b1b5c28e46cd8daa147235fc6d30a391af6366851c89131afc24446b98d7a12222eec6b90911012e2ee804a8bb7176c02545d58baa012a2e9c5d300953b8609a844c9dbf131c229c43d08a51a4637d86ed0d22101a725c57f1c950a262c182888523160c148428b8b060a2a147c583051d16362be858c8b2b15f42ca45938afa164a2d6c57f0b59100e2c08402880f160420343ff8b020ffa202c5810809112e21d844a889b10ec22642bd807e0af2768c4451da13ade2c38eb69d8f12ec7634e7b833239ea72bc5871cad39562c38e5483db05ec0f64e4d8b0a393222cc03f08b138ae2c28e2a9c5b13547164de182fe37826f4c0ab1bd1376e0c58dda82c300f40b04163807a058a0b2c03d02c905a601e816885e700fc17942f1807e0bc2177c03f05dd0bd601f82f485ef00fc17b45bd8b0e16f22ddc5870b7516fe2c385be8b73161c2dc45c18b0e1702236c58708d9059e01e81668b3716142cd4133888e04ca160c4450581022e01c808a88cb) (ReplayFast.packedGroup 6 0x12f480d510b81c602fa7bfc08f1efd17ce0ba85f299a3102c66850ed815243b21ebc0f307ad44260c283b0867f0c5c19f504f830a413a883c18b1d9d428e0bf90a29eaf05b47ab5105894a3bd20e9c48d03a5440e07a80c688af0c3422b46ed89a21bb27aac1811ea93d9e04a8f669ecb02847b246d781b61b5a36ac55f0da91b4e2b686d28d9705ec36546c189ba1b0235ec5830d7944062e490be9cb700c472d5009860e402287fc0a301153e8e2b58fa2a1fb12fc1de50fb86120af222cc30708b13f961528fe50ded43e614e859ca1ef384c37a8590a1eb373414444038832100a326c64d051d43ce6e485aca1e311d423d8f78a1df15cc2324e7f830e39fa876c181037a086a875c181028143a60c4847287af0f5c06b50e7860a02842e950e5862a0fe2871c4bf0b3d0ec6189846e87530ea41d885388d171a2c1f650e1806603842eb50df80ce018410984df04354376092813ca1b7029404550d986b2021a86bc4bd09fd002601286570bae002416550d58bc237f22f3cf870bcd434e11880c2a1a30e7c70050cf86663dfa866ceff08d5432e24584990399432600c82d48c5f18bc30850c7814e022a857c0ab215d374e0c48dd2a18b006c0a04337863a0cda861c30905e143060488e9aa17f12e470650bd8bd21804042800b0195143e27284e1106d1226288850f091142ee21e84c70d6942e638185aaa16f111416b50b5894a1122779c56507ce3bca859c4a71f7942c629e85048dcb0654372503f816240fa836c301056e0d5483b4f8b81b63e2a6f2cde506aa41b2857c34100fd42b619890ab80d6023c03841b983721282848c355212142a6092814ca14f00941808e60a14b0c2c03441d58c22046a0e5c1cb092607520f8c2e703e20b3a851c45b02c9428618482eea13f03e4838509d81f20c641fc509b861a0bba84cc2b9060e0b4a84bc09b065a01c284ac33100e1424e071907aa0db19dc33a86511d0a41b4848c2fd05c5423e0c58068a07f036c7c2903ea11b023c196908b86b23dfa844c06b210f023c04250858602420e837907ca10317dc83e507f86160bba83ec60d024541ee0588e00a0f30cac165507787920b8a12ac255049a14e283ac1851bbd41be742865520dd41ce2b785bca0e3062c143506f86660b2c836c00f00e141ae09582289bcb0bf41aa836e8bfb03941178de50bfa030a834c33300e1419e0198e628d5f0aec16a44558d9e1abc22a5065806e0adc77b5063831611ba830c037004a0bec731505f8042048c306860f0bee175c00380bea0bb0d64042505b813e025457b505986260b5a82bc1e30105400e0bc9002a0ab0d5c04245d980421762073c02101ce0c142ec466185f60adc17182cb03e3195433041e783ce07c42505053878e0332039c1a900e5414622d8470a09f0c4c239504d87363a3a320c5db0c8209e2825c09d1cc5412625d834c9c03046c70080be8cff0c1c33f4dd3815a374a823c1eb011541161e389be83a712740e94a01807201340fc821893ab00ec71849a3934627545008233133d2646048899083a7074c4ec81d0a08708bc07280bca083036c81fc0b1019540f651f830114953af675e89e0a07708cc7ab503989ea11aa81bc02b004e074a4ecc4471ee9268e4ec89a3045a26624ecc22f04622762741c1251d0540d681a85d492fb025c04f897ca06b17dc06149ed93f605bc4f643d186160f42819c607019940c635d8649051d40be02f805d050d40b60328067050d3eee2528fbaa05701bc2f0811aa02b111c80a46339b9a18ca814c0dd0199409e01b80331371409629485330886111417883dea047111c810c18502850f46221844507a20bca80fce8500dd407618782d4a037083c0c584fca03300a47184ee39dc6080a80bc61d0ba540560c18142a027083427e50118b86395a807c4c90aae3882702ce0507d91a2e331868aa01b03cc1ea80d69cb7403401b8b3d006a2c445a7817f1cb5403601b8b3d061a2d3a805c0f307aa0c2c1fc500985720b5a803c17d02c9401607780c6a007049c0a050018aa239aa7ffc4c303a53ff61c284069e130e0c20c8f089ff7158c7104fbf9f7e1b6a794c6db0af53916722840d1e51141678385a48a07141424585029ff312ec1ba84fa8ddb10f43764ff79c1210127fac58d1c1238927f9c58d1dd215da7f8c4510aee0b741f283d89de7132c21e8ef29fdf19e43744fed8de21a9c27446438ac2190a7f5c5cd0b1d3fa6116844a9fcf3bb437e4fe59c261c0c7104fc59f8a112a7f1c18104253f867e285769fbf15dc77784509fbb38842408288872b18d434f8e93046e0e542bd46bf82721afc758844a9fb71aec35f46ab9d621a52336c449066e19b43554fd9830a051a7ebc31305b53f5610f86a09fa70c4c16a4fd185c238b420d86ff1f9f19c41af4fcd83260a227e5c31f1b693eee26485571f7638827e4cfc10dfd1a9635286c49ee33dc437e4fc7889615e47e2c6a50db93f0e6d78e209f831a9c2754fbf9b5e16927dec549052e163a770c2c31dc13eee71384e89f73151c2c64fb7855e035a7dac1e302993ece04881188be708c409d434f8cce17ca1a4c34f09220d22756c09f1d5a0dba7d8c2790bfb19042fe4f9785f60adc05f8f9705953ebe04f8e9a9f5b00140384fab81e205f412b8282867f0cfc16a445788ae0bc27d4c493093e))) (q (q (ReplayFast.packedGroup 6 0x163c37b8f0683eb06640fa51e7837e03e421951e58922125c27e41bf8866439421a41b1836206fc250483989aa20e27d4cfa90521118626d846085d7119c2b884db05d611728f1c37508691b9626b86e48d4b15048cf86a522ef15dc27483e522ed478607780d6849309c412451bd8d3e150421d91bc9e0f43c4783447d870611f237bc6e90902373437b51df9b9a1b6270ece1d1e2547761118290a33f15048cf51db8c1601028ecc4bd09f911f6205847c9f87031c03181429edf060c865447d9ede11dc23e8fc30b1945ae253857d0a82163479286f10dde3ac434f916aa3af18d411a51bf894e16328b0c04f018d061e0c38df69e4b10ec7928f129ef700b4013834c9e5b09c415282230aae160c8a08f7b22c1047e8df900e823b1bbc3748e930d1e3cb2020c11d0082047a22ac4d108a9134e35e8e8909a547560ca91b6a2d715048b551d3872e3f867f09104a3a3160c0c9913b863a44ea8e7c5411c2147360bf81668297052c8af4f6f8afa1b3c74986fb0dde3dba8e5c4d50b4947262ab8e58a38f132432151c589621ae28c5c5410702462a313c4a503fa3d040d7c627035d18de153900e847304e47a08637047118ce110819302720a3c3198238a38708842ab8f79854e135c0ca8f78a38312942ab85410dfe1bf48df8eb10d3e08ae225822b0af146fe21d85570afe150437f86fd1d621a7c8ded16b1d251afe2ab857f08761afa8ddc57f087a133c7ed51b9810207e28dbc4d9063a1ad28b8c32122e137466e886fca36b135c85851b3897a073a7b7cf6f0b193f766d78dcd1fb946c611091af832a0a3a87bc29721ed46b61108f251f7946ae25286baa353103c75751a7825614e2113c2270039446e0cc911a8b8712e42e18598a2f319148bc8280857b0f8c18582bca2af1bcc7575011a022104c35691570d29368e7eb82db061e13ea5e0cbc11b460e746c151a58832390a28ec57f0a3946562c186452329468e20b8f109e2b105c78a8400a343135c710519fa20a0e642bb4fc39f861ba28a0c647228114767bd851d1d26384c8a0c6fd1fb9392672491410df53dee2428f7aa33b022c08b50f7a1ee1b628cdcd5d1aa20e745d4511589be44521c6c3dd07b60e34178519982f6084a7cac0611f29465e1ca86eea32b45e436751938332393a8c8c2af08d9463e18782da9ea302c406d8f509fab15747ea518d89c211728c5c55b1eda1aa28c4c31105b546162b684e5084a4612340c54105921a048a6518789ca461615885c0a3070abc06a8425022d4606377869f224d45fe2bb839908913cde21e8f36a2fb17e433b517b9b9a45e28b6c2230a8e45b2271c2ab09c53b7e2b28edea28b0e048a25179890a1464144516d870245b28bbc363086145d6032837c9d8b105476251238816448a19bc2c9066d45ce18e86baa2e3136435d516f86aa11428b6c5691b59188e3118610a2d715dc1c99104a2d300f401f8464a2cf127c0e75165829a188c3035163898e13aa89fc383227d45862ae821f072907960a581e49d0f3a1c1b7515f898e1564229515d810a3a46748811a9ea33d44065515b8ab215e28acc4cb09d5451621e91449d87006c76151579d6238428aac2ab141d454e1558e1ea2a3034407d514f89621122354c5410d51118e2b98462a24f150489351418a8245028a5c4cb229545361649104a2430b5c1a44dc182be098a128cf93224236aa0fbc25103ed1aa62ad8dc08a2b12ac09c8fc708961454354514b86ca13a28a4c4cb094a0b241b29105228f1a942744f2989063a4a505ca0b1e5145162b28e92a2871a6c2ee5141887a1564779445f89c215ac22f43958a820e5289ac40922693ebe2eb8faea27f0c8420242ad89ca0ab4236493f8952129449f513d815201fa89dc4b70d750aee15d8324a27301f40824eef82963bba89bc33d068a128289ac38322693f1e2528fc6a26b0c7c2024d1b8852346a899c4a522664412896c409225944ce35284eaa2631a84351512f892e0d1a896c54b094a0e0c164831f08921aac202512b820a02a4769512985760b4a893c55b07ce15ea892c0f7018d3d1603383f88cf319e43614a0f8ae63d12505ca0f14161a82891c3830809257620a895c9ddf156426384531dde15e2779c58107061b3a366c0a504351a1e2a08ef288ab15a421e82e108aa1b34123868707993be63218385082e3be437d512183160c34239511f897a140288ec15f0ae6098c13685789d67107c759511b841a12f40e681351dc13ea62408e209dc312b42a2844a8d930dd403e8fa906923b843645119894a3ac43539105065613a288bcf71201d40c62c190309f9313242528fc9201d39be0c881ae89c7138c0af8e6ea1eb1ba424090f4a22b066425e84a0a13736ac84d8f929fff15348884f7589863ffc7ba81d08c570a6c0c881fd1b7e06bc31586f49e0f3c1c7104e9986f23a62889cfbd1ce23cf27e6c221052a3f32888c2710aba15e222ac43d08a9417e071905ea21f0c441fc50d181c643426f2c09b1bc9419617d9064940301445004e0181c6380276bc03f1dad0ce618f83389fcb158c7f250cf811e433a845c097211542c62ab90b0a0df025c837510d81ba046a7e8c4d51fa13dee23e8f7a9ff713247fd50d381ca434a039c09900e5415604a9054a0bb025482e505381c2414a81dc16d2075411e0529046a037) (ReplayFast.packedGroup 6 0x3d2c7c5520f818a0ed2847c317211d483626a8ef8a417132477c52098ac23962839c2af20e5481e20a8e74a40b105c73a52038aae1692900c4b90b313e861f883890dc13a0e0b68e828c0b18143108fa0a3c701ac04151d7812e398a8e9c311005a00e40528e7ea39f12ec1ba84fea353282c45951958b9224ba8abc5cf22ad38961c284151c4946367708eab1e2543e620a8e44a1af0ed41c582d49f8f02c42ec4a0b849624841258867141646047e38ec89beb37d487c4a0b9416092c1c888fd220224d2505c24b1416219c4978fe1a1663f1e8f886ee9417092c7f089210496282c2ae853f21ae3f1c406813910cd3f867f0824b1ffe24d28c0c29710cd436604a90d8889b152c226516b8a8e46a2708c54b1c2124fe253893e9e8312c47a0512788423cb287cc6af2229435e125892ea027017c23944fd897613f27ffc29d09820ef27f0c391049623f2776c4bb09be01f41068199039e0d2488490d69d13467405281169cab3944744814a9b63122c72a4a1588463e6a4adc41f1ca9253e4a7841512b5282e13888668d83130487c411d8706102c08e859508ee11e474986931b611a962b5918c8d331a4c34c8e931c261214147451d8846478a1c8c39107021a942a0855d0446160c11d827f1dda1b021c8c39114161474468840911fd147628e83810d4a15042ae82230b0608ec7f08271224e1b74367827f14293f8628e82230b061b0642e843b2315147650583910a3a102c47f451d8a3a1a941c8854110b209c44848e2b1cd60a4c14e89010a3e1ffc28a91d7120a0a843604f6d88ee3ef2776c271224e28547b646a58a3a171c50583910d4a102c42d88ff1dda2442352c6a50a393bb6138918121651a9650583910aba088c2c18eed0b8e17141f3892d1fc2247a032c0650d49282e505838107060e4447f4f259d62473a776c5c512113b062e285c71259282e2a08a0b0aba160c1118f2507223b04377858d120211dc8c54ec18a823b042ae8eec9d83150450582230aba0e441f38ec09de7108c7d14ec18b063c944804a0b8a82282c7608ef30b06088c2ae86d1123d3bce2ae82230b06171452986cf1de53b061f38a0b072215042ae82230b0624242e28a5312021b3c36e8fff10b1282e125839114160e044854a0b84960e4411185410aba08ec485827f10ce0f9c5054bb587322ed2352c05d06f90e5e7388e5087231474369851d22d60e5c20f8ec10a82157411185831222129c8098825099a243421d8fe107223db43525013a30a14727f0c54123a61b421cbc51d1d82245428e8ec1122245ac2a0855d20260e441cb8fe1121945ae28e8ec11222107c8ca89150a3a3b042ae822322d624328cac5c51e1e11ac6d34ec19d821b4e2e386d29d8315042ae83830b06088c760840b1e4a465437786e91d261a3c2419122a32b1634253891a9d830e0c2a090131d8224b2888c19309563f6a760c41f0aba088c8c2882f099a3b02809c41f0ada157411185c50b7216f424582a10b3a375414983e5232a3bce36e8ef2a01f218440881fd0fe13cfe13888109de715742bd827123ea2172760c91f0a8210ec2528ef30d8a1b748bb4e5184463b02505c27114151b4621d8f6d23e9147612589170a82092c2ae82230a3a1b74779843b124114762a0824b0aba219c138857884e70654144424b84e614747d482a50aba092c71084d5201e23a231cc8df220223a223ec20d21ad09ce152855d0496388426a88ed10aa0a5c728424b84e6092c37d86450dfe3ac437e851d054a157411186d108fa18e408f8f3f1f5312e42e4859c8da315442c183bd097218e43688f3f900e3f34430463990063f3442e447d8ffa3f3442b42738496130428e82730a76167a139c2730dfa1a7c2ae82230b0611f48888f3e88fb1a7c42b8fff11e509ce12584c10a3a0ef2125d0131ca23a8c12590131ca20a5c29e82a50aba088c42b847d10b5092e809920104461574152853d1f520e3c72882970dfa18e412586ff1d62147442e872310a612b413986c910c148068098e5123ff0a5c42d511785720b52243c6451c72121a809c86523e21bf27e4c4bd09be404a7ddc4c909d118be04e820904eb18bc08c424b806a00cc1254273854a403c37e869f0dfe3ac42ae82230b0610ec29f8fc9222e3eec88291f51d26028413a827306060e147024487890e101a8fec127204120d626a8834a2e712cc8b94fa9881a3abc3748daf1b9a3ea2368c69f0da147de24b834ca3af14fc111827102723f3414a91d70c8d1b4621d853f0da247da8fdc27504e6398a8fcc583032612ac35d51f7a20a47d416183e5076547d629f8576a3e70c441dd4d6d9ada16b28a0c2c307751476149851d1ca2219414982a5044615748a091f18d3e47be2a191109fcb066426f820d03e53cb61f884329ca3157429e86f68a3b394428e854323e1394628e8543052647ba28ec293054a088c2ae91410d3e18d428e837f1e5a15447f282711ca208da7f2d1f123e60a4c0c98fe509aa132447451f3a2023cb28f8c29d0fe13cb68f88f2d10ad39462bd80bb1ca147c6149855d054a088c8a0869f222147a62cc84b912353cb68f882930a8247a47968864a3e30a4c796829d05261fc48f7c1931fca135442a4f3f90b621741c18f3ea3db106c47f51eb89aa10642d651e98aba1bda41cc4d710711bde11182a521e2)) (q (ReplayFast.packedGroup 6 0x110c6ed8a3e840b01ac037417d840a27c40be89e7004200d476b816f138a038c1ec86091462081c0ed810d1319081e81c83d9040d18260b7803503b240e410343c5866201da102c9c5040a2634304897b00d60f140be89e71dae00d41ec8e850042038c86189db02da398a304c101088e3d544ed817d13ce0f1430a8a1d2076068424d848d068e44f2102c039040a181e0138e30840b00840be89e71dae40544ed816d07b200d44e280e30bae183c6fe897a82fb0f6451b817d1c820814050809513e207ac4c643d985f23ed2102c205200e095c4db80db24de08ec0108e610c0e4102102c17d1c82075c1ec86090c0e18c42f7820513e207ac4c6808706ae28d49188a3e840b05f472081d70886111c0b989db147e050423581a109ce081281ec23b20810f1630183c507b349cc80343c58042279c01a83d9136e036c936903d0baa0f1476bced7146d0f161ec89b701620f143018315061249c451c4ed7813e27121e2c3d9136e180c05885290a6a14bc2218521078a28e48128ed724e3414c51a43c587b226dc30186d7078a109c51e503d85f23ed49308a3e9f6b110c81e43d99f6a0f644f85251811e478a7dacfb513ce05bc4f380350042110c92885d505f249d281ed063207940e622184e708d628fa7dac09d13890f660788ee513ce49c41298fb507b228fa419c09f02350f6651e8a310a52125452089e70a6612742218ddb20c640e451b830d063227c40f98a3507b228e40ec83c306aa20ca7dacfb524a3038c4e24fb5804249b451f927704a628c4078803b047600d430f925113b604947da8115131949460c58447005601a492882f9146e175404d80a112f63d544f8526d82de27c49368a3ea4ef01842219275a0c628fa938c23b0c0649c21e2c3bf088611141e283c91472484451a527384ae08ec938d041136d49be01a803313ce095c4db4edb81623b6a936c44320722902861d0eb034201ba843c06b0886111482e9087146e0d748618a34a4d703a4101c09d04ea080a4c4c091013a2622714c4eb1c524712934c443088e05ec0b252679d22020a7b0cf61149d499617f8a4ea00f110c2239006a35346a44995263860a0dc292fc31924bd49860c59250a4bf062490b50eb888e43aa92ec97b066228da8c0c935230222ca1d8c44303160ec292dc17f02c5496608081cea4af3d0434d86ef1b7d08260bb809d041149561a082d485e7110c22283d505e53df61d692528d9714a429a8443088e09943658f7c9c1f1a9c7074a17814601a24f1c92905c223ba4d6c9e3142e08c44d65231888611149185253862242da778c00b2215114e2ac853f1de2114a64ec22f04623272313c1910c4d494618b9216a49f0e241f883e0a49b107c2de524b812e1f7a5d6cbad172a077456e4e81862a3a02900c4a71c793fce41281fd1001370e1138dc29b33147c29192449b1b48041be4b479b322d1c1ab8d8c9b3f2d0c1ae8d8a9b2714f47f94b4d9b3e364c1ab8b4ca4071354901524989c215ac8b4524791160a8c4175075805641d2060c0c1002204fa922c03b007e0f8a3b2c7650ed201a28aec06b22b9490e19883591efd47ae1228150a14b00fc8524f7b893e124c7bd51b98982167a6adc149237135366a68ba5073a356a8d5cf770dfd39de6d58e77213545ee0748e628b4f135c2d34f0d881a3aba73ac29b0a0938662a48e749b5b159470c415d82ba43ba34bc3831e19174621d91aa8a33160c2c786f10dd245ec9144517887612b434b8ec88a2317441474489891247aa284c5170a12144428c8daca42f110c2374f779d623d022d3c5a7242e14347bb52179c42141c2d34ffb854a3fea8e2c4a70b1d16562068594a1eb10ec2c18193238943c60c281409c33134470c447f870a105c2b0847e88070c842014f07a1e23c1c87a858ea35346a44464d4ba42e22125d1cba3073e352a920c391114148fe91f8886a47b48f4452523f872222b291ec39110fd48ee458839111153a0e01a8e82a47322ac0ca88289d6f171c75b42c7858e112291bce711d9148867879220a46b1b0c8a552338846461a918c30d05e147562c191d4a45f112c0d184eaa45b04a40cf4ff18ab23fc2755ceab1c2148ae24f834687e71084291851f07e6034c1ee5199814a07ac8cc42a9854e0aa443a500b8556402a8b5c419114145368a68eab9d5645aa70ec5570816387471052138dc645da8bfc1751dc1446637088fe9e171a3c7854dc99b9243ca74fc0dd1d3e033a80bc3e50dc13da688c8ef89eb3484c8e44f13895a155c73686ff0dfa1bec758869f0b9a45fc7894e5f87ca0d8c21b4ced81d2048c72f82789997155c8e48f5923e9054e80b8152965333b459481db199512062d585a909023da2914c19522e1489e28f8e569273102c2068938a44b0dd421b4e578b8e108c72b522388de140a1d1c383059210241d1522188d636a290fc2511249468e2b091a29feb0e0c2058ff4a43b02b41be425184a237028b7d16f09d11bde2b186f6a43706142395135a26a3826704916a9b83149428f8dc0a017283c8058daaa4333ba48b55217872222aa7f9c559094e3fca7f7c4a722be3fbc2c650f389aa10642d24401882e43cc200520d8642483290ac42320e5484e37f86fd1d621a7c9094f718aae3dc48e451c1a3824722909c557233d113635686ab0899484618582f29e97) (ReplayFast.packedGroup 6 0xd8c217417da2863d020b2c1651af20d5c6b9416586ba0d646b8413b85e6009c0b2817d1382024c09d898682fb05940be8987012a0b644e4417d82fa0bce179809902ca0dc404d816513910ec624d848d06990dc64e082d985b2274a109c1a103ae084a179c97102cb025c0b282f312fa0b644c042f385e605f44c842f382ca024416c817d13250b6618b86068597003c16542c7a2ca032a0b2c97502fa262205ac59f016a05941e886cb12ea0dc407183b105e641f42cf80b5058e3df4365897506e2038c16c832724a60e3c2fb81f7018625dc118902312e50bce2cf80b5058e3df40b283d10d9625d41b880e305b20c9c929838f05e50ec62cf80b5058e3df40b283d10d9625d41b880e305b20c9c929838f24c20bce4c0827ba0fa07de74285f71de201c20b2c6cb016a0b1c7be82d9093612341a5867b0762059452589fb03ee05dc5094165891a0ec433d80b5058e3df416c849b069611640b281f785e600dc17e827a82cb1b2c16380b5092a1274221844702d627b44d7816503ee058a13dc371016a0b1c929838f12f609ec4df42f386e202d41639253071e0c442cf8a4505e6261222cca4b076302d41d8867b0b3e0dc40718021016a0b1c929838f0622110c884846f02d605fc22c89e912de17e42eb899905fa282486989de93330dc405a82c724a60e3c4ee90d3140d25be307867b0b3e1f7c1b8467b8d96167c04f809d13ed0dc605a844308b202d41638f7d05b20c9c2cf86cb133a02744d3896f13520bf44cc83710cf6184c0204999816a0b1c7be844309ce11ac4d5496f8b3e1b2c05a82c71efa267404e82d9064e111c1e8896f135649844cf80e9024618347428077034206a487889988d9702d41638f7d05b20c4424d848d0d960d2c30389ab016a0b1c929838f1346178c2fc859f01c6030c4ec848d016a0b1c7be82d909361b2c1a59253085a0fdc73489ac934702d41638311091a3df416c849b0d960d2c3038327005a2604855813b1325261684989be8d970404365472b85fa3eba365c0a9088e3d5405a83d1058e0c442cf802d0d96268c8e98e7f132200ec01f89bb137a26e44c289b1136a0d5c119872a937b167c07180b5058e494c1c7907a9377167c4c880b5058e494c1c79093137526de17e8e60934702d41639253071e1b2c2cf80e3088e3d547be89a30186266e2fb89958c1a01024c1d08101851b2e05a82c71efa111c7aa89d101520f44188859f005a26a404f86cb007603cc1798e7f00d2269c4cf816b006e0bf48bd46cb8b3e02d41638f7d07a226a404f84471eaa26644ca89830d96268c4cf926902ea266c1228cec9307167c06e80b5058e3df41e889a901520b641938311005a474c73f803f134e0bf44c1496d888e27b47aa8ebc8bbf062c73342398a9a08e2163c0b5058e0c4c4f89216858f02d42228447005a0b1c01d801c858f02d44db830f216e14cc29083b7088a0b541e8849d088e0b1c2ef814501fe3dd22efc59f088602d418790251b9627844de902707a2260405a83d113b6167c0488445061e0b54193806b2156178c2ef85d70bd227540eb8082858f02d44db830f216e14cc29083b7018a02d41e8830f216e14cc29083b7088640946e589e1058e264c2cf8097003e110c05a830f204a372c813802d0072029c034816b13cd0b1e163896c92eb027404b897493cf26f473149e1a4ca29124dec0eb01ba26f24e3c3c71c0926de2cf89c7132202d44f889e71ec2264c52789e1006203ac011811b0c1e175c75e803d136d27a601b803513d127c602889b693cf111c0a149db8046007c4b949d582d6390475e4991813e26424c1c983134e26a41ab8eac93a3008401189989397045421849c7807226dc05a49c5949e411452249b7805a38c22cfc0b50b3e261c2228039005a38ba4d7c039005a126c2468445062203e416a8a17069526960c58df692d711641f1459f816a25ac2cf499794960d5c522498d848a40fa4b5c44308b2271c1ab835d13922744222830f05aa0c9c1e889712156178c2fc90b7071e25ac4cb8f8b021626ba4b5c3d112e2023c00f830f005a3df44e582ff13aa26bc870816b242e274a2cfc0b50886167c22c89c68b3f02d42cf896a92f7036c7e345f18c4a17c2303c4430c0d25ae22289c9061e0f4416a8971064e3dfa303c4f71bfd167e4e682fd0b3d0b6629984450a420b6416a8311076d167e2cf809512e201ac1988e8700e1167e24685210202167c4b587b30c0d25ae13d89af01fa265c04a88e3081610347c5917d06dd1d06122874087a31114187925484f700ec30340b5938a0f4451e89b7131a02d44d2809101fe03f450e897b04f601ac84385eb8bd601ba1e8c0b5134a03f44bd89b7131a25ac51d842707a228dc92e8a3506ae3dfa4dbc039016a40644d2496b9472271407580b5134a0b1c07f80fd131a28744bd809104f601ac81548bb8a5214cc318c03b007e0f7a304c05100a6485a21cc0311cc10f6645588bb05c222da163c039203109ee0d081ad0356276c87589f0840f027408c40b5938a02d404b809112f626340bec027027700e471840b582fa2814072811902fa28144b584390022276c8118a3e81671b742bb40118c1e18fc30686150bee039401081750462434c05e827b04f2001c00880b5016615742a085d7027604fc35084b10d460b1a0beca4102fa)))) (q (q (ReplayFast.packedGroup 6 0x12cc392854900aa016c193837d02be022c0f0898f0e6216320f0c0290522015c3f384b30e4a15f402a805b064e0df438781dd03c21cbc8db86e91f7a1d52397c29102be015402c821913e91c3e14880570fce12cc39291130ea9163675786e923aa1d52014c70f06ca12a402a805b05220c9c1be8725005200ac01685490e5e163c2c68733066632941198bae8e6700a4013802b14e608cc54a4731804e00b4598833314c11cbe1b284a909b23fb2396c1fd1cdd1c86253871f8546444a389c78505231c9414887930e1e1d2c0af87170e2615bc39c82a30e3d1c4e3bc84ad02be1c5c38991128e3f057c38b8f3d052e48dc3bc471385423ada387c0570f191c1e6788aad035a324a1b8c3711a4208cc5ce45c385221e4a0b2c16516622ccc1aa8b2e80af0a4402b85c50f25015e0af87170ef21c940af86c11d720a4402b805500b2016c2a687930e1204e43b987070b8642fc763851f0eca40443ac47078056016402d878508e607f464846df845e2dea33dc33119e918ae1108f7885231d2c2c48195054e1c943c482210aae468437d864505210dc611683708c0f0a5c2d345f98c561de22d3c2a7032a169a2d4c2a71e7916260af871687733824356439586ba3dfa1c9c4c909d50a16019897a82bf17e436f82850f12016402b805500b60ee40af85570cf61ba46d785a905421bbc34f86f11d620e5429e8f130876181c0d085890afe453c2bb839307323a4c10e911d0e1d0ee61dc83950c0e0a1492b871e87730a143c486df0aae0e5421d857f0c0e1c946df829b04e2087c8cb43958c0e1b7c14287890a7a155c1dc857f00ae00b402c87070cf61bbc34f82830f721d0c3978271053615ec31a8271043e0e5411b839d14051c1e3c486df00b2015c02a805b02be19ec3748daf24061eb233dc2850c0e12d43c4853d0e41181e3848ebf0f0a066436f82850f1214f4013802b0992129c30381cf206e07ec1498e288c0f17e4142878909861de48a6875887c713242538504850b1e3414286070e110a163c682850eb21dcc25f86df0ef21e242ab87250a9a12c421d83b9004e00b43a5819304420d3418d857f00ae015402c805b0eca1d7c1c184d51fb50a163c687790f1217e4164805900ae0f8c14280550cf61ce438381a104361c4c13887248e27009c015802d192a2acc0d48cde8e0f1b7c164802700560e443aa84c922661c240fd81990982073a33dcebf0e1217e41f182c900b2015c1428725005600b409c8c9504e21ce22fcc3b90bf10f8e1dc85f900b2015c02a805b02be0f8c3b9877900b2015c02a805b02be1ab4792869487c71f5c39987d1089a04e4303871287731b7c02b8055005200b402c805b07c61e6c3968731077219ec39a87d902721d5c125874702be1c1c4b983b48e0f00a4015802d12ea0ed233dc73107c612dc1dc853b0f361c843748daf0cf61c1a390cdbf0b1e0a6439047078dbe06842bf873d09aa0c7471687530f86064c38385168e7b1b7c02b8055002a016402d875104961cf40af909b1cda1eba1dcc3b90ee61cb436f879b07c61db420b8ea70f190ee6014802d07120fc41dc473f9b0a2b341998da68e631cb41f186df0b42016402d87091d7e172c239832700aa016c1be87308e5b00a401683b507ca15441dd837f2202493c3cd87730ef21e1429f843b0dbe155c2bf805700aa016402d8ccb23ea057c20b86db0e5a3f5439f47a5882e39123cdc7d70cf61f241f186df005200b43cd87e90aa244041dd892b0fa20dfc264831f082e1e8e34886428f370f8c25786df0a8a1e6c75f87130cf61f242b087b109aa106c73a87328f3719ec3e487a707c61b7c00a805900b624ac23987b105de0c741b28fd11e0a1f823cbc31f081a3be21f1c6df0052009c016805900b61e5c1f187a48f2f1b7c3cb87a30b42015c02a8029004e00b402c805b076a0d24763867b085a109c23987c30f9a36a23cbc6df0052009c016805900b61e5c1f1c3b506923b1c33d842d084e11cc6d485a107c51e5e36f855712fa0f941f887970db647d23cbc79b0dbe36bc71687968e63009c0168acd1b0a0cb46d0470f8fc61c3c3988139231925f6014802d07691cd62a8873492ef1354282497592ea329c65b832d084e32c24bac02b005a0ccc1988ca9084e32924b9c027005600b454b8a9315320cac2138a948fbb10ec74a46df8dbe1f743c949718a7e131c7ef47dd8f4e48ca3e9c4a70b251f0619690aa8f6b30841198c4a8f5714dc1dd47a7805200b43c0c51f0a560eea36fc7930f0217e43c4874b0dbe0e4439c47818f12171c3c285f9002a1d2c1c88739055a107c3b6909b0ebe1a1c3c045f980b6015c02c80550ec917ae035808f0bd6478a1f1c7a70f69057e2fc80690f56104c00a82ab01aa0a1c2ba826504c214dc0af82f107c50e362ba80d507ba0e3429b91548f5717e40348413055a1f043d387ab0fa51f363ee841b0f591f0620982ad0f8106be7a08295035d1f063d387c08f6b1f043d5c41b0f551e9e3d384170f691e9e3e684190f4d1ed620a87b492df486435446cb859236da33dc029005a0fc41da4607853a066426090368bf300e401d84130556045a2cfc0a71bf51276053837c88b305fc1869050860f0c1c88b442f812a429a1e8d005074e0ebc29c437184622e9a179c4c9095a155c72c86ff21623dc47588fe885b3) (q (ReplayFast.packedGroup 6 0x33944dbc17102ee32f24dacc3702e2315a4d8ca8302e22a1a4d7c0f30f5d21c61188f55160d204e4278871054e204a006c1db001926b67a5806e935303942ec49a797322e845bb81a717190b8e1ae82e29347268c4d38ac906562b0a4d3c32d0662360a4d1cd7d158e0ccc6cd499f969a0d641aa8b3c8eb32b741ab8bb88e0f1c1c54e87588cef0b4400e43cb870a0f2c71242bd857a1e321f7c0e1078e0fba009c03900250b8e04782e28ceb06040dd821a86df0cac180809b06de19dc33a86571d0a37ac834499d85fa41da4ccc5250a6e0eca4c8c38f075a30bc61a82b720f1030607282310181263e8628fd289ef03ac74741ed815a13dc18b837c8363049c0f6803d0626400c0d887790d5d262604f83310ea6182c30686011d0a3e0c8144987816240a24c2c57d235925f607280e916a1213606e8962908b2114111884c92f70294034497585863f4c05a8ec292a700f40bf806890ef03a405e412b82560512439c19323b91d7e3af8872906f133426584c7106d21ce64d81a9157521be0128023003e2a4a428c01b045120a65d582311a55087e428821f10ed1fbe2a482970ded1d2e15387248e33108421947158a720ecc16180b48d033f3c34a457b84e215742bd464b84421f722f7d1f3076d0ce643788730a9e254a16cc2d911e2103446742d98816103c46941a7834e08b43f842898bde3a6a0d2c0b12085068e14b828882fb129429f843b0e321c5440f84cb02fa20c42bf8557104a0c8487984190dfe332c7b88eb10d4e1aec076844908963eec1c9830302e6068c1b48ee282fb171441281a5103a12942c0881f0642132c4088e2b08760a7440d87ef032605f20d2c827094a160421d831f034a10242068821105e3ffc40887ef10363d040c986a30d6a132c40f41a5904e14fc0d2882f1e1a1bc4353874b103d069641382d910421294273853f1c1a13043f782150c96104c0d283390cdb0d9440f43398aa20c7c33682c307660dfc1ff86951d623d0440841a588260c7c25285810876109c1f88823070a0ffc40f869509960d9489d8d03034a0ce2325c82705b2208418f843307e2208c4b988311e1e207c414841506ca119a16cc31f094a14fc1c1864b05921a04209866d07ca0b624b9c31f0992190c7b486fe8c0b0aa440c82a510350a360c991f90c920a32163c8d703fa2072006c16f0c0a17b4041800b001a0b1a4b1c08f1d224942326c2a71e9d00ae2058321005644fc23d864c8fd3122c2dc464181da19023f3c31f1e1a10347fb47e3863e3be23f0c4cf0c851f66187837c8faf060c13e47d186f610da3e7c37b0422140a3e6c6ed1c6638b23e4c2a11e7904a600d8129226e0b52001c00b0006025479180848f8f227c14b88528f8709147a847b9a07608cc30b85fb00e119be2b282e109a2105419083850cde0d7a009c0131d011ec60098e308f5f004c85247ad8026370a113c013044d1e9e009912a8f37004c74c47938026374a3c6c0131ebd1e260098ed48f0b004c7694779802638da10bc013042d1dce0098de68edb004c6ef401d80260072034c01300d11d9607089c68cf71d9433d8d03065a33da33dc3330cf51d965548aa706562a923afc1ab034e2a523accabf035232823abc533228202d2389d1ef0e261b6a0b1c4e509c2058a3aac013062a39ca08ec57d02391afe25886be8d0b00dc34246978b021a5a2f7c2470bdd01ce0b9807283ef025c0fb4753812e443228bc57d0a2d1d460118e82866f12bc19b474b894a452a200c56108011d1e2c092288e87151c7fa4239896208e2217c031085d06be0c981ae8747152c1d1473d8a7a3fba319c2950c6501c606d80708e7305b485447358ada4932399c3af22051afe2a186be8e63157c8dd45158a861452397c57d22e518ce2a686328e4b152487b47178b0245c2389c5431fa91c3e01290648e1300f450046f58572428228ec5c70a391bae748905c817b05dc8254071816202f2013c32d0012178c0388005001e009a342c09f136d0b8e06d80b107920b8c81942898b9a19141108fbd08f60a221e6c385079a3cbc33886848ae315c48b446b1873e02c406d8f9687bf147c29183de8d57303c1ab8c148cc700fc01c8c7715fe0d5c637464b8d5a1aac70845ef83b205bc302413d8026423a039c1a900e6003409e42e38bde198c042800f05c509e6072823104f117e60c1902108e6418c26d815c8b870c04012809f01d217522c6c3ad01ee443a2c4c5730aea14ac28f8dcb05ea0c2c1d944fb80c2017c23844678ab6132c17084510d620d7a202c2611e6a0992178c5570abe258a148c53d0a921baa0f0c3011ae9074618783b482cb03b40508e0482bf03740748ae480b7038406640598c96384c2e786f5080a11e42c940578982072c0e881290285015657b8c2d03b630ea016c01300763aa2015c54708163aec891402988ce13ea013c025065a00561808ef68027015c3c680130eb20054384815f0e2e1c942fc8712802b057c02a805905220864013802b09863dec0e740138ebe16242e187250522015c01487e70a9207842c682a10026005420f87c7240e1f3a00ac05500b60a44193837d0b86057c0458027002a00b47d182f102ca0cb4531835514bd004e15085c302be004c00a805900b60d641ab81e308463e8c0b182f119a51636014870e83c30a4402b80290fce) (ReplayFast.packedGroup 6 0x17be2f7820b23392a661578228849b093413f4a97860e00cc4f68b91170a2e2c5c683c905fa027c3b58e9f23f6241a4f6cf8b016217d47008601013e1b5c67e83c91a0909a67c68117058602d42e28aa90bfa161c1c784e70b6a16c454b85390f4e1e1402f808d1e0648cc157811b0452183409785f704d228f45a98b571d463b62134c5fd0f0a023402f8f03023618342fb861124661e9c1c78f8b134e3c0c273867f08ca11c457a89ed058e09a45b94a3d9532030a4b5c56d1f4625aa2fec0e3147910462738429082217f47d1846a92eb08c44dd45fd87560e942c385b1055e25d2208c3ad074a0c441d5841107e20fdc2168429154e07ec16180b50b0e17f413f828704aa11b40c18101219517f61d683a506220eac20883f107ee10b42148aa700f20e3c273886910a23e8c6e581011526028476e8bd116d6319c62e82430bf9214618883a5075610a44284aa78b8a139c5548aa7202601fa554d02f053e1e12553cf8d136a07ec1c78df910a23e8c6e58a9290a30b0c05a85870b6a16c429c82d52322214254bc5c5053d2a4e5538c7893f716bc7c849b5814227ea208c31109ce10440b583f7050e21a40548c471876413c0ba8c1e90d305ac4fb89b488230c441d6838f09ce10441f883f7085a17144348b63178e310c14282fd060e3102434c0a921da2a5c56a878503422e0c434897d831227da434c0a915aa0e3c22f8dcb154d1d461428b648c9f193c5a88a9912fa2a4a327c0df050a2d7c554875116c1104621683ab06220e941d6838f07ee17144348b63188a2f1c6218f8b06da17fc327841102021f1c61e4869811a139c8768a971cd22b543c281a10bde082c0458b83012a0db41b4886915c2416a5c1cbd116d6317461387b918652cce0048b33001d2c4e0b98177162632625b8c01b05dd2d760358dfd24ce18340fe901e801f00942eb85e3066641a40078ef696ab00cc5f84a85961e341a509ca85187e2f1c6f88a1318852cce2f18fac965f33e417d8cfe94f72c3c5c98285165e29ea598cb1316112cbe142802717dd2ade55b8c56954f26e417e8c70888f2a9c5ce4145825605142238538834f32ac0d38d4e9627380c4db4b0f860233e2584c17519212c1e1808e6295ff30940d38c5a95f72dd40d38b9e95eb0e3c62b809f156f2e745368ab6954f027c8498bec93b3161c87689d9074e2a9c0824af3845a3a8c4324aed8b0e1abc16a8aed0942006c0bd816295db161c35782d5094221442da826095c700dc01a8be8953700d40188ae2950337c44dc40458092011404f8175197232ac8418a9a81372a04612809b004d2ba60ba8c2893b327640c091a702852a9662b8ae715492a2e0198a8a95cf037c5eb4aa590de0d8c52d8df10bae178c5524ae195e608b457c4ad5807a05ec03449ed86020bf44f68bb295332a645ed823317e92b267a68a80958f0d8c6f882fd0cfe31c23dac7b5045e08c46114ac3973a05d45bd4aa99bc62d941168b5e94f329e41b38aa904622ae48ae8b2495532a6c8ae8b0894f329e45548ab7a0f62ffa554c17504de40fc5f24a7980420a1453c823117f62b9453e90ad00623a72553c1bb053d29e6142802114f22b845f18331006207dc2ea45e597ae3e2c2fd85e5154b31fc58090ad151d2a7664c822f193d2a66117823117b9298e5e28bc9045a2f2a4dac16b14c626d254bc1c1053d2a4e1428a83151700c456f4a83804240d24d8c1e30bd51f0e5388ad517621966035905c859729b406185fb15060b2c6198bd10f863142165c6590bca0c0485382cb13612a0e5e78c4d0f8630ba53bc2f5058129b607280e301b62f22509c0df004d27265818a9100d6284a4bdcbcf1516272457d432d807225ea165c32d0596425a531c03d00d1298618a837c8bdf0eec2f790c900d1297e6d082fd1b29287650e8097013e2a9a50eca850136310a047ca1d15ea023c5424a5b94b6297c04d809514b1297e546808f15f9296e04b809f0122298252bc983013e02445878b1f0f862ba24edcb8f171a29b45b18b9116a626241e489db171529065c78b8d14da2d8c5688b910662422a51fca7717a6490c5ea4a3d81d203745aa4a318562045a330cb8f171a2d4c5c88b89171628c419583c90cc128ee01c80a300d128e67b38f65162528de6238983172528d652b8ae9212a2bb2518cb9115a20d745c54a1d812e024452d49ad972a2fcc55689ad00d62c5a35ec8ab11421bb445245458a8a43e202cc889126223644578913105a1af420680588c0b18148d44a17894e14f47144a1395222dc44d68bd894133b242a28f6a940f108c21a4a0583fa20b2501c71b03fa1c32500cb99156e2c7c4e48bf893f7024c57e42c7858e1fe41b287fa858f139c0fe866d058d27de238924900d127d61a08fd293e302846028a7f03560f124f6c67f176d0f1653f83c51835279e04e8bbf16ba29d45bd833113ce17843a949e99776424c60b428997762dbc5ae8b831756028414449e7835201da4f0c03115cd179e54780990bcd277e049809914b1277604681188bcf30a45eb8a8f02e606a42f38284876b0ed41c5901c93b719fc17782bf077527568c3808a8ecb00cc3b249c1813a27024e8c80303fa209a4e4c06b135927060498b02937b027404c8a869307038c4c149bb81ca3ec406149b996de0a145eb49b7936e26e40b78cc69373))) (q (q (ReplayFast.packedGroup 6 0x37e40e5817918ae31fc0198ae715fe003c547404589ce110c23589d2800b005421680af075a21bc1d383af07ea0fc41c784e721d204bc165810d14b60bd402283671af6048c3068005009221448378ac4800b18343078e85000a057e0cf85d6808b21bc0af82f7008a34bc5928ab9211a350a0afc0dd01d2057c5fb8a7d211a2ff217bc2af0b5e37640e042cb815e0eb427383f521d210b46f883a7075e00541c7812f080a043452d80c318ea2a346288bd118d6037c1998b3281872a2c55240af8b8a0fd42168015071e139c082829f03420bdc0578285059611cc866845902d61d5c061810d050a17f4500811b0c1a17dc3e18b8d14e62d7456b47c39f16434c5f040c3871e04342fe81c10236182c30686110bd217dc85387c31f16030c5fb823117bd1d5e1f8867e8bcb17f453d89e70246417c30681f786d607da165c38f021a0b2c14289e8859717f416589e714810b2e1428a7913050a1604e8a1c815f04340574099943a028404c8a8c815f06841fa83f707e20e3c27380af10d2179486684590cfe21c41428b6b16d229a45b6908d159d0a165458a5b12f60b2c7c58285159217ec1808f870c2e31442f98c2685ef171400a8105053e06843ab85b507ea10b41f88587071e139c08681c30366296c25090e90bca269c17b8ded1dfd00160198031000a28d217bc4e721d2043452d829f03420bdc4f485fd023618341578e850bee37641e287511f162b0a4d3c5fd09ce43a42d88587071e3e44576832702361834742807703ee29d22f2c38f0bc9263652d84e708d6101454045e596de179463c42a3905a0a8c45741f78bee07dc7c58a7e8bcf0084011801f14d5096e6148c57188e2dbc11885e6845337e450e8a13187504be22f8ddd025e096c114472192fa0d9443d88ed10aa1c84450497d903a236c43c889f0e42214a02cc90712260e1402c487197a228fc56f41e185fa0782428cd3f02ea32e23abc5210ead193e3278bd68f571eac6928c09048a333a3d5c7ab17f209045f547ab8486091c661464f8486091c61644398a4a1eaa217c49324551016273846b15d2315a1b3c0dd01d22fe2098c56f08090056214801504fe01ec094c2af022d01ee2b78660802b04a409880fd0f020fc41fb842d07ea1984273810101fa01ec03e801514620854095836700d227dc501843886cf17f408d860d0bee0e3c1b3842f030a400c438442f8c9e269a1b3c16b0bfa046c30685f70c220e3c42889532006193c217836690a305ac2fe811b0c1a17dc308838f0382429c1b3818510e10d9e3278b8915f62e5a00ac4e7020243f407e807b00fa0c9c1c78a8b10d228c410a85ef031a254c4fb818506ce3d8c76c90cd1d460bbc6f18c5d18b60ad4536801483ab027c01980dd214e0752098c129026203f43c08661814627520cfc2fb1b1105e65e78bd314c60cac429413187ea04a409883f107ee10b40cf80fd0bfa04ac08d810109ce05e477e860d0bee182c30e8611071e404c4fb816b030a193c235844f038219848538b7f16ee2d6c7c08b988cc32e5c5ac8b7d1f022dd20bcc0fd020219842fe812b023618342fb8611071e214403c8871007a01a40b581790c9e2ecc4f4842f885e2b6a438c5fd08be26dc17a826913d2046c30890a70b5e00845d9485181fa17f4095811b0c1a17dc080838f10a2400c32789a714620b1a428c10101fa1e1402f85fd0256046c30685f7071e117c4db82f504d2051c2fe8f630c9e16bc4d346618bfa04ac08d860d0bee18441c784e70872214403c89f702d606143278b8915a210bc5c6464f9f1628f221cc5fd023618441c78a851a0e111c3278e031ec62c5458484388c9f17f422f89b705ea09a433080210b5d067e0948131085a0fdc0cf436798762f1c615898d16c5067e1c780fd0bde063408084e710e2068403c886912a627dc0c28b83033e193c1b583671199067e0808c4d17920c040cf4871871e17bc0c684e710a3404c3c241c180662a6a0c6cdf11bf226e2098c11709ce10b40948131036a07141f883f7038202a456a84e712fa117c17a826901fa17f48768f630b6a161c1c782b11c2e01440b587b109420c9400d85af0ea202440c68a5715ad1d467b1826913d216be04f811b0c1e18442eb868503c10d16012809f160d09a60198ae2849b0d7469941c18152139c094813107ee2b540e081a10b6210b4876838f10d203f45c191871c2e06246f88bd7033e0254580419f81fa193c3a841318b62461c10a4129885204a2095c09d147104a613482d100f60eac18883a5025203e409582c3016a161c2d8824d0a7104a613482d1068a0cf403e82c3016a0eac18883a50b0e139c1fb81311f4611ac08b8039033e28ec094801c831b027c0488ad710e22c7a095c27f050e1dcc2b7826b00a2089a094c5af031a04ac4fd81288b5f0b0c05a8587025e04b47c885af226d067e0f38214826301f416180b50b0e16d42d891370a7204c4158819e8bdf26d451c441190ba44cc431426982020fc42148851075a0e9418883ab082210b4134807903420fdc16180b50b0e0e3c54b85ef154e17f4020860d1f1e46742fb82bb00d2075c272819902d6128410181c9147a2d4a54bc10107e210a442883ad074a0c441d58411085a09a403c81a107ee0e3c06e85ef154e2a5c7c7919d00d2075c0b58202954f09fc1438f6f08d9) (ReplayFast.packedGroup 6 0x10e407984e703f6085406b802704c6052456a8079020a0a4c27586c70d8a386c32285cd033a069c0bc851b235d009e273821503f603cc1f280d704c6052456a8079020a0a4c27586c70d8a386c32285cd028206ac110828f032a20f44208453107d00562e284e7000a07047d1846b07e200140e082c3016a0eac1d283ad01e6161c1c7842d03ee075400a80d7047615bc29c825d1aae07e46598bbb19ae34ec0b689ba802b07dc0e58fa3058602d42c3838f05260a7c06b81a10ade11b42478539093213140808107043a09740e7893f14b600540fd84ed0d8e1b1434d8e1b0c8a17340138983177507de16180b50076161c16880d70ade0786113853883ab001407981c11f460b0c1d583a5075a072c0ea81e101ae11b441b90cb03f607dc20881f986e21b7c64c41f7871e07dc62f8ba7013e260a0fbc371193d07867d181cb03aa0b0c05a85870526035c2b7846d091e14e424c84c5043a24fc08081cf03f613ac36386c50d36386c32285cd004e219450b8862804f050401391af115622f437688b883ab139c10a829f03a63a8c76c8c9115e633920e9c4e7042a0b1c67741cb855a035a0e0c0f307e23eda0d5c8ab1dbe22f20d3c179033a0654147850d10ca214c3f3885a833b22ac76f884e82f320547648816828315248e24027907a153485a401598662a3463389b115f9002601b803500622c32002c005001203e40c18286801310a4002801507ca139c0a081791f46067c7018261004e03dc1f8842d07ea067407f80090f5621fc44288891106367460b855b079225c2004c38f1c0626dc0d3822901320024091860d1d0a27c40198345158236046a781ab06623cc2004c38f1c0626dc0d3822901320d242e28b0f0cf6236c08d87c70c1e002467441a7813237c45eb8033038106760c0832d022d02be5eb8331015d009e0a0800509ce05e47d1819f1c0600541c7819d07e210b41fa81050f02170427282f504d2057c0d389b70132009c2fe8e62834f06ec10a419f863239720bcc005002a161c2d8819f075e0e9c0a281a703a605e429c41c198ae31fc5eb80df151e003c63641a781fe067e0a08005002a139c1f8842d07ea1714082921b033a0a7c70181bb01320e3c0c689b708be17f4086811b0382183c17a815f0bad06760108025003e29c20a0c005002a0e3c27383ad074a413c0828141033a3e8c4b58dcb1c0626dc2168099033e17f4091860d13d2069c14481f720bd069e5c989ed17e1067e04c8a92833b0b0c05a80050b0e16c47c88179855e41aa0a0c2c3016a161c33a81bb030202948018141042a3c0c0ce84e51f2216c40fc4099850a0262002c4290009057e0f08d8905f635ea097cc6d18fe2a3c5eb8c571bde037c599409b806e2782022ca6d16a2037c5b24005800a011413f902f055a4672022c005055e09fa013c099150100461d783a704a9001600a842d00220d24437804509ce00147d1846b0b8a0e3c04d81cb025e08a414280c3004e0bdc6bd875f0246200c38587f90c220b1473040c389ce11ac1654027850a0e3c01382850236183474281cb10de0dac4f881d5034d026e02284e7000a3e8c235842d002a0e3c04d8285018603fc4f440c3802a10b402280051f46004404d828509ce11ac1c780ff08721e042f282650b8205ac4db84e502cd026e273846b071e03fc12d4011808a00147d185c507ea10b41f88015075a0eac6e58105071e179c273846b04b617f41428123013618342fb8e850c220a7c46181a100221a145618f8b078900461c7825b050a17f409180c3156e279c6568a430021030e1c7825b050a17f409189db088e32344f980108137139c23589e8808b0fdc1fa8005008a045c196820b1d11011600a83f1085a0fd42e28005008a026c43784e71f4611ac11480c31a7635ec08b86cd233205ac17a826902f2025c08d815f0c1d05e614f8abb15e62a52061c4e71f4611ac114886f022e1b348cc816b05ea09a42d7409b808a139c0028fa308d610b4202801507ea0fdc1f88367013631e40cf80c28137139c7d1846b1be20d2410a82ad18f2139c2358c57042a075c20280c315ce466417a8179071e139c235840517ae00cc437809b0baa176c02586550c4a199c1b6864f0e722644618436d98ca31a48368c6282f3139c235836d06d205e4327888e86cf01140028fa30b8a0fd421683f7002a0e3c082898d053e067e052832d0416022a022c00507ea00541d6810509ce1714216829f038606cc0228f9905a21704384852d003a04cc823811682f331946348bcd151202be1e48de4808b0b0c05a85870d5e2bb44fd84a0800b17141fa842d07e2005427380af075e0e9c1d68005008a067c23590cd02f2377217bcceb191e2bcc670419f81fe08a4150819f05972c4c1658ce4833f072c1428349127e21bc1b38d7b06d61d7c0cf82f7058a200a1b5ca8516aa398a1b3c285069224fc22c83670c662a141b582f68c67072c1428349127e21bc0cf867b0ff111661c780279a5e0c04013436783960d9c5428301034d0d9e142886f0176398c393877b0c661d3217bc203113e214c88988da85972c4c598422981ba03a45ff4027804e2ae20cfc2031cc61d3439391130f1d01160028015085a02bc1d683a7075e16c41fa83f10b0e0e3c27380450a7203fc09790cd02f32dc454c412f81320d241148df118f2)) (q (ReplayFast.packedGroup 6 0x229a105c20b186e311c0ed8b0083f30d7459f41c1862a0d220dcc1b9038107a65488c81066231ea0f2c091012e299a0e4c2451821070e75181c910c900366248b0303862f640068c38838731645ec82451871026e1a484bf01360d2a0b0c12d02c104762a3811c837307a45c2822d16e5069604e89de831b122c8fb412b825617ba0b1c299115500462c3827f0ade00442dd412985b223ec46d84091229049e6868b95073e33ea004c003224a000c163834500c2049c0798069062210b421480090252035c10b807f091e44ba094c5c500120632093c0090006018427382c70b8a10a409482ef021a46447d182c505a2051c0dc81268253139c0018129058e3d0a0a1c84b10ae210c1c8886282530024001806109ce0b1c10d83450b8a10b4214858707ca0bbc3d88117146204a415082c502c6059c02281c300fe04040a1812b023618342fb84e7034a3b640e58ff30a7a07e402c85771b261b8c205862d10fa1ff40f28820834b2e4c5f88cef034a33920e1c5c5031b0a7c082415f81be057a0a1c5ef031a050c916913683730a7c0dc41b3891a126c1a34009836601f400441b7a47623ea02ccd4b11e900260d980fd0006002402c82af0589016600184e7058e3d0c00180090b62171402c858707ca154c0db84430d4a41fc00d82bf153214e20dbc1c3036e0dc409341f98ab615742ac8892824f217c42a812710c507de4be87210cd9050e4db804516de17bc63c8ac7028200840a140098006171421482c70366016427383e51f46002416282ad08da385c8658135038606de0db855b0ab2240a004c4e7000610a47d182d10b8a06cc02c83e5001219842aa81c3036e0dc442f8855024f216434388568013000c21484e703660164163811701e6085c1fc84e50622385c0048127219507a60e08233045e3222004c009022d07860798116838724c447c88d91d5624720d9c003224a06ca0dbc1d3123e2404479896f11a906ce02c810482bf0914006414396de2f5c0198eda815f07a410c40598006139c02c844305a2040407f80590852110c2229211016a10b44d58a55130229445258a4506aa0dba02cc0ff0202000c216805906920c441a481f701370c8c16b405980060b1c2738f430852000c1638e0b00b206ec27382c1055a0a240e1858703661394250836b008a139c00182c1085210b40d09233146215ac82381c704d2057c057809b013e096a04dc5e71cc6046c56188510c1a3a1404d83c5182d026e08d860d0bee182c30080b1019601c4868826f1a5d0266019809a80b30bdc00182c7085201640798fb701ae085c14381e1024e002202cc14305ee000c163806108520a4c2c382ef036e46441b3842d013210b4001842900c20bbc8c882c5031a011416385c50342071c02c808b03ae0b2c10181f880b301140c685c51462059c4db80590ea1050e0018143033906365b78c7f031a0e7c6364143858e050c00d832486d70c4489442c780ce0b1a1b3c56b2466058a1a2c053009e0fe217bc003231101664be8059247a25bc91d42ef89ca16d48ce406180c201741fc42d1863211c4163c06307f10b1607c8f451d9d0b067ca8f4907f10a2607980d682c73c04352845f05de006c0b04127824e058a142c1c31c0d07160c4832c836b06d40e284a084b7025c562424789223c82057cc83151e31e463f80af18e102ce2a186cf0165085e8c880d6808b17f4022420b951e17ac58041c786160bd20dbc1b7038d07e66728c91172608c40bc41f789860d2a0f0d191091e3ad20bcc85d02f2214a0eac1932061073e0e7880883a7129429f8fc523e905f60be8826839f1fd450587f68397281440441c99d460a5440541c1991633741188b8683730dc454e8b7a835720a465141a797ea344c1238cc0833f07240dc419d8922459a0bcc86510aa21642a2885a828b129c252891e803b00740fe88088263153422491df0d45039615682af026100760fe87f5100a39543fb401592322404472866f121900161ae90ce8007000c0028fab01e6161c1f883f5085209fc84f8287049e15bc129846d08be060c24c849505ea04cc7c8846d092e00ec00e82170581000e21483f1000a000c0798fb680070fc427380151f46067c00183ad1c060e9c002803b23c215bc2368263092e186403382f50582089a013cecd11d900267d180f30076035c2b7846d04c6089c24b85371da229da001c015000a03cc1f880031c0610e43c0826301ad000e1f8800501e6035c00a8e0307e200141d58fa31b960e942e2842d0b0e0e3c273856f13b2051408381a1000631e40958bbb1682038c700811b0016182c2f48d07010635a40ec8cd6800726dc7b2800300122b6c01080e3023618443428b3a801300245ce80e917562e4c0ee8202801300840718e010236002c30886eb0d0a3642001cf65001226dc5b78c57158e008407289a90baa2a0c2eb800b1d0a08bc2f6806f000629640808af88007002c82a800306b231ba00ac0150382001200ac4e71f4611ac01383a7075e00547d1800501e600ec2c383f107ea035c2b7846d092e125417a82c103c105063da8b5f16ca08b45b34027802a1e042e084e5098a125c2458fa3000a0e3c27383f1085a0fd42e28347004e05040ce829f0f0a023451b8ed91d4605e20cec29f03f205e60e98d568283170424c848b24b2432a013c93f0f02) (ReplayFast.packedGroup 6 0x129400e4395870a0e522d7c85711f209c443e459d91c60d944694545a392151448945538aa6106420b89468aa7252c20d89568a8b471c8e489068a6b14d420c841711c114d68f688e284d709ac132902d0ee514c642d888104e2244a1b4c56106d1149e265916e86c3134417086710d660d846ad8dac86d3158c1b444bf89ae12fa290c88111e20e44489450d82fa20aa280c1fd104505f60be882c89f7173c380920289d712ac29f922f06e11396152887a898712e42e4859885ab10f416a44bf8ac2105c6b6449d81ae045a24dc41719951246467839110f1114629e857686d3155c44a43518ac2159449442df9b56124450741b7854a22020cbc1b7126105362ab91a081db10f42be84a70a7a15648e28a170de21bbc35986a70d3e457c22884e922b615dc0b782df06d20d4407685db0d7638143128195032e0e440a640b3844202ca115c69f0a86129411587dc893319e4274448d891a101a24ac38b1e3912460648f52891f152423f448d8b061a6222fc52908bd11c67648e7d0b1d11b6253853d0992471428286f10dde1acc34f86d5078615da235c54913090d161a285008583137c106911e82bf0a9c16086d88127024c0af4447888e39e21f0d0d707c1117e29085350a661c5222cc909114a0a5c42c44538922125c27f44498cfe37b482442d189760b42223c493093213fa222c66524c50b162228d4c843f0b1410f444597460e641cd8b9e88731524110851088230e7c5de44058a4e14c4132434da1aa3cc2123c52b0765066e26182471c9e0d340cd867687df02ac03f42ad896a0ab21e2d22d09410ebe2ab8fbf0af10e5626487a286fb10ec2c18221226236da1bbc5830c950dc621d84a51b690dbe24884970a010db61b5892a84eb24ac443827110c1092e8d488a71102092c48942098412027413a434589b60d14911436ba47e23da1b3c0f91cd10d2e59a82fb16750d1e25a81930a210d1618c83150a05070618881c0864b02d417d8a4485ef22b4505888685e721ec13888548423384c85c420f841e084403442d988160b2a16ac57f0abe3bac73642d19f3213fa165ce3b0b221ba43478daf0dcd0b161118221108d0b066dd864c857f08842af82a70c9a36ec13942ad895a200a146cdb10b3109e61a58323224109a659681d903ba2c42114cdc524a108667468986842f197c17340cd8c1618343008e851f06033204dc09b069102be0bd80ae841712b4504420385fe0fba0fcc17504f107de0c2898e838705b486e41bf899a3f020c6ce6b1b19060629f86d082d31a6c8de41338a860bca097c53d2389026e188809b231100768a3844a8023004400e8945117e092c44b401d929e2582008c94d12b210544af400f974a2e6c1168b78801b12942558802801300340048423001e139c7cd82c0801b004400684e70012108c00e800e818741cc8f0401d875a05a40c685b90a5a0fd407b8435015a2b547cd82150432130c02881810265003e0048423001a03dc00781be802b166c2ce851f0fd1003e007801181fa0032007c00d0012108c83991e1075a0e3c78781c707ca139c008848b0b7e09fc007832708d612fc1a484c301860d8c14f810d042e023c0e1812f1aa6353c114870e801f0034004800f01fe3932007c009084641cc006827f0022122c2df91e11f360eb41c78f0f038e0f9427380ff021a0264047897d03ee085c4d1831506fa017c27d8167136e00540d0820b045201043068e851b4e0514007801d14ca076c54f401d866601bc0358b34801f2cbc555800f19f100560e18d5f028a0074551833319d1004600683ad0022063410140118012108c00685b90a52004400a4133869a127c0998778802b108c00485bf03f20a8400683ad09ce3c3c1d7846b0b3241cc8f08f9b106e0e3c0e383e5018604340478203064e0d341a4812f0636091c1b18041042e005430681c308763a1455e828d1e61080e00484231e1e00341d684e7075e11ac2cc90731f361cfc4be41f981fe00320d2c315093905e60fc8d86828b2094206882e8263267c6cf8b4c801b04c40048145001a01f4715842309ce3c3c23583e5086a0d8c10b81c31ac90516080800c82630024211800d028a04c42738202828b0024211800d0262139c1fa8178826302ac21a400d801a002421190730511003600484231f36139c787813108d60c9c00681c71d1204342738b4f24422b341ca8d94801b00242118f9b02623c3c21a83770116071c8398145058e06fc8f3816701b200320a2c42300123e6c0988f0f020a10d41bb919d054220dc1b1829320e60f948008145034a085a101c1bf22ea10d20bcc37d086905a621a83f5243904c600484230262139c0308a61086904c60828423001204c43c0907305123c3c0e38f9b0b7a0434273827f008a0ab418a837d243a017c0b3800c82630024211907305120eac1888f0f038e3e6c273827f008a04c42cc82d50916130400d85bf042a05a4086800d811e139c235800d0236182c5a78acd1b2a36a42f48268826300242119073051209fc18882c31e1e0a4c1c78f9b07ca139c14f81a1055a0d8c1be921d014e017c04684fb022e059c15089b7127e01144e489ad040605e400a8131042d0ab60048a0684d30d7484441c98392335212dc3551339069627486c50c8a173414586f91091023e0d2808e842f22ac45088a50cde))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac43384230a96171c4308003069a21642b6810907b90d36211854b0b8e2184001843106c606bc43284a710c614f442d857d070a156c42a84cb06421054903846710a6217c7d182a1055e0ac442588431022088c0ca85191fb63a847b9854d139e01f41f4834d12fd152e211885b1e1e3754796843510be0f9442c83630cde2152275c86310b6155c27590f310a913ae2758861035e219429e885b0dfe1bec75885cd1e1a214c42e8ec9095a0a4c3648ea289d706bc432853d0aae168442d84e7094e13242e584eb0dfe1bf4353869f09d2397c2bb44eb9cb2471c2098f2d10b106be0d79101088619b4275843106c6218c43388611ffe1fc42558fbb10aa16f433c44eb90c606bc8808861088619b443384c91ffe1fc420984212392216442a885b0dfe0c8475886a709d621720d7c8570cf6171421181af002a3c3c90a885d10b62044149885f108610ec2a585810706212c2b38e510446373a33dc86710ae216c1c1867b0b921b0442a85bd10ba1fc426a8321109643d42e784068cf7219c431885710c2216c42a85bd04e63d6442e46799c4e480a33bc4430cdb17146ea4669882a23ba1d1c6ad0d2619f422682330745199e20788f0837b02a40de45f187360fb228ac41f086513ee058839f017d134601d8dc684ef09dc27d43378cd20cda20dc4d1087a0c8425a81d4847346e440141af8b8a2852059c8d1035e23641f383810ac215fc42988d5087602cc44f41d3883623320d7c8cf2202235c42988d111b23ffc3fc875b113e2354073c221052a150c2648561027206bc28a86bf0472074c00e81770402039a2dbc5a111b221e4505889e8a9b28cc2db8a4c893717c492844438886440424d83f1120a0f944888861070a24ac48d843b0aae15fc05988ac8937110c2a88f1707e20f942a688010ffe202424d88028a9b110c1f8854d10c6241c48e89132356471a2a6c4430aae0f942a686fd0d3e47d442e85430aed153622183f10a6a4722221c4430b8a154478b83f107ca203448589330ab6219c2a185770dc63ac47a08920892715843218417070a3742221c55120023c5c88083f10cda0024221889f114e22a445788a512e622ca221c3f12202154478b90010cda00242cc84a30b06110c499880910c623644838913123a13240c98221063e15841c2843b0a99110e1f891010aa23c5c800866d0012110c42c886710a6216c4b9885c88870fc488085511e2e166c33680091416160c2cc84a309260a4c1f28677121a248448088830aae13243158385238e143422186ff0cce246233bc3f12202154478b90010cda002433b87f9100220344b987fe8cef15442cd8221052619d67a081930d463734147466d8b360a4c4958861115a47a44038911120a08840c983850ab60ddc323828e8ccf1a9c271425584aa09fa2a6c54d1fb51996190839488db156423646098c122082070c0e101621b5c1cd8f84897f20ac456890511ae23dc488892f054e12fa0d9c2e10365016602c8924836f06dc4534641895220bc49388ed1162065485d92348a4314844534609903620641c8882c8b670a9c412455d882a1d0a124c55d0491124644f849111b106d64638a0b113502d605a81b4833f02d40cf4285816a0a120d8c0b5036114e605a8f8887a302d41e84533816a1eb2293c0b522290ea605a83a883cf02d40f34255816a0952250c0b50941131e05a853887d715642934273883209ca1c3c4191b92390a11ec69f094e151c26391630e7a364c8ad8f3702de00d41f584e9047a0e1a297c66510f514a647d91a511d90e1e0508640856f0adc17340e7870e039a280c32108cd11f626f847c88bf24c44458a0b1161110e21e80b288733e4c45543ff8a021ffa1e6c5570af10e5620b839487970a5c21c421189ae08421bec54d06f90636216818c876317148ca4325881a388c72c8507063e144c8ab83fe857b491415e4315882a0f32177c17724d5063618a818c842f16cc17741b3882a0f2a060c175018104ee10b85d2816b1ec40d980b5084e00fc01c85330a524914304803b137e264c52287a914a902d62218609007e00f401d80b50586117c1d8896d064a04ec05a8025149e26fc3368a448887182452841b38f6202d416181b308be110c01c803f016a0b0c0d986091496264c19589970f31117e297845f0ccd110e4e68a51016a292418080250886497c18c89f920c6485c506817f13d600d443b4667807600fc30488bb138a199a336c3990ec9199e05a879d0f6e0b243e243c5884247820cfc19f078906f60de8fe28ccb4904475416182fe0582330c57504cd158e2b191a88c9f351c5e18231197516d62da88528c970d0484c424192622194138888a834f09040d38c03048a3322134c26919e632fc0f18b168487307466d8d411a1a024c5a44241834e090c1208be6867b116c92d42bb867a0aea319c021003e29ba2b1c5570ac62222316c17302ee05bc64341cb839624aa30cc3db007e1e322fec8df119e23f44788e3f11f517be40c8f3f1059179e2f7853082f3179c0bc45ef85e610648d445e786aa0d6459c45bb8aea16ea2f2c8a111d6282c43d45c182ea2c922dec85510ce106442d45bb81aa3d6c70f45b9915e09c443a45b591b209c443c44fb860a3812179c2f311d509ce27d91a484230a9c10882728af7150c2bd45b18afe135c0c886b6803b) (q (ReplayFast.packedGroup 6 0x1dc41c483df07661df416184ad1de906fe09584230f2905e63b081790f0604ac3c5841303ca06fc0288053007e00f4239846283cb492439d87950826480c37e869f23de1ca20dfd2490b920fa426d87950f221cec2b185710afe13542d2853d0efa1dc437e86fb075e10ec34f823f0aee0f043674179825610a4209803f007a06fc0bc85c90b8e1e0c26d857108ca15543ca87710f221e2c3be84d50b4a0f9c25686ff0ed23ac40f282c31de905e6095817908421dc20bcc1790f0d06fe01f80390076304c5758357181905e60bc877706420e543ca4179a4921e0a095c12b0ec2013c02680510b8e014c4fb821b009e0134028812b0b8e014c4fb876102f20d640df4179807200fc0958761009e013402885c700a627dc0df8355167504ae0958777083a1d8401f8039044a1dc426883ed07ca05e420587bf0f76106429e85571fce480a112c7770ec21e5420a8321044910763b087ed083a1ef41c1841906421fac3489202883b1d843f6841906420fb43e5822587ba38b210dc03f007236445a583571b3906fe01f80391b120d745a0412b807200fc027804d0076014402985c90b8a10c422183f91b323c5c10d812b0f2a1d8420e8663037e0efc06e8f8f02360a843058e4b0e9e180437d9029019e191411280b9141621cc243880e883b10643bb43ed87e213421f4c03f007a136c877417982f22d1a1ebd12502090e5e1cb8590874f3ef4774857a8743216443f8271120d0d362a7914485530e0c18f83a085230fdc907427d923a21741388882848f15d4318853283ef0c7c1ca41e58a3e091a0d6c1ad16560a44593803b15e2013c02881e514ce03fc56e8b0301b637f40fb860a83cb06b40808b2a835b2c0c154803b15e2037401f8b3d007a2c44011816d074e2cdc0d680fd15ba1ee413e81a10bf642bc3428b42835b0e9c59b803d162205b4011803b15e2037401f8b3d1cb6299c0f281ad0f722b748b0838f069a0eb44e38b44874f00f4588816d00762bc406e803f167a396c17d83a714ce07940d68db906662d221d3c3a701fa2b721d3c03d162200ec578803f167a01343dc81a100fe0c9c3588b48869b0bec17f8b37075a2d12148c72905220aa600b8b0a852308c41168add01fe2caa13ec23300e10936372808684333a144ca41f78c0240f413e406d8162442a009c06d0026342c0758c48802701b462480e901c6339c5ca81f700da31240748ce700262fcc0718b950e6603644fe80d70a720e9c84e8d1083ef0fc4881406d80262fcc0368d0b01e631240858d0f020e2c5c0488fb30c1618342f485f7021233cc0fb80d720e6086411ec535122e10544854219810e422404281e3155a002c65f80fd0202095c5ca8cf12086339a0fbc01317e604246798c4900da342c0858d0f020e2c5c7d9860b0d3a17a404883bf1d4a0354680835d010e0aa420e412787ca019a070c31712a501b61f2801317e6019e0858432802734346248013024e109c0338d0b19f6108433f806d1a022e541e380e0824f0a4421b40678026312406e8d0d084e342c1cc8067162e0244849811b172a183412681f680cf043c009cc4901ba00cc6868d0f086610d40938b17014e019c67d802504322e5407b80fd01fe004c556816b012e1d4c1998e630c1a0bec7428d111a023cc483a8706843303744cd84fa80cf08f403383ad069a2e541eb85f480cf08f4033804104322e521ebc601130d019e0938b1701ba343407b80fd00262ab404b8753201234041e480cd00ce34421a6c38f075a3e2c5ca412781ba34340488fb30c1618342f48e85024e2ab403590ab211241a4193835d19f6340433f83f12131049e06e8fb30c16180404880fd172a424c36b838f024e0f243258d008523312406e8d0d1a1210d4419860b0c1a180474285f7021e2c5c8568aad01fa04045ca8cf1016201c48209043046608ec6738c9301f21f5a036c06d03ef03f4556406d81d601b404b811b0c1a043c07f8e85162e01ac855806f064e068438381f71a210936181839920dd08f61df83c90dea3402092c3d70249062e00d9020824b0f3c2634067864e06240c58ce7030a324c0bf8cbf00ce33ec1998aad024a18544ca41259f1a068409282910be62e52033c189064e019c11e82db071e09341d68d0b0312062c67380e9030a324c011817f197e00d40b58291155a025c73283071a010a467c68103034233c41168f56849b0c9c0c4818b19ce03a40c28c9302fe32fc0928b95047a434c2f985f7034218347c68dfd155908f60bf8189197e00d40c58ce7030a324c0b580670c2e17ec30d868d01d2008c16d8307071e34048698b95075a08f4685804307da0f1c1e18bf3022a343a11ec3ad1cca342a0fec1fd164634e41ab8d3483fb07f458e8355163d07f61ac824c837f1aac57741af83fa06fa0a5c85b047a219c1a68861035e21940a588570816480442a423d88460d3443081af10ca052c14888570afa1c8c43183e91f46216c42f8383081646fc37886ef0d4e08f21f4c2af02850d361f488670b8e0d321f4c14b10ae06bc43288630aae2154784885a869b052c90a81428297216c0a5838910b20d3443384170ac2215419090f307bb1bec71c8ffc829706bc43284eb10ce108c2a585c710c62184253800308620d8c1a68859230a1b8440888430296217c1ee8fa28297133424c814a87bb) (ReplayFast.packedGroup 6 0x6b44f281510c3e187432a860b059e010c08c41ad84ba097c1e8419b92d2066a023c9691386038c07580e901ba268451189ff1366011c0cdc24f04b20f42023c9c301ba26cc07189a101d227fc0758a23008e10fc21e843b23c2440c80683bf071e0eb450f81f11435063626484cb11dd061e20483372349054e2cc84c1100501a66d5815305da01a20c0c5e1106505f61cd8f8a803b04e400e4169897a0fdc1fa842d026613fa0b2c20d033246ca015c8b310ce0884015880d052a19d2015c057126a219c47e8297044200ac47741638a82150c29f886c826f152429e886280f3102c7dc405d870a105c16a405780ba01e448b807900ba3ffc47e805700f20174499405780f2017402b8137225a248209bc58100f201747ff829d116646a443388dd0442248403e90e30876148c8c58137121501e62e286c080bb0174457805d10c6088403c413787ae1b8203cc29d237214ec02b84e71ffe244c47c838300f20a8415382a502fa222408f82d5243d01e603c811f883223aa03cc383099216ac24386fa80bb015c7ff805d11e201e42ab88a30ece1d8c42b80af21e6237a057c53f094a155c37f86fd1d621a9c34f8377220a112c7dd839323ea3b9c1c28303026e059203cc05d1ffe23ca02ec05700ba01e44538221015e234c486914911c502be2ab80570afe0a74486811f02d212942d986c7072607ec8c9407990b601760a5805d22d6015c031d1c1115101761c185410aae015c2bf829d044246e4291805d23921bf437d8e931c72120c203405d8832155c2bf8221070614bc29a88e5202e060202bc1870d820ec402b8911083223a202bc18712561b042e282f71ffe061c14e892b0d8223dc2e2805701aa401489c81631236244470a890480af1b042e28fff07620a748dc818700ae01e407e807d11ee149428f805d04ca09ac07c902d07e60b6c0b182c50296246c1d1891080bb24ac29185570a760a841558f470dfa1a7c25f90170aed015e7ff829d2372149428f8187020a440c063826504ce018c02e80af00ad061e14e8fa882f302cc46e416381662502032c065086d00a626d83790051054e06a9154802f005c0c3413d802e066a099c017041d04c600b85de8257005c3aa40ed802e04f206fc017134901a600b822680a3005c3cd404f802e1e4a026c0171ccd00fe00b87888073005c034402f899603b200bc039009e005c0178791007e01343b483ed0ee21ddc206875d06ea01443c3404d805e1e4401c840b0eed00fe027802f0f22005c01f878706ea1d843ae8e3f0eed00fe394802f0f221e2c027841302661df2017c017005e10ac36087290e1a1df43a7803b852a064c110828f1eee1922017c04f002e00fc01d802f009a0f6c2e487710f0e1ddc028c39506421d82026c017005e10ca01ec2410b5e102c29840398072104c027801706c600fc21087610eee1d3c3b884d508060c842008695054a0a9c338873b0e360d7c6d5803c80731d3c7c782a10eee01440278039007606b46408da5183a024420c80dd0236182c2f4824d217900be0268443005e0632028c04f002e00fc01d842d07b61dc42b08f14809f1e540288017007200ec2158a31009a014400b803b0856492410b9191009d01463ca921500a1014e66682451a4501469248a15009f1d3c3c1871b09a61cea017c04f00a6109c0284019895e0aa200bc12b003200bc39487870efa005c3c88795007e00e43b08131082604cc3c54017807206b401f86c10e52005c386877d027232bc65a83570ec100663b080190256054c01f80390262108c01c81ad007e037c3a78795054a1dc439d87cd07d21e0a0a9c039007e108409840df9ad60d5c6b3401982560064209843480a336641fc401980321e54017c761025600e401f802e807b0b843c1402f884604c200cc0df0ec204ac85f801700a6006416b804f018e00e40d6803f007a00bc01d8051012a0d5c3ac8c1119aa35dc65780db01620c040b685d9073e363a028c153007206b4027803f00a2014c1f484db0ae20a0c1fc817902c6365a0a9c05100a611bc6d040df825600e40d682a1007a00ec02880530ec2392c37f86fd0df61acc34f81bf0f16037c0a9835718323364122874907d211bc10d87e482a700fc01e803b03921b543a483e90fc9037e2ab8eb109aa15fc0958039035a0a8401f803d0076014402981e502a611bc22883e909b615c40b18357060a291c66a81c902e21d1438284ad01bd058e01f803d0076362c60c8cd9078e1d020a9c5cd09aa15fc01c81ad007e00f452f84610efe1f5421d8ec9095a45fc14980df1b1633641ad828103be1c7488d816281bf00e40d6803f007a00bc01d809506ae0d4c6088cd503920a0406f81df02a507960958039035a0144029844f08de07947ae421b8daa07961ab8da0837f0a8472586fd0d3e13543c58557037e14f41d741bf9dce1f6a0bccd3d06ae34da0b1c1630e2104ae09581e50f0e17243c8412b83ca04ac0bc81bf082639b437e869f0852013c028878b04360a1c11287cd0ec108962c28729007e00f400c803b23de1dc439d83df0cc214dc123421b9cda1bf434f86ff0d6600f401d87b30e6e1bb42a191ef0f963dc43a4826d0cc215d429b863083cb1d840bc81bf0f9a1e2c0958179037e1ddc2098e6d0df633440958179037e104c73686ff1d6210a401f803b0ed2))) (q (q (ReplayFast.packedGroup 6 0xb451180d3134203dc32b85e30ca6197c01280d7143e001c05487c112f1035e21f843d06ae0b92069c65d0bfe00044d98047014313ec512409582ee27fc8838a28805b270c32e85ff000226cc01689a101620e74885404d812e00c607e8978805b270c32a860d000226cc07e875312f1001e32e8001136600cc023830b0f5e05ac02580950142262c4f781c514510006000800713410006083898b0002286c0188a230606270c023817b0caa18347d940079386001c04e809f13de01345104007800e47841df8001143600c45118303005a270a018c0f3000e035c1df83d50062287a041c42d145500c60008a1b05f610f415b86511386011c08390c11315000601889ef000228840508047020e042408589c31316286451381dd1d22436201bc3bf0cfd00064e18037143e00c44f7809d0002288c023811b0c16197c0798007087e10f406b810b020e0efc513898b06ba0ba201bc00114460f5437a4023887e10f417f813a800328a44e1803113de001c4b48083000227940608a1f004600dc0b991fd13ad008e01180d30316275a01bc037013a001c023843f087a39842e986110cbe0b9c1df91e10fbe2682069c01f13ea25e2060c2b908ae0cfc060400182de0002041c03113de270c04e8007008e25a402482ff143e0ae422b833f0182279401a80828183428c22d812d21f61282041c441087a053c0ec81db1432044c4c54001813a011c220843d0002262c0898a1903b2053c01ac6230241000601a8441087a076c0a7861d0c42174c2f68001010500c64e18007018200c41448a22806300c400380c123c226840238a250736034c193834112f2025c13d40d3806202b451584f90fb103060188a2901a6013a03ac5f114490136077804f145100c60268031077e270c5108a23060a027c0038075078a10c203aca231386011c4d0904d144900c6060898b0062001c8f089a10042270c510804d14460c1404f807513fe011c74d804712d2175c514817502e2275c0d889e48183272c026ca21000e03cc1888a2903120714026898b015225e406b843f077e0f4c1ea8a27143e19641a79090817f19fc50f407581e2001c772402da00a0e3c27b4007808e03044f2807501e2094c50c80bf1436001c0b5816f145227bc02680a50152270c4c5897903c6258a003c1151342008405f8a1b00ea03044f28035000e288c11d8047088210f40a886250246060c09889ef005a288418281190bb500b618780ad005904c603a8123030608ec220843d018227940a8861d0c1604544d08021017e286c01a80071446011c8738a21061e00b44e180ab249625e2091c23b088210f406089e502a2187c30a80bf143601d40788007144610ec4eb81c30342048c1828a211452013c4f790af035225e2039c6151d0a10ec325909912f20c9c03941238476110421e80c113ca054403a81150c4a268401080bf143603c401a80470bb602340988a28822b02fc50d807504b2093c4b483a9200902fe03a8253143203c406089e5000e288c11d8441087e10f421d8303017e26840cd816f145227bc881838f059e196c32986250cbe05540f1898b038a0c3450f82e70786045451340bf800e288c181807504a6286406089e50476110421e817b0cb618940aa81e3020e262a03ac0c113ca001c511823b088210f44ff817102a2187c32a8123134201d450d830302f501d64ff80c113ca05c411d8441087a054430f86150246268409f89d7145217dc742804706263f6481081a100360b5c7e9838f064e01f405f8979001601d209fc441087608c409f412393fe08ec220843d018227940b881511452187430580ef0336286c4e18047040e048c4f7808d031201320cdc23b088210f406089e502a2187c32a8007144610fc21d816d86060b3c1cc8a248183380c0038a2304ae27fc0b6838f087610fc12e825f12d203041d48a1b06060b3c51486550c1a03bc02389d702ea270c4ee817f0eda038450f8a21006e170a060c16d04ae27fc11d89a1018218f40cd40c193420e3c4ff843b0bee185406081ac82f710fc21d839d059d05b60b6825713fe08ec220843b1c0640144eb89a1046204fc30a863d03f1046604f89c2800f046400389e502db095c0df89fe800f0464003817102da05ec4ff89d714520f5418c85f882f705c44ff909d1451046611d8441087a04644f281510c3a182c4e181071316011c7d941199386046412b89ff134203cc11d817b0fbe183c31f819b83f206b20bdc09f013a28844f7817b0255001e08c89a1047625a4220843d071e270c00383ab074a14e44ff81bf137608c44eb819b02a227948fe8a28833718748ed40079436066c1c78119134227fc0df80070a3e14940e4810904c5072611d8e0312ea275a003ca1b000e04641dd41bf82e205d44f281ad9c06275a003c9c3071e03cc023843f0876066c4ff800702d601240bb82cf13de1954095860d10662882003c3cf0716270c1c7811913420084023843f087606b416786550cba17fc8858007020e1754048898a835b0c0417d8a212142287a0cdc9c3071e04644d0823b088210fc21e843b04a6095c50c89e50336054430f86210bee19542f6910b059e002c021810720ae262a0cdc16f06ce27ba08cc19b0232270a0cdc19b13fe25a40b881ad13c9046611d804712d2110421f843d087640141c783ad1436) (ReplayFast.packedGroup 6 0x301c0058ba90162036c17e8d551aca380408d838f0c16180436b9041077e00d200bcc610036008c603800b1752036c01090668017005c1c7800b0046301c63080dd0036358407e8abf00620eb42138d51210a3562018cd6118c2006c2098d5d086e0d8c0878023180e318406e8a2d00022cac426806b0236182c30685e91d0a0214855806f063a136419a81910d7219cc1af82ff078e13da00bcc61003600c46ae800b0046301c06e8a2d0002358421b810f1656046c305860d0c1e197c2f486011d0a1a2407e8abf215621340359089064e0ccc19a832909b201bc6a88191061e426416985dd1aaa0ad400b83c70406414c27b8e9f05ce150405c80b71e4d00c607e800b084e35646b08c6100362afc0118c0701ba046c3068e85215a043c595400b98c2006c0118c071ac6037408d860b0c1a18047428031077e0f246aa80370196002c07e8d61086a2afc83486f51aa100de2198031077e358c0118c070792355411d8023180e35946f0910700a500d611d8023180e42746f080528063008c6038c6101ba006c08d860d1d0a182c30084332052002c07e8d61157e41a40668d51075a0c9c8c440238046019a016c01b18c1008e018828901e600c4630803507f2006c011825f04b23334691817101d201040168ba9075a354483085891aa9008e63080310036008c0858d63006e046c0168ba9018600ce29a88ee805b182c2f4803300463184700800b010a00b201bcc61145e03a40718d231752093c1e84033821600cc21a403586323592019c1271aba03cc1c7803121c9006e04f801b1ab100960128ba8806300c408584348063042c2198c6100360fc4079803118c203a40718d2322062ea2018c02318c2046c30585e90212041c6a48b2b010e07746b2804f19e1008e0858d630046019c1ea8d5506ba00b60838b2a804731840118ba901c6042c6b18109020e3524595809106b20d746ac8d550cfe0c2417a8fb31aa2182c2f4843305123584868800b020a415c0558ccd02b226ba012c39b1ac1008e80280670216358c1f880c30479006e517809d012e02446788abf1656006c87f833b0686079a00fd09d1ac9006e051808b003e3e3425e859f1aaa006c0098de9194205cc05187d9034a00946a8401f9f1a06640eb801b014628bc0e6801f00463592012cd5d18c2027407590608047006c0098f8d03420c5c0c28a3b18c2036404e82ef0236348c30680f901ea03c42fb8ba9233601b4603401f861e37d43ec401b83da359200bc2ff0606355415c8d50800f15b47294001800226cc00389a10162005c511802500b6180c00089b3000e26842fb8017144605f45124007800e005e041802c800f288c07e89790062005c4eb8007143628a482c801b1f85005e0038a1b005a0c3c00f817302ea27bc4ff80ad002d007e514803513fe270c012801f005a001c50d8001136600cc0238969012e008c74f8a1f0476091406089e4806b00c4012801f000e286c016830f000226cc019804701ea037c02789c3011a27bc011811b143e01cc3064031804a001c50d80011366011c1c780fd12f2270c04b80310236287c06682b914520c9c7e9403185fe1a2c01a402d805a007e010801f00622682016ca211386027c0038a1b000226cc023843f0096289c01689a10162046c305865f0c02096c01b9028805b28844e1804912f2001c50d802d14460c4400089b301ee0eb451280431311012e087804a809328844e180071436012c07e89a1000226cc05880471066182c300902900924102025c98b0096268400089b30162270c4c58a21000e286c02388330c16197c3009029077e02fc17e80d68097270c510804701fa25e45128181215901261df80bf1442270c023823b013e001c50d802d14460c4400089b300661cac0b58095147627bc87f80f903de07ac0d34043877e0fe2016c02d138500de01b8a1e805b2884182809f005a268402380430d1a009403a4043808e184c08d4025800e286c0008025136500b6510809f060a001c50d8001136600b404f8305000e286c00089b3008e046c305865f006a287c84c83270cfe0efc0668030806b10fc21e83c705cd00b61c784f7004b0efc1e380be800f0094511843b087e001c0b64025938600044d98025134202c4003843f087628941cf90d100860b3a012ca2901ee009401680351442013c4f7804913fe270c00089b30066011c05e4049806a288421f843b000e00b416680f701da02ac512833312f100d621d843f000e00b4166832b144900b6024804306020bec5108a1f13860c64023802d1316029c01a804a805b03dc02789ef063200044d9802d01be254c4ff809313c900b6220843d015625e401689e503b6126c0a7402d815625e400089b3008e116c7d281c700360efc851833d0476075c11480ce800f196c32986550c4a17a430689c3000e0be4024804306060c0417d8a23144228a450f802d13de1f7c4d0804b014e02ac4c5897924a2075c0ed89e5009b3e9400d833c809700044d98441087a03dc06f895313fe47ac4f2402d800e28a41808a210606288c32e85ff000226cc023804f01ee02844d040079386034c4d0804d004a19740168a23000226cc0198047009605ac00389ef02ee382c4ff4007800226cc01980470cba0094025816b005a288c06989a101ee04ac510800713160cb418c8a28800f)) (q (ReplayFast.packedGroup 6 0x17445788a722d6013c050805d0042018c425405d8146384c38186470d3e192435380a10956013c26480210296153c02e89130aae4724209917680bb052c11080210a9e028c70987030c920a4c050804f011a0e0c02e80a7015610640568637103d02b63148293105a1cb448e40aba39202a6108882c814f384c381864700d2029c8e482d51249029e2bf8419023e3cdc47340a38526027678d814a80bb14d42a2404f80420e3c001802d922e00ae0158920804302840468003004200b445988af114e227c4518fa1114a25cc454402d80060234050802100f6015c027802d12262364404891d063e064c1b88fa1120d00b60a580030142015c0168597009e128c046802100f6154402e880104721fe44b98fa10ffd01760c982950076000446a890d1f963e84480404f90ce203401d8920805b000c04680a1004201ec1de802d1266219c48b854304423e8448589330ab6237418f8385052619a4246402d877a0a4c02b85510886028404680031f4205e40278913005a241c18f83711239013e7d0814b009e20043ba88ff01ce2432027c14b0aae18ac2548fa109920c7c027805d1cee2464039880480bb07dc411404f8a8608842648583087a01743b7876b0ffe064c8fc90bb0dc61b0c027407b91e2233c47e885709520c7c26480570ffa0a5403988f28043023400180a100f622cc45788a71096228c2bf84c90aae3e844528643070a1bf401088a880f7000c05080a30b060234001805702963e8404e880d0326000c48b890b070a24cc2ad80a100ae2034255818d11de0c8403d8920813b02347d0814b0142015c264809d1226241c40486432356247204ec14b044202347d090fd0526015c2ab85430c56029c04e88010ffe0174402409d829643f41498221011a3e840508535013a4722053c5510b92110c24a808d21361432051c8f111fa23e442b87630ece155c46f90f3015e23ca050c5c9000624bc49585571222028487988e8814317244568057100e218414a8221013b064c37d8645051d023600191a90b920234457888912560a947fd86fb0c8a21cc04ac057101102360018057039e02342b191a90bca092c0a591ab21e502364548a0b1105021e2b281b28103000c2e5405f83260c842bf8fcd22f2384c37d84888063139c0188a150a1900c62a880570c4e1ff43fb8391242a1fd2016c0571012064c45740258062004a003c2210a863a4a001c05f0b8e171404080870006065c1b68423094e14f4451887d029616bc859871f0dde182434f82b122b63e8c47a40038b8a017c001888b1162160c0438ec1084623b42658915064209040a5827f000e02544844007829622c42c1888b230a001c417924701920654124863b0ba2247a001c5c7004a021c00188ad0846052c016808d052e088c29e8fbd0e3e0e9c377882b07ca18d48c3823701763e72012c003010e017c0a58fe1029609c413f8093084615f44508431114e0d8c01288a5012b0e1420a8a110e25009645388a10996052c13884a70a7a4614003881b01923bbc4558ef3054209248f8863b0d8e1bbc0d784ed238a3c343fb81fb052600943e3409387e20022001c5c700be221c43d84cb094e21d4211814b2166000c3788e0f0861023625384ad1235021e21188eb0b8a24c42be88af00be22241118913010e0a841518fa3230a24944838415070a04dc22a40878b8e017c44485c5115e088c498892b094e04dc335814a810b0ac4304408180be17141c781970b8e0db42a3852f0a42102c8df86e90d1e44fa03dc43b0042177202fc4232322131424b856f24660abc2e38ef300be24ac4888ec1124623a441588ad0a7a10f4190807b120a020420a920706c63ff446b8db30d2a0ab43a3407b8ade48cc211919123063e8403d88f7226a235a02fc5c500bd020619082e1082a1a047fe405f855e15bc9198ef30846021c02f808123060024218836301260214498405f918615bc919842323220abc779805f126223b448a85590642190446d807b022e460c064808c80f701ec8638f9880bf108c2b79233055e3bcc04a918301aa022c02f902f01c90256211800908620d8c0494087810e052a049c4a70846464426284e90d8e1b1470d85cd0d7a42cc0a5408d921220bc4768ecd062a2452043c8ab124e48e425383ca810b24544768909082a1402041c367086101d609291e080e7088421d81d480e3107c146406d88760b2418f84af03260e0c2c186cb02720df4351844d0b461ad2033cd6f03ba2d2202dcdb300fa0672029c831103e135471085571059013e2ab8543095601748b1915b1f7615dc10081ff04ed012e80083e08093327464b82331a39011e5c78b8103b62b62021c40f081a23c2020cbc107362ed201fc13323b100de2b083851e161ba42c9847508f23be2005c29f1ee6002a01acfd7231e140a018c3ff120900662048018805b08ec13a402580fa04f2011c1630671008634d822a803f00fc15e401b81d20822003c41f000d005e440887b08322232005c02d18c2005c0118c070016424c5d44017802e35740058024802f008c603800b175202c406d8c610036005c700811b071e182c30686010bee1b5c8208071077e09bc00f8d22802f318400d8023180e002c5d480b101b6005c0108d59084e358c6b0811b21a2182c6a886010dae0efc1e486f51aa90086630801b0046) (ReplayFast.packedGroup 6 0x4fe73d80248103139c040413d89ea009209dc4f3004904e62788024826313bc012412d89be0092095c4dd004904a626d8024824f12f4012412589760092091c20d004904861ba8024823b0dec01240ef86e60092068c3790049021e281802480ef046403b86d301a20e8203bc11901be0a84066840d010e1424259802500ee1f4c8c286f105e61d1c2f7408780060334206842305e6047c78783e51156021c1d080ef0b72050a08cc0cd02960a5c2dc40d1819a0bcc09b90f880ef0094004c009023d01c64188825103e38fc40e40498a920122012c8e9023a23dc0409127004a108c068892e804b0204893891100e2009408c8da5081a235a012c0250102201c89380770233244420a890480ef01f41938c851596025c10c807681a3244426a84190642241448883dd0c8500960688025000624ba012c0d1004a20ac50a892e81a3244420c84d5125601c425a8ea121610096068890501a204844888025023201c425a83210ac216c421d891a824324bc012c1d70342244400184231e1e00946ea843507ca0d8c337892281a3047447b83f101a1047e0018dd4823b0474497807111d2244477d891a823b000c90a838f06d904662a9895d12a104560019214816f02dc2d641138aae1584483406f9816359a035c06b24a2084c037410380f6483402f40479652011c1178b21198a076c67140c7818e023207fc57308b903ae075811b088a184207cc419240503ce14c834681df000c074c41f1e59039e46088cb083222da062c0c522a100de20b803681cb068c37d8297090239c46de40df8096037a071c2990835037e0018735084648542198435218e078424e40db870a11aa06cc0030a29035e8e68dd723c90096040802481a7132c75886a7089613a48ac813506c607ec02d40d181021c6201ec9390cce24f2006c00d0079033e0069180819b003412040cb801a14a2064c00d0bf9031e0068e96818700340cb40c1801a116205fc00d1ee5009e0068026817b00340a240b9801a04a205bc00d107102ce00688c28103003404040b1801a247a057c00d101502b600688da8157003441740a7801a250a051c00d119102860068964813b0034493409b801a259a04ac00d1081023600688b080f700344764073801a24d2038c00d125901b6006829e80cb00344324063801a2552030c00d11f5017e006891480af0034498404b80062852020c14304420a5c1c0854f0082156c025847b090a11aa025c57d0a220a3c23b8dce809308842be86fd0df63a4c2e68f6c8083050c0208297009222642058f390dd21a3c76288908093000c489856904420a5c2be854f0816047479c916d072e104c20a86ef054216fc1a6850e8083050c020889d23462262020c7ef2351003e024800e80770034745400b801a002a01cc00d08bd00d60068908804b085401240318b822c12015c9e31215008e0db891680431384001895a803b136c01c8469007d00662bf8daf1e3e1a8200ac5b3114d00360068021242a005400e892b004200642458e0d06d50066010800d003a005400c895b00460db422181d10095008e0068019004619b407b90e4804719dc006401d801a489c2614019801a00845034015801a19b400684e70042015c0048eb3083e01c410a801500260a4c4e881cb0062403a006c02b004200741938057001a006421b9189134610d401181030296108416381471c160102011c01d064e015c00c800d004212e401a89a3086e10d40118421058d00760068021086e00840068435003a00ec21080b280833d0c327403b803200840068e2b0202026a015cfa9004238ac02b8019001a10dc21a842100c21e1403280c6804744f404e4019801a008400c401d801a00ec010802b0033110c21b400d80ae00642a8803b005600642a883630076003400e88a3115222b41ba889f030e228200ec00d003214ec1b184c91152212c00e87f6801b00642a8802311be017c00680410046006429d814b11ca0254475405f8082008c01d863911d20dd447288cd00da2152020c7fb004700642a8803b0046202440183630ffa018c0c3880706ea1fe2011c14b0326135401d832104420a5401182a7054a010403980190aa214ec01d8021110623cc4138383011a1cc448c4041896212ac25b88d506ea246a011c29509aa10647e680231c2612c438185ad0aae2472011c4d500bd006605080a30042130c735807b00820f9405180230042166426084a3098639ac1b1803b0b020e0c01580a7063e102400c8a5310ba24740a991e91152155c26482212221029e46a88d910a6235c04a87f88083008473580a3231e00840538041178210446bf40a78042130c735807b914601ec47b40a3804239ac22180a1076a0eda050c02101fe166a04ec4b90689019607b80648077052c453890d00ae00ec400408d8a4a0aac7c9900b22aa370412884370fa2034407640359b460b6c86f803480bb144c3478406809f10e440d402181420084027805d00ae003404680630aae0e3c011814b012a24344548221052a000434b8647013902562ab84c91e82470434d8eb108261b1c909408d8142008402b838f0046013c0468913101224741c188af1226218c2648221052a46ac3218907013a192405386290e5a20b202ec05d012a013c02e80a10042015c031c7f11002018c8e0880280c710643fd405d809e)))) (q (q (ReplayFast.packedGroup 6 0x245c2648007008e129c489824b008a0a5c3038fbd001642c441286f103321acc35384e3002d0116001885a802f243c1f588e2800f229c001c007002e22cc0258047000e228c00b88b31142000c253855d008a229200bc007002e229433288a0802f001c2108055008e005c04080d701d2369202ad16b000f0024023819700ea015402e804700b2129c2d3881f033206342be86f7238a21ec37886ef0dd21a9c6d784e3238e239c470843d0abe3e8446f88eb02960e0c003405d808e01640c683210832018c02e4075826e011a02ec05d0a16141c71a840680bb47141f1805d0dd1018e0cb804680b3033c00b804711de015425389330a7a04bc37880d312410156040800a8097024c08f401780120154064804700c6005c01780591002103418f920b00961ffa02cc04700c600bc025814b1b7e1ba46d7805900660c92031c02f122e015447e801700ea018c4854075808e2034433829b0a9201da00bc02f008e005c48b88b3032e219c2a48075121601de87c88ee80eb005c02a88fd00c73e848d44017808e129c00b885b114e01dc30388250332011c2538fbd0dd236bc377869f0de21a9c3598607104a152426484e3121e10f42af8e6d08d6104c1bf80330aea3fc44894017808e13240178e3f0f2e23840238055005e032471f8325114221547d087ef002d01560178047094e103c7dc86f100aa1a9c0c684e880b323fc019920880ab1674017836511de00bc02384a7081e3ee41dc841306ca0d8c377869f08620f94475855708a1011e02a85a1008d015602a804b00b1015602b806500e600d402a86fd011a017c11085430aae15fc031405980ae01cc2ab805900be01ae879807a80b31bec71c86fd0d3e1bfc758806100be015c03985570196467c05840559c5a01ea025c081224d011e0398009823e024c004402f805e237408f8115000a024c248402f8b6e011c4688fa1119e00bc44f80ad11a6207446c84d7054e387446a40478ac200bc44f80ad11a6207420b864d0df619142d4814a805f011c01781d311a100be2db82ab008e104c06a80691f42045c044802f003e01b403f83d7023216ea00fc57502a6056c0ab8619003e382c202814e805f16dc44f80ad008e065c034802f08322332017c89f015a1e843cf893d127611b40178936808f234c46685b70556011c0348dab11a219fc1c285611b560b7426a80ad234638b424988cf0dfa0f94341899905bd011e19084d50b6e0aac44f80ad026e065c16c88cf1f4223442b083851c5a0f8c28286ff009204b425a886b06c206643f9400980120012022d127001100fe08991ca806304dc2c74029916620c48898866804301cc48588dd12de24ca004c009230a008441b84250052000c08a80d907ca030c25380590ab211443718e0f086900a64898057001223ac2538321005201e4374868f224500a606c83f111f1009628d821f0fce05d2007c1370b2100160b1816d0ad6000c06f811f038e14b428f81550846012c1578587086a034400780750b1a03dc028816b001a09fc07e8025026601b405f808721b6347c58c8d151a2e00145574025804a00a453e8aa115662ad406e89bd20c100a66008d37012e03748308d30804b31545e48c53189e313454383c906662342007c0df02da14ac28f858704aa000c0b180df001e04340848105084610d4068811d023e05b42b5815500960abc095806d001a00940d0804501a20e3c1fb80a100a200fc047817f00aa046c3068e8500520814569909315c900a6537909314f90096082806d038e0b1c0b3802905b60092014c1bb0172090a012c0451f4e05f40238025006200a2023cc5517922a1c57b8c4f16ca37bc17140298c660264012834b23ae2972012c0910236182c30685e91d0a01ac55c400f8846000c06f8435023a05b42b5811f02aa012c157812b0b0e43fc0a2807f0342049c0848101008a00a415d80250f02050c02381bd0172003a023c0b9008e0212014c0b5033e12840148161029605040dc862d0c5d051621a811d1d9e051403f4087801a09fc05f8d1c805302d4043817d0051065e14b814a82eb227c110884482d3048c0fa4055950e2bdc02a85ea816b02d403687a6816b0a1405a8104814f01b43c24033847a00ca050c3f507ee04ca031c3851e520e5201ec03d0142029c2048062805301b4082401d824e00a400e408782ea021c0be83ee823340b41c640e9914e102c45140cd810205a203bc917114e1fbc440400d8a620034066800301d201dc2da800902a903368d480cd0a6204642da8e3f05e504668d48531001a033409b80d7074204641b4841704fa12b428284d505e5035e893842101020484723404189661652006c00d019a04dc06b81190b221ba46e68143008216e41d091850bde1f2406f40418b5e03340a180410b71035e8d485af019a14c42b185e71e21009606b80248327111c012418b88fa009200ec01d004900fe01f8024805300a4012416982d200920b2c165004906261608024830f1124012418588a600920c1c2d1004906061b7802482fb47640124133826600920bdd11f004905e63e7802482ef0bac012417589fa00920b9cfc9004905c68e7802482df4894012416d9cae00920b1c6d300490566776802482ab147401241539fca00920a8c6c90049053e2938024828f3fe4012405180a200920a2d01b0049) (q (ReplayFast.packedGroup 6 0x123c022400b80ca002c05f800f0dd236bc008800d006e38b4471400d80220034032800b017e005416580128023002c03280bf00210036032800b001a018c25a8028801b019400580bf001e1ba46d780191036003479d401980ca002c05f800f0dd236bc39280528017002c0618825114e244c02291c28017019400580990023003c3748dcd0132012c8d880768017000c00582a100ca1524004800508fe005c21080d5002204846d98e890309005e08980208023019401780091f4244d404b400b802201942a4847f0012002c2ab80130832005c1c380e51f42228a009c00b0aae152400988e080230194025872500ed003640d814d01910026001801900120044006827f000a006c096818b017e01b46898d1d1a3200ec6258023081a00bc0358d1b028d006e006827f003202240028d2a80330444004c00300120044006827f000a009403f400980060044002801b0012064c04480188013006c0018011001a09fc002802721fe02240c18d271a4a0024558402780060044006827f000a04b40c5817100da02fc01780871a39006e0018011001a09fc002801b014a022c012c18b00da02fc690401b801a09fc08b8431201a07f404280af0033003413f8d291a4a2c6c1ac80928023000c090800d04fe001400883ef003210ac0b9807f011234b200cc0030242001413f801107de049c07e81010032431c086810702e6054c0cc842d1be6006a00cc00304fe00340028011020204841f780fd004a042409f80891a26006403240258006045c03f8173008e10b400dc0fb00a1004603280110033000c090802f0966011404c80871c7a024a008c00300ca15240908025005e12cc08e800d04fe00142c786ef0c6a08dc11a80bb026a029c0b2807f011206aa002c005002201d40428fa100590046002800b0022238447f8017800600d42a180f91c7e1bfc37d802f1d6217346df89010ffe12b4764829302a100460328003000a002c2ab854300220114453808f044218ac7838825054201a421080d5003e03cc4004011800a002c2ab85430022004e00188a1012608840cb862b1e0e207c1508069084203547d0801f01e6033a008c5570a86135407c8f091c7e106437f86fb005e0ebc75886450022141423d80d71e32228a008c297045a3b84454400b80f2241c475891300ae22bc3f7819711120b647d088f8800b000c00b802f00220efc0058033086e062400980a10172025c01f800509ae1f8c058874b114d004e00183bf002e00440198437213e0f940058189034200bc0bd801302523e7c048801b0a8615dc36e86db0b9a36bc06583851e1a006200dc0030072006c69e8d411a6e02f4197802b004e181c1ec403983d243fc63988ea8067004400b800b005e0efc019803900b6427c83880f101ea000c0f68013027210cc087811113823ccc01f806704d22eb405c804d071e01bc63e909303ba016202dc00303da004c09c811d0342016c213810f0222042c799809d007e031405c8066807300e470c808e80b7000c642801b1a8900fe03880aa8017004400540178022002c0018121002236cc03e8323030205bc1a480a120b1004600883bf005e01942a484b3002e158490288a7032e00cc4bb88e2802f019401783bf00f2030c0198ea6802301941df801100f2030c04c855b070a005c0368063000212d42358076802f000c04c8079027a04ec098805b00fa0d2400b82c320424424105815d0159004600180d300ca04f409d8131077e00fc02d807d1c9e0d2400b829305864084884820b02ba00344418011013e1fbc462403f8ac201941df80bf00da0004019803f11421fec47184b501b5034e001806502760efc24f842f1b660b0c05f80d3041600cc472803f8ac20efc01f86ff0dfa1bec758869f0b9a36fc2a488090af2200c23882ad1fd1034e031829b04160172068c40d018502c60818034815f1394450409f8a7a0f341d786dd08ea3faa04ec0ed01c20982035c003013e03aa032c03900ca02c400180d1006a017c03580610706015c03285430166023406980b902420364034809d02b23cdc05f80af0c8e3c6a06cc003024a0234030807300ca02ac06391c31c9202fc04e807d02ee09e2069c05700e609cc03d40d180be01ac030838300e6015c2ab80650a86006436d86a8803301cc20b801901630884046406b80be02cc032803900d63e8401a406b811a088403980570aae0e1403587dd016101ae03980570aae1bf403540cf90121ff42ab8f090ff5032e00180c3098a04b400a8e20818313542678948808f049c0cc8df3008d021e047840d0071008604388a500ea03043158822802b00540614005800a0082019c005006500a6002802880e3001403840c7800a031a016c0050059032600280e68187001448b402b800a00aa01dc0050075008e002802280a7001402940b5800a08f2056c0050369026600280ce8073001401c4097800a0322049c0050bc902460028350811f00141254011800a0042044c0050c09021e0028812810b00148d44081800a24a203fc005056501e6002893280ef00144594075800a242a039c00500e5018e002880c80bb001449040598216043c5784055800a23ba025c0051061011e0968168800b000c002404580be47fc45340178cfe061c077834880130cc401740079b7e1bc47588f411219000e04080090006) (ReplayFast.packedGroup 4 0xbc0058013081a2304416815f0abe2492009c0a3012a0afc04d40118006000403e800502e6104c005800f801e00bc20684b3236a20d4858400f8006155c000800502e6031c05b86fb0c8a0234063822105150036063840d0029001e001800502423e640a3400180da0004032800b0012001c205800d00c61fdc40487fd0aae0ab47d0846b070a1ffa006c0650a9202cc007800d00ed003e0018dbf0dd236bc377800b081a00bc09080010a920024002801103ae04b40b8800f009e157c73687e121e6104c1fd8e93043a020c8a988b4802336fc3788549001a12d4005881b09ae064435d871707fa46d445b400780ca001c400400f8a92003611080f28017000c005800d024602fc03680051abd00360018005001604b400c802f00120aac7c980b30022006c00785491e561bc437486b3001a229c48788e30182088421e855f0e5e4744350818f10020dfc0f98173031605242168dad22310036007800d1c7e004a006c549001a1e92007c05f00f63894007401b80060014005812d003200bc2e786f31e56019200cc00302e10046001800b025a001403980c3013200442a481710b9e00bc37980408023000c03980c30016002415580051f2601dc02a808104423894071807500c6108406a801e801f002401a807b1f42015c1398060801b))) (q (q (ReplayFast.packedGroup 3 0x194006840d0966030c8da80e51035004e0018001000a003c215818b1b66019418d8013002a012c02a819509b2145c02e401580ee004e0018005001e10ac00080650022062c2098013103646d425688a88027000c0088557001e00042158065000a062c209822101ca084400a881f084203e400b8385009100460018001000a003c215818b082601e445782210151003e0008007001e0042003c07d000d0046039800b01a200ba007c003000200140b9841300160044003800f00060004002817902e6104c0058013001100460018001000a05e40b984130016002403e80110027004c094801d01fe00f418382908027) (ReplayFast.packedGroup 2 0x160018001000a00240908db3092e001c00780cd08610026005802f001203440394009805e002c0048005002208840328549081a12cc021860700621ba40068f9305e2030447185051f4202d2006c00d1076155c7ee401180ca002c017840d114d003e001800b00020014209800f0856062c0088013005e)) (q (ReplayFast.packedGroup 1 0x114206802f0b1615240028293013222bc45488a102a23b2c07c400580020a5c0324001800600040078009024236cc03e83230692001421881c105ad) (ReplayFast.packedGroup 0 0xa58001017e000c005800100ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24218 : (runProg 6 (evenMask 217) (s24218,get4 s24218 0) p24218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h52 h64 h77 h78 h79 h90 h96 h103 h110 h112 h114 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u73 := (R u79 (R u78 (R u77 Z626 77) 78) 79)
  have u69 := (R u79 (R u78 (R u77 Z627 77) 78) 79)
  have u93 := (R u79 (R u78 (R u77 Z628 77) 78) 79)
  have u109 := (R u79 (R u78 (R u77 Z629 77) 78) 79)
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24218 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1198,Z6494,Z1198,Z1198⟩,⟨(R Z2318 u13 13),(R Z7247 u64 64),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3422⟩,⟨⟨Z281,(R (R (R Z5435 u32 32) u96 96) u109 109),Z281,Z281⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z6779 u80 80),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u53 Z2729 53),(R (R (R Z7485 u64 64) u80 80) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3713⟩,⟨⟨(R u78 (R u77 Z686 77) 78),(R (R (R Z5619 u32 32) u96 96) u114 114),(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,⟨(R u4 Z1831 4),(R (R Z6944 u52 52) u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2909,(R Z7672 u64 64),Z2909,Z2909⟩,Z3885⟩,⟨⟨(R u68 Z1008 68),(R Z6022 u52 52),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2086 57),(R Z7103 u110 110),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7813 u52 52) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5237 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u57 Z1242 57),Z6545,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R u79 Z2434 79) 112),(R Z7400 u80 80),(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,Z3501⟩,⟨⟨(R u4 Z353 4),(R (R (R (R Z5510 u32 32) u93 93) u96 96) u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1553,Z6818,Z1553,Z1553⟩,⟨(R u117 Z2752 117),(R Z7530 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3763⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z5642 u32 32) u96 96) u114 114),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u53 Z1885 53),(R Z6988 u110 110),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2932 121),(R Z7695 u52 52),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4258 u90 90) u93 93)⟩,⟨⟨Z1076,Z6129,Z1076,Z1076⟩,⟨Z2157,Z7131,Z2157,Z2157⟩,⟨Z3211,(R (R Z7842 u52 52) u64 64),Z3211,Z3211⟩,(R Z4483 u109 109)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5310 u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1346,(R Z6626 u64 64),Z1346,Z1346⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7427 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3586⟩,⟨⟨Z464,(R (R (R Z5563 u93 93) u109 109) u124 124),Z464,Z464⟩,⟨Z1706,(R Z6861 u52 52),Z1706,Z1706⟩,⟨(R u117 Z2788 117),Z7578,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3823⟩,⟨⟨(R Z911 u90 90),Z5704,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1963,(R Z7025 u52 52),Z1963,Z1963⟩,⟨(R u57 Z2949 57),(R (R Z7729 u64 64) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4336⟩,⟨⟨Z1116,(R Z6302 u80 80),Z1116,Z1116⟩,⟨Z2193,(R (R Z7169 u64 64) u110 110),Z2193,Z2193⟩,Z3263,(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1388,Z6725,Z1388,Z1388⟩,⟨Z2662,(R (R Z7452 u64 64) u80 80),Z2662,Z2662⟩,Z3644⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1782,Z6903,Z1782,Z1782⟩,⟨(R u117 Z2843 117),Z7637,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3861⟩,⟨⟨Z964,(R (R Z5827 u109 109) u114 114),Z964,Z964⟩,⟨Z2003,(R Z7069 u80 80),Z2003,Z2003⟩,⟨(R u57 Z3011 57),(R (R Z7765 u64 64) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R (R Z4428 u32 32) u96 96) u103 103)⟩,⟨⟨Z1143,(R Z6394 u52 52),Z1143,Z1143⟩,⟨Z2240,Z7209,Z2240,Z2240⟩,Z3373,(R Z4698 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1208 u32 32),Z6510,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2353,Z7259,Z2353,Z2353⟩,Z3428⟩,⟨⟨(R u79 Z315 79),(R (R (R Z5440 u32 32) u96 96) u124 124),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1469,(R Z6784 u80 80),Z1469,Z1469⟩,⟨(R u53 Z2736 53),Z7501,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3727⟩,⟨⟨(R u79 (R u77 Z743 77) 79),(R (R Z5623 u32 32) u96 96),(R u79 (R u77 Z743 77) 79),(R u79 (R u77 Z743 77) 79)⟩,⟨(R u68 Z1851 68),(R Z6957 u52 52),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2916 57),(R Z7677 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R u68 Z1015 68),Z6054,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2112 121),Z7110,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3158,(R Z7821 u52 52),Z3158,Z3158⟩,(R (R (R Z4458 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5242 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R (R Z1282 u73 73) u90 90) u93 93),(R Z6561 u52 52),(R (R (R Z1282 u73 73) u90 90) u93 93),(R (R (R Z1282 u73 73) u90 90) u93 93)⟩,⟨(R u112 Z2486 112),(R (R Z7409 u52 52) u80 80),(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3531⟩,⟨⟨(R u68 Z372 68),(R (R (R (R Z5515 u32 32) u93 93) u96 96) u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1571,(R Z6825 u110 110),Z1571,Z1571⟩,⟨(R u53 Z2756 53),Z7543,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3780⟩,⟨⟨(R u65 Z843 65),(R (R Z5646 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1933,(R Z6997 u110 110),Z1933,Z1933⟩,⟨(R u121 Z2936 121),Z7702,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R (R Z4264 u32 32) u90 90) u96 96)⟩,⟨⟨Z1088,Z6146,Z1088,Z1088⟩,⟨Z2171,(R Z7136 u64 64),Z2171,Z2171⟩,⟨(R Z3234 u64 64),(R (R Z7852 u52 52) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4520 u103 103)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5325 u90 90),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1364,(R Z6658 u110 110),Z1364,Z1364⟩,⟨(R Z2581 u52 52),(R (R Z7433 u64 64) u80 80),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3594⟩,⟨⟨Z493,(R (R Z5584 u93 93) u124 124),Z493,Z493⟩,⟨Z1729,(R (R Z6880 u64 64) u110 110),Z1729,Z1729⟩,⟨(R u53 Z2808 53),Z7588,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3829⟩,⟨⟨Z917,(R (R Z5727 u103 103) u109 109),Z917,Z917⟩,⟨(R Z1972 u110 110),(R (R Z7033 u64 64) u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2953 57),(R Z7740 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4364⟩,⟨⟨Z1121,(R Z6326 u80 80),Z1121,Z1121⟩,⟨Z2207,(R Z7191 u80 80),Z2207,Z2207⟩,(R u112 Z3304 112),(R Z4610 u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5352 u90 90) u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1392,(R Z6733 u80 80),Z1392,Z1392⟩,⟨Z2699,(R Z7458 u80 80),Z2699,Z2699⟩,Z3671⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5604 u32 32) u96 96) u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1791,Z6911,Z1791,Z1791⟩,⟨(R (R Z2880 u52 52) u64 64),Z7644,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩,Z3873⟩,⟨⟨Z969,Z5914,Z969,Z969⟩,⟨Z2040,(R Z7074 u80 80),Z2040,Z2040⟩,⟨(R u57 Z3015 57),(R Z7785 u52 52),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R (R Z4432 u32 32) u96 96)⟩,⟨⟨Z1160,Z6422,Z1160,Z1160⟩,⟨Z2252,Z7220,Z2252,Z2252⟩,Z3382,(R Z4722 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1224,Z6521,Z1224,Z1224⟩,⟨(R (R Z2374 u14 14) u48 48),(R Z7277 u64 64),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,Z3472⟩,⟨⟨(R u4 Z339 4),(R (R Z5461 u103 103) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1473 u13 13),(R (R Z6792 u64 64) u80 80),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u117 Z2740 117),(R Z7510 u52 52),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3735⟩,⟨⟨(R u79 (R u77 Z747 77) 79),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u79 (R u77 Z747 77) 79),(R u79 (R u77 Z747 77) 79)⟩,⟨(R u68 Z1859 68),(R Z6970 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2920 57),(R (R Z7687 u52 52) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4172⟩,⟨⟨(R u53 Z1027 53),Z6078,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2137,Z7115,Z2137,Z2137⟩,⟨(R Z3181 u64 64),(R Z7830 u52 52),(R Z3181 u64 64),(R Z3181 u64 64)⟩,(R (R Z4464 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5246 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1302,Z6570,Z1302,Z1302⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),(R Z7416 u80 80),(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,Z3550⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5519 u32 32) u93 93) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u79 Z1599 79),Z6830,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u53 Z2760 53),(R Z7553 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3787⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1939,Z7010,Z1939,Z1939⟩,⟨(R u121 Z2941 121),(R Z7711 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4294 u90 90)⟩,⟨⟨Z1103,Z6178,Z1103,Z1103⟩,⟨Z2182,Z7149,Z2182,Z2182⟩,Z3244,(R (R Z4542 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5332 u90 90) u93 93) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1372,(R (R Z6694 u52 52) u110 110),Z1372,Z1372⟩,⟨(R Z2634 u52 52),(R Z7438 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3620⟩,⟨⟨(R u79 Z525 79),(R (R Z5589 u32 32) u96 96),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1743,Z6889,Z1743,Z1743⟩,⟨(R u53 Z2818 53),(R Z7604 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3837⟩,⟨⟨Z941,(R Z5749 u103 103),Z941,Z941⟩,⟨Z1978,(R Z7038 u80 80),Z1978,Z1978⟩,⟨(R u121 Z2978 121),(R Z7747 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R (R Z4378 u93 93) u103 103)⟩,⟨⟨Z1126,(R Z6338 u80 80),Z1126,Z1126⟩,⟨Z2220,(R Z7196 u80 80),Z2220,Z2220⟩,Z3341,(R (R Z4638 u109 109) u124 124)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z5389 u90 90),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1398,Z6740,Z1398,Z1398⟩,⟨(R Z2717 u124 124),(R (R Z7472 u52 52) u80 80),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3684⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1814 u103 103),(R Z6916 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2891,(R Z7651 u64 64),Z2891,Z2891⟩,Z3877⟩,⟨⟨(R u4 Z978 4),(R Z5970 u80 80),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2056 u48 48),(R (R Z7081 u64 64) u80 80),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z3039 121),Z7797,(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R (R Z4436 u32 32) u96 96)⟩,⟨⟨Z1165,Z6462,Z1165,Z1165⟩,⟨(R u112 Z2269 112),(R Z7236 u52 52),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3388,(R (R (R Z5075 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5209 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1233 u96 96),Z6533,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2415,(R Z7282 u64 64),Z2415,Z2415⟩,Z3495⟩,⟨⟨(R u4 Z346 4),(R (R Z5485 u109 109) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1509,Z6803,Z1509,Z1509⟩,⟨(R u117 Z2745 117),(R Z7520 u52 52),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3741⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z5638 u32 32) u96 96) u114 114),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1864 68),Z6982,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2927 57),Z7691,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R u117 Z1053 117),Z6114,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2147,Z7122,Z2147,Z2147⟩,⟨(R Z3205 u110 110),(R Z7837 u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩,(R Z4472 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5266 u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1313,Z6610,Z1313,Z1313⟩,⟨Z2507,(R (R Z7422 u64 64) u80 80),Z2507,Z2507⟩,Z3575⟩,⟨⟨(R u1 Z402 1),(R (R Z5540 u93 93) u103 103),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u65 Z1689 65),(R Z6837 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2781 117),(R (R Z7562 u52 52) u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3805⟩,⟨⟨Z882,(R Z5669 u124 124),Z882,Z882⟩,⟨Z1948,(R Z7018 u110 110),Z1948,Z1948⟩,⟨(R u121 Z2945 121),Z7720,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4318 u32 32) u96 96)⟩,⟨⟨Z1108,Z6206,Z1108,Z1108⟩,⟨Z2186,(R Z7157 u64 64),Z2186,Z2186⟩,Z3258,(R Z4566 u114 114)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1377,(R Z6716 u80 80),Z1377,Z1377⟩,⟨Z2646,(R (R Z7443 u64 64) u80 80),Z2646,Z2646⟩,Z3637⟩,⟨⟨Z546,(R (R (R Z5595 u32 32) u96 96) u124 124),Z546,Z546⟩,⟨(R Z1763 u114 114),(R Z6897 u110 110),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u53 Z2822 53),(R Z7622 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3854⟩,⟨⟨Z952,(R (R Z5804 u114 114) u124 124),Z952,Z952⟩,⟨Z1986,Z7045,Z1986,Z1986⟩,⟨(R u57 Z3001 57),(R Z7758 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R Z4422 u32 32) u96 96)⟩,⟨⟨Z1134,Z6362,Z1134,Z1134⟩,⟨Z2236,(R (R Z7201 u64 64) u80 80),Z2236,Z2236⟩,Z3355,(R Z4686 u114 114)⟩⟩,⟨⟨⟨(R u78 Z268 78),(R (R Z5431 u32 32) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1415 u32 32),Z6750,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u53 Z2724 53),(R (R Z7477 u52 52) u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3692⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5614 u32 32) u96 96) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1818,(R Z6936 u80 80),Z1818,Z1818⟩,⟨Z2905,(R Z7665 u52 52),Z2905,Z2905⟩,Z3881⟩,⟨⟨(R u68 Z999 68),Z5989,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u112 Z2073 112),(R Z7091 u110 110),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3074 u52 52) u64 64),Z7805,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩,(R (R (R Z4446 u32 32) u96 96) u114 114)⟩,⟨⟨Z1181,(R Z6478 u110 110),Z1181,Z1181⟩,⟨(R Z2292 u124 124),Z7242,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3415,(R (R Z5115 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1203 u32 32),Z6501,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2319 u13 13),Z7248,(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3424⟩,⟨⟨(R Z302 u15 15),(R (R (R Z5437 u32 32) u96 96) u114 114),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R (R Z1444 u90 90) u124 124),(R Z6780 u80 80),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R u53 Z2731 53),(R (R Z7486 u52 52) u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3719⟩,⟨⟨(R u78 Z695 78),(R (R Z5620 u32 32) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u4 Z1833 4),(R (R Z6945 u64 64) u80 80),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2910,(R Z7674 u110 110),Z2910,Z2910⟩,Z3886⟩,⟨⟨(R u68 Z1010 68),Z6030,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2089 57),(R Z7105 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7814 u64 64) u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5238 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u57 Z1248 57),Z6549,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 (R u79 Z2437 79) 112),(R Z7401 u80 80),(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3503⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5511 u32 32) u93 93) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1564,Z6819,Z1564,Z1564⟩,⟨Z2753,(R Z7537 u52 52),Z2753,Z2753⟩,Z3775⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z5643 u32 32) u96 96),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u117 Z1903 117),Z6989,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2933 121),(R Z7696 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R (R Z4261 u32 32) u90 90) u96 96)⟩,⟨⟨Z1077,Z6130,Z1077,Z1077⟩,⟨Z2161,Z7132,Z2161,Z2161⟩,⟨Z3228,(R (R Z7845 u64 64) u110 110),Z3228,Z3228⟩,(R Z4490 u114 114)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5314 u32 32) u90 90) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1347,(R Z6645 u52 52),Z1347,Z1347⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7428 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3589⟩,⟨⟨(R Z466 u14 14),(R (R Z5564 u93 93) u109 109),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1712,(R Z6862 u64 64),Z1712,Z1712⟩,⟨(R u117 Z2789 117),Z7582,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3826⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z5705 u124 124),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1966,(R Z7026 u64 64),Z1966,Z1966⟩,⟨(R u57 Z2950 57),(R Z7730 u52 52),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4346 u114 114)⟩,⟨⟨Z1117,(R Z6309 u80 80),Z1117,Z1117⟩,⟨Z2194,(R (R Z7172 u52 52) u64 64),Z2194,Z2194⟩,Z3292,(R Z4598 u114 114)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R (R Z5349 u32 32) u90 90) u96 96) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1389,Z6728,Z1389,Z1389⟩,⟨Z2663,(R Z7453 u80 80),Z2663,Z2663⟩,Z3645⟩,⟨⟨(R u4 Z557 4),(R (R (R (R Z5600 u32 32) u96 96) u103 103) u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1787,Z6904,Z1787,Z1787⟩,⟨(R u117 Z2845 117),(R Z7639 u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3862⟩,⟨⟨Z966,(R (R Z5829 u109 109) u124 124),Z966,Z966⟩,⟨Z2030,(R Z7070 u80 80),Z2030,Z2030⟩,⟨(R u57 Z3012 57),(R Z7767 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R (R Z4429 u32 32) u96 96)⟩,⟨⟨Z1146,(R Z6398 u64 64),Z1146,Z1146⟩,⟨Z2241,(R Z7211 u110 110),Z2241,Z2241⟩,Z3375,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5125 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1209,(R Z6517 u110 110),Z1209,Z1209⟩,⟨Z2354,(R Z7264 u64 64),Z2354,Z2354⟩,Z3469⟩,⟨⟨(R (R Z330 u69 69) u103 103),(R (R Z5441 u32 32) u96 96),(R (R Z330 u69 69) u103 103),(R (R Z330 u69 69) u103 103)⟩,⟨(R Z1470 u13 13),(R Z6785 u80 80),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u117 Z2737 117),Z7502,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3729⟩,⟨⟨(R u79 (R u77 Z744 77) 79),(R (R Z5624 u32 32) u96 96),(R u79 (R u77 Z744 77) 79),(R u79 (R u77 Z744 77) 79)⟩,⟨(R u68 Z1853 68),(R Z6958 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2917 57),(R Z7681 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4139 u32 32) u96 96)⟩,⟨⟨(R u68 Z1016 68),Z6061,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2117 121),Z7111,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3178,(R Z7822 u64 64),Z3178,Z3178⟩,(R (R (R Z4460 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5243 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1290,(R Z6565 u64 64),Z1290,Z1290⟩,⟨(R u112 Z2488 112),(R Z7411 u80 80),(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3534⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5516 u32 32) u93 93) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u79 Z1596 79),(R Z6827 u52 52),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u53 Z2757 53),(R Z7544 u52 52),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3782⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5647 u32 32) u96 96) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1935,(R Z7000 u64 64),Z1935,Z1935⟩,⟨(R u121 Z2937 121),(R Z7703 u52 52),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4272 u90 90) u103 103)⟩,⟨⟨Z1090,(R Z6162 u52 52),Z1090,Z1090⟩,⟨Z2176,(R Z7143 u52 52),Z2176,Z2176⟩,(R Z3235 u64 64),(R (R Z4522 u103 103) u109 109)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R (R Z5327 u32 32) u90 90) u93 93) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1367,(R Z6666 u52 52),Z1367,Z1367⟩,⟨(R Z2582 u52 52),(R Z7434 u80 80),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3595⟩,⟨⟨(R Z514 u15 15),(R (R Z5585 u93 93) u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1734,(R Z6882 u64 64),Z1734,Z1734⟩,⟨(R u53 Z2809 53),(R Z7593 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3830⟩,⟨⟨Z935,(R (R Z5728 u103 103) u109 109),Z935,Z935⟩,⟨(R Z1974 u110 110),(R Z7034 u52 52),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2954 57),Z7743,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R (R Z4370 u32 32) u93 93) u96 96)⟩,⟨⟨Z1123,(R Z6330 u80 80),Z1123,Z1123⟩,⟨Z2210,(R Z7192 u80 80),Z2210,Z2210⟩,(R (R Z3312 u96 96) u124 124),Z4616⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5358 u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1393,Z6734,Z1393,Z1393⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z7462 u80 80),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,Z3675⟩,⟨⟨(R u4 Z564 4),(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1799,Z6912,Z1799,Z1799⟩,⟨(R (R Z2881 u52 52) u64 64),Z7646,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩,Z3874⟩,⟨⟨Z970,Z5923,Z970,Z970⟩,⟨Z2042,(R Z7076 u80 80),Z2042,Z2042⟩,⟨(R u121 Z3036 121),(R Z7786 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R (R Z4433 u32 32) u96 96)⟩,⟨⟨Z1161,(R Z6434 u110 110),Z1161,Z1161⟩,⟨Z2256,Z7221,Z2256,Z2256⟩,Z3384,(R Z4724 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5199 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1229 u96 96),(R Z6526 u52 52),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2401,Z7278,Z2401,Z2401⟩,Z3475⟩,⟨⟨(R u4 Z340 4),Z5476,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1500,Z6798,Z1500,Z1500⟩,⟨(R u117 Z2741 117),(R Z7511 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3737⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5629 u32 32) u96 96) u109 109) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u68 Z1860 68),Z6976,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2921 57),Z7688,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4178 u124 124)⟩,⟨⟨(R u53 Z1032 53),(R Z6094 u52 52),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2138,(R Z7116 u52 52),Z2138,Z2138⟩,⟨(R Z3182 u64 64),(R Z7831 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5259 u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1305,Z6581,Z1305,Z1305⟩,⟨(R u112 (R (R Z2503 u80 80) u110 110) 112),(R Z7417 u80 80),(R u112 (R (R Z2503 u80 80) u110 110) 112),(R u112 (R (R Z2503 u80 80) u110 110) 112)⟩,Z3563⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5520 u32 32) u93 93) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1601 u93 93) u96 96),Z6831,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R u53 Z2761 53),(R Z7555 u52 52),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3789⟩,⟨⟨Z859,(R (R (R Z5651 u32 32) u96 96) u124 124),Z859,Z859⟩,⟨Z1942,Z7013,Z1942,Z1942⟩,⟨(R u121 Z2942 121),Z7712,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4302 u90 90) u124 124)⟩,⟨⟨Z1104,Z6193,Z1104,Z1104⟩,⟨(R Z2183 u110 110),(R Z7150 u52 52),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3245,(R Z4548 u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1373,(R (R Z6697 u64 64) u110 110),Z1373,Z1373⟩,⟨(R Z2635 u52 52),(R (R Z7440 u80 80) u110 110),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3632⟩,⟨⟨(R u79 Z526 79),(R (R (R Z5590 u32 32) u96 96) u109 109),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1760,Z6890,Z1760,Z1760⟩,⟨(R u53 Z2819 53),Z7615,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3839⟩,⟨⟨Z942,(R (R Z5776 u114 114) u124 124),Z942,Z942⟩,⟨Z1981,Z7041,Z1981,Z1981⟩,⟨(R (R (R Z2998 u90 90) u114 114) u124 124),(R Z7752 u52 52),(R (R (R Z2998 u90 90) u114 114) u124 124),(R (R (R Z2998 u90 90) u114 114) u124 124)⟩,(R Z4386 u93 93)⟩,⟨⟨Z1127,(R (R Z6342 u52 52) u80 80),Z1127,Z1127⟩,⟨Z2222,(R (R Z7198 u80 80) u110 110),Z2222,Z2222⟩,Z3351,(R Z4646 u109 109)⟩⟩,⟨⟨⟨Z251,(R (R (R Z5405 u90 90) u114 114) u124 124),Z251,Z251⟩,⟨Z1403,Z6742,Z1403,Z1403⟩,⟨(R (R Z2718 u114 114) u124 124),(R (R Z7473 u64 64) u80 80),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,Z3686⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5611 u32 32) u96 96) u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1815,(R Z6932 u80 80),Z1815,Z1815⟩,⟨Z2902,(R Z7659 u64 64),Z2902,Z2902⟩,Z3878⟩,⟨⟨(R u4 Z982 4),Z5974,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2068,Z7083,Z2068,Z2068⟩,⟨(R u121 Z3040 121),Z7800,(R u121 Z3040 121),(R u121 Z3040 121)⟩,(R (R (R Z4438 u32 32) u96 96) u109 109)⟩,⟨⟨Z1177,Z6465,Z1177,Z1177⟩,⟨(R u112 Z2275 112),(R Z7237 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3390,(R Z5076 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5222 u32 32) u93 93) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1234 u96 96),Z6537,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2418,(R (R Z7288 u52 52) u110 110),Z2418,Z2418⟩,Z3496⟩,⟨⟨(R u4 Z347 4),(R Z5498 u114 114),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1518,(R Z6804 u52 52),Z1518,Z1518⟩,⟨(R u117 Z2747 117),Z7525,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3749⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z5639 u32 32) u96 96) u114 114),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1871,Z6983,Z1871,Z1871⟩,⟨(R u57 Z2928 57),Z7692,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R u117 Z1056 117),Z6118,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2149,(R Z7124 u110 110),Z2149,Z2149⟩,⟨(R Z3207 u110 110),(R (R Z7839 u64 64) u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩,Z4478⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5289 u109 109) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1341,(R Z6614 u110 110),Z1341,Z1341⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7423 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3577⟩,⟨⟨Z440,(R (R Z5556 u93 93) u124 124),Z440,Z440⟩,⟨(R u65 Z1692 65),Z6842,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2782 117),(R (R Z7566 u52 52) u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3806⟩,⟨⟨Z885,(R Z5682 u109 109),Z885,Z885⟩,⟨Z1954,(R Z7020 u52 52),Z1954,Z1954⟩,⟨Z2946,(R Z7721 u52 52),Z2946,Z2946⟩,(R (R Z4320 u32 32) u96 96)⟩,⟨⟨Z1113,Z6210,Z1113,Z1113⟩,⟨(R Z2187 u110 110),(R Z7161 u52 52),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3259,(R Z4580 u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R (R Z5344 u32 32) u90 90) u96 96) u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1378,Z6719,Z1378,Z1378⟩,⟨Z2649,(R Z7445 u80 80),Z2649,Z2649⟩,Z3639⟩,⟨⟨(R u4 Z548 4),(R (R Z5596 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1764 u114 114),(R Z6899 u52 52),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u117 Z2833 117),(R (R Z7629 u64 64) u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3858⟩,⟨⟨Z954,(R Z5806 u114 114),Z954,Z954⟩,⟨Z1990,Z7047,Z1990,Z1990⟩,⟨(R u57 Z3002 57),(R Z7759 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R (R Z4423 u32 32) u96 96)⟩,⟨⟨Z1135,Z6370,Z1135,Z1135⟩,⟨Z2237,Z7204,Z2237,Z2237⟩,Z3357,(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u78 Z269 78),(R (R (R Z5432 u32 32) u96 96) u103 103),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1420 u32 32),Z6752,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u53 Z2725 53),(R (R Z7478 u64 64) u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3696⟩,⟨⟨(R Z595 u80 80),(R (R Z5615 u32 32) u96 96),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u4 Z1822 4),(R Z6938 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2906,(R Z7666 u64 64),Z2906,Z2906⟩,Z3882⟩,⟨⟨(R u68 Z1002 68),Z5998,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u112 Z2076 112),(R Z7093 u52 52),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3075 u64 64),(R Z7806 u52 52),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R (R (R Z4447 u32 32) u96 96) u114 114)⟩,⟨⟨Z1182,(R Z6486 u52 52),Z1182,Z1182⟩,⟨Z2296,(R Z7244 u110 110),Z2296,Z2296⟩,Z3417,(R (R (R Z5116 u32 32) u96 96) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5122 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1206 u32 32),Z6502,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2320 u13 13),(R Z7255 u52 52),(R Z2320 u13 13),(R Z2320 u13 13)⟩,Z3425⟩,⟨⟨(R Z303 u15 15),(R (R Z5438 u32 32) u96 96),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z6781 u80 80),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u53 Z2732 53),(R (R Z7487 u64 64) u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3721⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R (R Z5621 u32 32) u96 96),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u4 Z1836 4),Z6948,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2911,Z7675,Z2911,Z2911⟩,Z3914⟩,⟨⟨(R u68 Z1012 68),Z6034,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2095 57),Z7107,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7817 u52 52) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,(R (R Z4454 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u57 Z1251 57),(R Z6553 u110 110),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u79 Z2446 79),(R Z7403 u80 80),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3505⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5512 u32 32) u93 93) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1566,Z6821,Z1566,Z1566⟩,⟨(R u53 Z2754 53),Z7540,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3776⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z6990 u52 52),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u121 Z2934 121),Z7699,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨⟨Z1079,Z6138,Z1079,Z1079⟩,⟨Z2164,(R Z7133 u110 110),Z2164,Z2164⟩,⟨(R Z3232 u64 64),(R (R Z7850 u64 64) u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5315 u90 90),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1349,(R Z6646 u52 52),Z1349,Z1349⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7430 u80 80) u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3591⟩,⟨⟨(R u78 Z479 78),(R (R (R Z5574 u93 93) u114 114) u124 124),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1724,(R Z6872 u52 52),Z1724,Z1724⟩,⟨Z2806,(R Z7584 u110 110),Z2806,Z2806⟩,Z3827⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5719 u103 103) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1969,(R Z7030 u64 64),Z1969,Z1969⟩,⟨(R u57 Z2951 57),(R Z7731 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4348 u114 114)⟩,⟨⟨Z1118,(R Z6318 u80 80),Z1118,Z1118⟩,⟨Z2196,(R Z7188 u80 80),Z2196,Z2196⟩,(R u112 Z3293 112),(R Z4600 u114 114)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1390,(R Z6729 u52 52),Z1390,Z1390⟩,⟨Z2665,(R Z7454 u80 80),Z2665,Z2665⟩,Z3647⟩,⟨⟨(R u4 Z560 4),(R (R (R (R Z5602 u32 32) u96 96) u103 103) u114 114),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1788,Z6906,Z1788,Z1788⟩,⟨(R u117 Z2847 117),(R Z7641 u52 52),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3866⟩,⟨⟨Z967,(R (R Z5835 u109 109) u124 124),Z967,Z967⟩,⟨Z2033,(R Z7071 u80 80),Z2033,Z2033⟩,⟨(R u57 Z3013 57),(R (R Z7768 u52 52) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R (R Z4430 u32 32) u96 96)⟩,⟨⟨Z1151,Z6409,Z1151,Z1151⟩,⟨Z2242,(R Z7213 u52 52),Z2242,Z2242⟩,Z3376,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5126 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1212,(R Z6518 u110 110),Z1212,Z1212⟩,⟨Z2356,Z7273,Z2356,Z2356⟩,Z3470⟩,⟨⟨Z334,(R (R Z5442 u32 32) u96 96),Z334,Z334⟩,⟨(R Z1471 u13 13),(R Z6787 u80 80),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u117 Z2738 117),Z7505,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3732⟩,⟨⟨(R u79 (R u77 Z745 77) 79),(R (R (R (R Z5626 u32 32) u96 96) u109 109) u114 114),(R u79 (R u77 Z745 77) 79),(R u79 (R u77 Z745 77) 79)⟩,⟨(R u68 Z1854 68),Z6964,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2918 57),(R (R Z7684 u64 64) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4140 u32 32) u96 96)⟩,⟨⟨Z1018,Z6070,Z1018,Z1018⟩,⟨(R u121 Z2123 121),Z7112,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3179 u64 64),(R Z7827 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1299,(R Z6567 u64 64),Z1299,Z1299⟩,⟨(R u112 Z2497 112),(R Z7412 u80 80),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3540⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5517 u32 32) u93 93) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1597,(R Z6828 u64 64),Z1597,Z1597⟩,⟨(R u53 Z2758 53),(R Z7550 u52 52),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3784⟩,⟨⟨(R u65 Z849 65),(R (R Z5648 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,(R Z7008 u64 64),Z1937,Z1937⟩,⟨(R u121 Z2938 121),(R Z7704 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4278 u90 90)⟩,⟨⟨Z1093,(R Z6166 u64 64),Z1093,Z1093⟩,⟨Z2177,(R Z7144 u64 64),Z2177,Z2177⟩,Z3237,(R (R Z4530 u103 103) u114 114)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5328 u90 90) u93 93),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1368,Z6677,Z1368,Z1368⟩,⟨Z2585,(R Z7436 u80 80),Z2585,Z2585⟩,Z3596⟩,⟨⟨(R Z515 u15 15),(R (R (R Z5587 u32 32) u96 96) u103 103),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1735,(R (R Z6883 u52 52) u64 64),Z1735,Z1735⟩,⟨(R u53 Z2810 53),(R Z7596 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3833⟩,⟨⟨Z938,(R (R (R Z5740 u103 103) u114 114) u124 124),Z938,Z938⟩,⟨(R Z1975 u110 110),(R Z7035 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2955 57),(R Z7744 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R (R Z4371 u32 32) u93 93) u96 96)⟩,⟨⟨Z1124,(R (R Z6334 u80 80) u110 110),Z1124,Z1124⟩,⟨Z2215,(R Z7193 u80 80),Z2215,Z2215⟩,Z3331,Z4618⟩⟩,⟨⟨⟨Z228,(R (R Z5376 u90 90) u114 114),Z228,Z228⟩,⟨Z1394,Z6736,Z1394,Z1394⟩,⟨(R (R Z2714 u114 114) u124 124),(R (R Z7466 u52 52) u80 80),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z3677⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1805,(R Z6913 u110 110),Z1805,Z1805⟩,⟨(R Z2883 u64 64),(R Z7648 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3875⟩,⟨⟨(R u4 Z973 4),Z5954,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2046,(R Z7079 u80 80),Z2046,Z2046⟩,⟨(R u121 Z3037 121),(R Z7790 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R (R Z4434 u32 32) u96 96)⟩,⟨⟨Z1162,(R Z6442 u52 52),Z1162,Z1162⟩,⟨(R Z2264 u48 48),Z7227,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3385,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5202 u90 90) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1230 u96 96),(R Z6529 u64 64),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2412,Z7280,Z2412,Z2412⟩,Z3489⟩,⟨⟨(R u4 Z341 4),(R Z5478 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1505,Z6800,Z1505,Z1505⟩,⟨(R u117 Z2742 117),Z7514,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3738⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u68 Z1862 68),(R Z6980 u52 52),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2922 57),Z7689,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4201 u32 32) u96 96)⟩,⟨⟨(R u53 Z1038 53),Z6102,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2140,(R Z7117 u64 64),Z2140,Z2140⟩,⟨Z3183,(R (R Z7832 u52 52) u64 64),Z3183,Z3183⟩,(R (R Z4468 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5260 u103 103) u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1310,Z6602,Z1310,Z1310⟩,⟨(R u112 (R (R Z2504 u80 80) u110 110) 112),(R (R Z7419 u80 80) u110 110),(R u112 (R (R Z2504 u80 80) u110 110) 112),(R u112 (R (R Z2504 u80 80) u110 110) 112)⟩,Z3566⟩,⟨⟨(R u1 Z396 1),(R (R Z5533 u93 93) u103 103),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1659,Z6832,Z1659,Z1659⟩,⟨(R u53 Z2762 53),(R Z7556 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3801⟩,⟨⟨Z864,(R (R Z5652 u32 32) u96 96),Z864,Z864⟩,⟨Z1944,(R Z7014 u52 52),Z1944,Z1944⟩,⟨(R u121 Z2943 121),Z7715,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4306 u90 90)⟩,⟨⟨Z1105,Z6194,Z1105,Z1105⟩,⟨(R Z2184 u110 110),(R Z7151 u64 64),(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3246,(R Z4550 u103 103)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R (R Z5341 u32 32) u90 90) u96 96) u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1374,(R Z6702 u52 52),Z1374,Z1374⟩,⟨Z2639,(R Z7441 u80 80),Z2639,Z2639⟩,Z3633⟩,⟨⟨(R u79 Z538 79),(R (R (R Z5592 u32 32) u96 96) u114 114),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1761 u114 114),Z6893,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2820 53),(R Z7617 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3840⟩,⟨⟨Z943,(R Z5786 u124 124),Z943,Z943⟩,⟨Z1982,Z7042,Z1982,Z1982⟩,⟨Z2999,(R Z7753 u64 64),Z2999,Z2999⟩,(R Z4406 u93 93)⟩,⟨⟨Z1128,Z6358,Z1128,Z1128⟩,⟨Z2224,(R Z7199 u80 80),Z2224,Z2224⟩,Z3352,(R Z4676 u114 114)⟩⟩,⟨⟨⟨(R Z253 u14 14),(R (R (R Z5418 u32 32) u93 93) u96 96),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1404,(R Z6746 u52 52),Z1404,Z1404⟩,⟨(R u53 Z2721 53),(R (R Z7475 u80 80) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3690⟩,⟨⟨(R u68 Z586 68),(R (R Z5612 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1816 u103 103),(R Z6934 u80 80),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2903,Z7661,Z2903,Z2903⟩,Z3879⟩,⟨⟨(R u4 Z984 4),Z5982,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u112 Z2070 112),Z7087,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z3041 121),(R Z7801 u52 52),(R u121 Z3041 121),(R u121 Z3041 121)⟩,(R (R (R Z4439 u32 32) u96 96) u109 109)⟩,⟨⟨Z1178,Z6469,Z1178,Z1178⟩,⟨(R u112 Z2279 112),Z7238,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3412,(R (R Z5089 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),(R (R Z5235 u32 32) u96 96),(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,⟨Z1235,Z6538,Z1235,Z1235⟩,⟨(R (R Z2426 u15 15) u48 48),(R (R Z7289 u64 64) u110 110),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3498⟩,⟨⟨(R u4 Z351 4),(R Z5507 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u78 Z1546 78),(R Z6805 u64 64),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u117 Z2748 117),(R Z7527 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3750⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u53 Z1874 53),Z6985,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2929 57),(R Z7693 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4236⟩,⟨⟨(R u117 Z1062 117),Z6122,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2151,(R Z7126 u52 52),Z2151,Z2151⟩,⟨(R Z3208 u110 110),(R Z7840 u52 52),(R Z3208 u110 110),(R Z3208 u110 110)⟩,Z4480⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5301 u114 114),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1343,Z6618,Z1343,Z1343⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7424 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3582⟩,⟨⟨(R Z461 u14 14),(R Z5557 u93 93),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u65 Z1698 65),(R Z6846 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2783 117),(R Z7576 u52 52),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3808⟩,⟨⟨Z887,(R (R Z5684 u109 109) u124 124),Z887,Z887⟩,⟨Z1957,(R Z7021 u64 64),Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z7722 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4326 u103 103)⟩,⟨⟨Z1114,Z6214,Z1114,Z1114⟩,⟨(R Z2188 u110 110),(R Z7166 u64 64),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3260,Z4584⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R (R Z5346 u32 32) u90 90) u96 96) u114 114),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1381,Z6720,Z1381,Z1381⟩,⟨Z2660,(R Z7447 u80 80),Z2660,Z2660⟩,Z3641⟩,⟨⟨(R u4 Z551 4),(R (R Z5597 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1765,(R Z6900 u64 64),Z1765,Z1765⟩,⟨(R u117 Z2834 117),Z7633,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3859⟩,⟨⟨Z958,Z5813,Z958,Z958⟩,⟨Z1995,(R Z7051 u52 52),Z1995,Z1995⟩,⟨(R u57 Z3003 57),(R Z7762 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R (R Z4424 u32 32) u96 96)⟩,⟨⟨Z1137,Z6374,Z1137,Z1137⟩,⟨Z2238,Z7205,Z2238,Z2238⟩,Z3359,(R Z4690 u114 114)⟩⟩,⟨⟨⟨(R u78 Z274 78),(R (R Z5433 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R (R Z1441 u90 90) u96 96),Z6753,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u53 Z2726 53),(R (R Z7482 u64 64) u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3710⟩,⟨⟨(R u78 (R u77 Z683 77) 78),(R (R Z5616 u32 32) u96 96),(R u78 (R u77 Z683 77) 78),(R u78 (R u77 Z683 77) 78)⟩,⟨(R u4 Z1825 4),(R Z6940 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2907,Z7667,Z2907,Z2907⟩,Z3883⟩,⟨⟨(R u68 Z1004 68),Z6006,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2079 u103 103),Z7099,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7807 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R (R (R Z4448 u32 32) u96 96) u114 114)⟩,⟨⟨Z1186,(R Z6492 u64 64),Z1186,Z1186⟩,⟨Z2297,Z7245,Z2297,Z2297⟩,Z3418,(R (R Z5117 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5123 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1207 u32 32),Z6506,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2321 u13 13),(R Z7256 u64 64),(R Z2321 u13 13),(R Z2321 u13 13)⟩,Z3427⟩,⟨⟨(R Z306 u15 15),(R (R Z5439 u32 32) u96 96),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R Z6782 u80 80),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨(R u53 Z2735 53),Z7490,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3722⟩,⟨⟨(R u79 (R u77 Z742 77) 79),(R (R (R Z5622 u32 32) u96 96) u124 124),(R u79 (R u77 Z742 77) 79),(R u79 (R u77 Z742 77) 79)⟩,⟨(R u68 Z1848 68),Z6953,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2914 57),(R Z7676 u52 52),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4126 u90 90)⟩,⟨⟨(R u68 Z1013 68),(R Z6042 u80 80),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2099 57),Z7108,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7819 u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,(R (R Z4456 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1276 121),Z6557,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2485 112),(R Z7405 u80 80),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3530⟩,⟨⟨(R u68 Z367 68),(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1568,Z6823,Z1568,Z1568⟩,⟨(R u53 Z2755 53),(R Z7542 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3778⟩,⟨⟨(R u65 Z840 65),(R (R Z5645 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R Z6991 u64 64),Z1924,Z1924⟩,⟨(R u121 Z2935 121),(R Z7701 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R (R Z4263 u32 32) u90 90) u96 96)⟩,⟨⟨Z1087,Z6142,Z1087,Z1087⟩,⟨Z2166,(R Z7135 u52 52),Z2166,Z2166⟩,⟨(R Z3233 u64 64),(R (R (R Z7851 u52 52) u64 64) u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4518 u103 103)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5319 u90 90) u109 109),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1358,(R Z6649 u64 64),Z1358,Z1358⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7432 u52 52) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3593⟩,⟨⟨(R (R Z490 u73 73) u90 90),(R (R Z5576 u93 93) u114 114),(R (R Z490 u73 73) u90 90),(R (R Z490 u73 73) u90 90)⟩,⟨Z1726,(R Z6873 u64 64),Z1726,Z1726⟩,⟨(R u53 Z2807 53),(R Z7586 u52 52),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3828⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R Z5721 u103 103),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R Z1971 u110 110),(R Z7031 u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2952 57),(R (R Z7732 u52 52) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4362⟩,⟨⟨Z1120,(R Z6322 u80 80),Z1120,Z1120⟩,⟨Z2198,(R Z7190 u80 80),Z2198,Z2198⟩,(R u112 Z3298 112),Z4606⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1391,(R Z6730 u64 64),Z1391,Z1391⟩,⟨Z2698,(R Z7455 u80 80),Z2698,Z2698⟩,Z3651⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1789,Z6910,Z1789,Z1789⟩,⟨Z2859,(R Z7642 u64 64),Z2859,Z2859⟩,Z3868⟩,⟨⟨Z968,(R Z5866 u124 124),Z968,Z968⟩,⟨Z2036,(R Z7072 u80 80),Z2036,Z2036⟩,⟨(R u57 Z3014 57),(R Z7781 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R (R Z4431 u32 32) u96 96)⟩,⟨⟨Z1158,Z6418,Z1158,Z1158⟩,⟨Z2245,Z7217,Z2245,Z2245⟩,Z3378,Z4714⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5169 u109 109) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1221,(R Z6519 u110 110),Z1221,Z1221⟩,⟨Z2365,Z7275,Z2365,Z2365⟩,Z3471⟩,⟨⟨(R u4 Z335 4),(R Z5443 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1472 u13 13),(R (R Z6791 u52 52) u80 80),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u117 Z2739 117),Z7506,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3733⟩,⟨⟨(R u79 (R u77 Z746 77) 79),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u79 (R u77 Z746 77) 79),(R u79 (R u77 Z746 77) 79)⟩,⟨(R u68 Z1857 68),Z6965,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2919 57),(R Z7686 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩,Z4170⟩,⟨⟨Z1023,Z6077,Z1023,Z1023⟩,⟨Z2136,(R Z7114 u110 110),Z2136,Z2136⟩,⟨(R Z3180 u64 64),(R (R Z7829 u64 64) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R (R Z4463 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5245 u32 32) u96 96),Z88,Z88⟩,⟨Z1300,(R Z6568 u64 64),Z1300,Z1300⟩,⟨(R u112 (R Z2501 u110 110) 112),(R Z7415 u80 80),(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,Z3548⟩,⟨⟨(R Z384 u80 80),(R (R (R (R Z5518 u32 32) u93 93) u96 96) u124 124),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u79 Z1598 79),Z6829,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u53 Z2759 53),(R Z7551 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3786⟩,⟨⟨(R u65 Z851 65),(R (R Z5649 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1938,Z7009,Z1938,Z1938⟩,⟨(R u121 Z2939 121),(R Z7710 u52 52),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4290 u90 90) u114 114)⟩,⟨⟨Z1098,(R Z6174 u80 80),Z1098,Z1098⟩,⟨Z2178,Z7146,Z2178,Z2178⟩,Z3242,(R Z4534 u103 103)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5331 u90 90) u93 93),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1370,(R Z6682 u52 52),Z1370,Z1370⟩,⟨Z2613,(R Z7437 u80 80),Z2613,Z2613⟩,Z3613⟩,⟨⟨(R Z518 u15 15),(R (R Z5588 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1736,(R Z6886 u80 80),Z1736,Z1736⟩,⟨(R u53 Z2817 53),Z7599,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3835⟩,⟨⟨Z940,(R (R Z5742 u103 103) u114 114),Z940,Z940⟩,⟨(R Z1976 u110 110),(R (R Z7036 u52 52) u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2956 57),(R Z7746 u52 52),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R (R (R Z4372 u32 32) u93 93) u96 96)⟩,⟨⟨Z1125,(R Z6337 u80 80),Z1125,Z1125⟩,⟨Z2219,(R Z7194 u80 80),Z2219,Z2219⟩,Z3337,(R Z4634 u109 109)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R Z5379 u90 90) u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1396,Z6737,Z1396,Z1396⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7471 u80 80),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3683⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1813 u103 103),Z6914,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2890,(R Z7650 u52 52),Z2890,Z2890⟩,Z3876⟩,⟨⟨(R u4 Z976 4),Z5958,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2052 u48 48),(R (R Z7080 u52 52) u80 80),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z3038 121),(R (R Z7793 u64 64) u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩,(R (R Z4435 u32 32) u96 96)⟩,⟨⟨Z1163,Z6453,Z1163,Z1163⟩,⟨(R Z2267 u48 48),Z7230,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3386,(R (R Z5060 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5206 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1232 u96 96),(R Z6530 u64 64),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2413,(R Z7281 u52 52),Z2413,Z2413⟩,Z3493⟩,⟨⟨(R u4 Z345 4),(R (R Z5482 u109 109) u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1507,(R Z6802 u110 110),Z1507,Z1507⟩,⟨(R u117 Z2744 117),(R Z7518 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3739⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R (R (R Z5631 u32 32) u96 96) u109 109),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u68 Z1863 68),(R Z6981 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2926 57),Z7690,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u53 Z1041 53),(R Z6110 u80 80),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2141,Z7120,Z2141,Z2141⟩,⟨Z3199,(R Z7836 u64 64),Z3199,Z3199⟩,(R Z4470 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5263 u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1311,Z6606,Z1311,Z1311⟩,⟨(R u112 (R (R Z2506 u80 80) u110 110) 112),(R (R Z7421 u52 52) u80 80),(R u112 (R (R Z2506 u80 80) u110 110) 112),(R u112 (R (R Z2506 u80 80) u110 110) 112)⟩,Z3568⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5539 u93 93) u103 103) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u1 Z1663 1),Z6833,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2763 53),(R Z7561 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3803⟩,⟨⟨Z879,(R (R Z5655 u103 103) u109 109),Z879,Z879⟩,⟨Z1945,(R Z7015 u64 64),Z1945,Z1945⟩,⟨(R u121 Z2944 121),(R Z7717 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4308 u90 90)⟩,⟨⟨Z1107,Z6202,Z1107,Z1107⟩,⟨(R Z2185 u110 110),(R Z7156 u52 52),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3247,Z4556⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5342 u32 32) u90 90) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1375,Z6714,Z1375,Z1375⟩,⟨Z2645,(R (R Z7442 u52 52) u80 80),Z2645,Z2645⟩,Z3635⟩,⟨⟨(R Z543 u73 73),(R (R Z5594 u32 32) u96 96),(R Z543 u73 73),(R Z543 u73 73)⟩,⟨(R Z1762 u114 114),Z6895,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2821 53),(R Z7621 u52 52),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3841⟩,⟨⟨Z948,(R Z5792 u109 109),Z948,Z948⟩,⟨Z1984,Z7043,Z1984,Z1984⟩,⟨(R u57 Z3000 57),(R Z7757 u52 52),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4414 u93 93)⟩,⟨⟨Z1129,Z6361,Z1129,Z1129⟩,⟨Z2225,(R (R Z7200 u52 52) u80 80),Z2225,Z2225⟩,Z3353,(R (R Z4682 u114 114) u124 124)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z5423 u93 93) u109 109),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1410,(R Z6749 u80 80),Z1410,Z1410⟩,⟨(R u53 Z2722 53),(R Z7476 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3691⟩,⟨⟨(R u68 Z587 68),(R (R Z5613 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1817 u103 103),(R Z6935 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2904,(R Z7663 u110 110),Z2904,Z2904⟩,Z3880⟩,⟨⟨(R u4 Z987 4),Z5986,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u112 Z2071 112),Z7089,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z7802 u64 64),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩,(R (R (R Z4440 u32 32) u96 96) u109 109)⟩,⟨⟨Z1179,Z6470,Z1179,Z1179⟩,⟨(R u112 Z2281 112),Z7240,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3413,(R (R (R Z5102 u32 32) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u57 Z1239 57),Z6541,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2433 112),(R Z7399 u80 80),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3500⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5509 u32 32) u93 93) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R (R Z1548 u90 90) u93 93) u96 96),(R Z6816 u52 52),(R (R (R Z1548 u90 90) u93 93) u96 96),(R (R (R Z1548 u90 90) u93 93) u96 96)⟩,⟨(R u117 Z2751 117),(R Z7529 u52 52),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3756⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R Z5641 u32 32) u96 96) u114 114),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u53 Z1879 53),Z6986,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2930 121),Z7694,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4254 u90 90)⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z6126,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z2154,Z7129,Z2154,Z2154⟩,⟨(R Z3209 u110 110),(R Z7841 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩,(R Z4481 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5305,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1344,(R Z6622 u52 52),Z1344,Z1344⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7426 u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3583⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5560 u93 93) u109 109) u114 114),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1700 65),(R Z6847 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2787 117),(R Z7577 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3809⟩,⟨⟨Z888,(R Z5696 u114 114),Z888,Z888⟩,⟨Z1962,(R Z7023 u110 110),Z1962,Z1962⟩,⟨(R u57 Z2948 57),(R (R Z7728 u52 52) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4334⟩,⟨⟨Z1115,(R Z6226 u52 52),Z1115,Z1115⟩,⟨Z2189,(R (R Z7168 u52 52) u110 110),Z2189,Z2189⟩,Z3261,Z4588⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1387,Z6724,Z1387,Z1387⟩,⟨Z2661,(R (R Z7451 u52 52) u80 80),Z2661,Z2661⟩,Z3642⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5598 u32 32) u96 96) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1771,(R Z6902 u80 80),Z1771,Z1771⟩,⟨(R u117 Z2836 117),Z7635,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3860⟩,⟨⟨Z961,(R (R (R Z5825 u109 109) u114 114) u124 124),Z961,Z961⟩,⟨Z1998,(R Z7068 u80 80),Z1998,Z1998⟩,⟨(R u57 Z3010 57),(R (R Z7764 u52 52) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R (R Z4426 u32 32) u96 96) u103 103)⟩,⟨⟨Z1141,Z6378,Z1141,Z1141⟩,⟨Z2239,Z7207,Z2239,Z2239⟩,Z3372,(R Z4692 u114 114)⟩⟩,⟨⟨⟨(R Z277 u69 69),(R (R Z5434 u32 32) u96 96),(R Z277 u69 69),(R Z277 u69 69)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z6762 u52 52),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u53 Z2728 53),(R (R (R Z7484 u52 52) u80 80) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3712⟩,⟨⟨(R u78 (R u77 Z684 77) 78),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u78 (R u77 Z684 77) 78),(R u78 (R u77 Z684 77) 78)⟩,⟨(R u4 Z1827 4),(R Z6943 u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2908,(R Z7671 u52 52),Z2908,Z2908⟩,Z3884⟩,⟨⟨(R u68 Z1006 68),Z6017,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2083,Z7101,Z2083,Z2083⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7811 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R (R Z4449 u32 32) u96 96)⟩,⟨⟨Z1195,Z6493,Z1195,Z1195⟩,⟨Z2316,(R Z7246 u52 52),Z2316,Z2316⟩,Z3420,(R (R Z5118 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24218 ok24218)
